#!/usr/bin/env python3
"""
Tier 1 verifier (deterministic) - quantum circuits, state vectors, fidelities, stabilizers, QEC syndromes.

Name: quantum-moonlab. Optional high-performance backend: Moonlab (https://github.com/tsotchke/moonlab,
MIT, `pip install moonlab`). Moonlab is NEVER required:

  backend "reference"  dependency-free pure-Python state-vector simulator, exact up to float rounding,
                       used for circuits of <= REFERENCE_MAX_QUBITS (12) qubits. Always available.
  backend "moonlab"    moonlab.QuantumState (C/SIMD core, up to 32 qubits). Used for > 12 qubits, and for
                       <= 12 qubits as a cross-check of the reference result when installed.
  UNSOLVED_QUANTUM_BACKEND=auto|reference|moonlab   (default auto)
  UNSOLVED_REQUIRE_MOONLAB=1                        a missing moonlab is a failure instead of a skip.

For <= 12 qubits the reference simulator is the authority: the verdict never depends on whether moonlab is
installed. A circuit above 12 qubits without moonlab is reported as status "skipped_backend_unavailable"
(exit 3), never as a pass.

Payload (JSON):
{
  "verifier": "quantum-moonlab",
  "num_qubits": 2,
  "circuit": [{"gate": "h", "qubits": [0]}, {"gate": "cx", "qubits": [0, 1]}],
  "tolerance": 1e-9,                                   optional, default 1e-9, max 1e-3
  "claims": {
    "probabilities": {"00": 0.5, "11": 0.5},           listed outcomes; unlisted ones must be ~0
    "amplitudes": {"00": [0.70710678, 0.0]},           [re, im], global phase NOT ignored
    "fidelity": {"target_state": [[re, im], ...] | "target_circuit": [...], "min": 0.999},
    "entanglement_entropy": [{"subsystem": [0], "value": 1.0}],     von Neumann, bits (log2)
    "expectations": [{"pauli": "ZZ", "value": 1.0}],
    "stabilizers": ["XX", "ZZ", "-YY"],                <P> = +1 (or -1 with a leading "-")
    "deterministic_bits": {"2": 0},                    qubit -> outcome with probability 1 (QEC syndromes)
    "norm": 1.0
  }
}

Conventions: qubit 0 is the least significant bit. Bitstrings and Pauli strings are written with
qubit n-1 leftmost and qubit 0 rightmost (so "01" means qubit 0 = 1).
Gates: i x y z h s sdg t tdg sx rx ry rz p/phase u3 (1 qubit), cx/cnot cy cz swap cp/cphase crz (2 qubits),
ccx/toffoli cswap (3 qubits). Angles in radians in "params".

Usage:
  python verifiers/quantum-moonlab/verify.py verifiers/quantum-moonlab/example_bell_state.json
  python tools/unsolved.py verify PHYS-0001 verifiers/quantum-moonlab/example_bell_state.json
Exit codes: 0 pass, 1 claim failed, 2 malformed payload, 3 needs moonlab but it is not installed.
"""
from __future__ import annotations

import cmath
import json
import math
import os
import pathlib
import sys
from typing import Any, Callable

NAME = "quantum-moonlab"
REFERENCE_MAX_QUBITS = 12
MOONLAB_MAX_QUBITS = 32
MAX_GATES = 20_000
DEFAULT_TOL = 1e-9
MAX_TOL = 1e-3
CROSS_CHECK_TOL = 1e-6

S2 = 1 / math.sqrt(2)
Matrix = list[list[complex]]


class PayloadError(ValueError):
    pass


class BackendUnavailable(RuntimeError):
    pass


# ---------------------------------------------------------------- gates
def _rx(t: float) -> Matrix:
    c, s = math.cos(t / 2), math.sin(t / 2)
    return [[c, -1j * s], [-1j * s, c]]


def _ry(t: float) -> Matrix:
    c, s = math.cos(t / 2), math.sin(t / 2)
    return [[c, -s], [s, c]]


def _rz(t: float) -> Matrix:
    return [[cmath.exp(-0.5j * t), 0], [0, cmath.exp(0.5j * t)]]


def _p(t: float) -> Matrix:
    return [[1, 0], [0, cmath.exp(1j * t)]]


def _u3(t: float, phi: float, lam: float) -> Matrix:
    c, s = math.cos(t / 2), math.sin(t / 2)
    return [[c, -cmath.exp(1j * lam) * s], [cmath.exp(1j * phi) * s, cmath.exp(1j * (phi + lam)) * c]]


FIXED_1Q: dict[str, Matrix] = {
    "i": [[1, 0], [0, 1]],
    "x": [[0, 1], [1, 0]],
    "y": [[0, -1j], [1j, 0]],
    "z": [[1, 0], [0, -1]],
    "h": [[S2, S2], [S2, -S2]],
    "s": [[1, 0], [0, 1j]],
    "sdg": [[1, 0], [0, -1j]],
    "t": [[1, 0], [0, cmath.exp(0.25j * math.pi)]],
    "tdg": [[1, 0], [0, cmath.exp(-0.25j * math.pi)]],
    "sx": [[0.5 + 0.5j, 0.5 - 0.5j], [0.5 - 0.5j, 0.5 + 0.5j]],
}
PARAM_1Q: dict[str, tuple[int, Callable[..., Matrix]]] = {
    "rx": (1, _rx), "ry": (1, _ry), "rz": (1, _rz), "p": (1, _p), "phase": (1, _p), "u3": (3, _u3),
}
# controlled gates: name -> (number of controls, target matrix factory, n params)
CONTROLLED: dict[str, tuple[int, int, Callable[..., Matrix]]] = {
    "cx": (1, 0, lambda: FIXED_1Q["x"]), "cnot": (1, 0, lambda: FIXED_1Q["x"]),
    "cy": (1, 0, lambda: FIXED_1Q["y"]), "cz": (1, 0, lambda: FIXED_1Q["z"]),
    "cp": (1, 1, _p), "cphase": (1, 1, _p), "crz": (1, 1, _rz),
    "ccx": (2, 0, lambda: FIXED_1Q["x"]), "toffoli": (2, 0, lambda: FIXED_1Q["x"]),
}
ARITY = {**{g: 1 for g in FIXED_1Q}, **{g: 1 for g in PARAM_1Q},
         **{g: c + 1 for g, (c, _, _) in CONTROLLED.items()}, "swap": 2, "cswap": 3}
PAULI = {"I": FIXED_1Q["i"], "X": FIXED_1Q["x"], "Y": FIXED_1Q["y"], "Z": FIXED_1Q["z"]}


def _num(v: Any, what: str) -> float:
    if isinstance(v, bool) or not isinstance(v, (int, float)) or not math.isfinite(v):
        raise PayloadError(f"{what} must be a finite number")
    return float(v)


def normalize_circuit(circuit: Any, n: int) -> list[dict[str, Any]]:
    if not isinstance(circuit, list):
        raise PayloadError("circuit must be a list of gates")
    if len(circuit) > MAX_GATES:
        raise PayloadError(f"circuit has {len(circuit)} gates (max {MAX_GATES})")
    out = []
    for i, op in enumerate(circuit):
        if not isinstance(op, dict) or not isinstance(op.get("gate"), str):
            raise PayloadError(f"gate #{i}: expected {{'gate': str, 'qubits': [int, ...]}}")
        g = op["gate"].lower()
        if g not in ARITY:
            raise PayloadError(f"gate #{i}: unsupported gate {op['gate']!r}")
        qs = op.get("qubits")
        if not isinstance(qs, list) or len(qs) != ARITY[g] or not all(isinstance(q, int) and not isinstance(q, bool) for q in qs):
            raise PayloadError(f"gate #{i} ({g}): needs exactly {ARITY[g]} integer qubit(s)")
        if any(q < 0 or q >= n for q in qs) or len(set(qs)) != len(qs):
            raise PayloadError(f"gate #{i} ({g}): qubits {qs} out of range 0..{n - 1} or repeated")
        need = PARAM_1Q[g][0] if g in PARAM_1Q else CONTROLLED[g][1] if g in CONTROLLED else 0
        params = op.get("params", [])
        if not isinstance(params, list) or len(params) != need:
            raise PayloadError(f"gate #{i} ({g}): needs exactly {need} param(s)")
        out.append({"gate": g, "qubits": list(qs), "params": [_num(p, f"gate #{i} param") for p in params]})
    return out


# ---------------------------------------------------------------- reference backend
def _apply_1q(state: list[complex], m: Matrix, q: int, controls: tuple[int, ...] = ()) -> None:
    bit = 1 << q
    cmask = sum(1 << c for c in controls)
    a, b, c, d = m[0][0], m[0][1], m[1][0], m[1][1]
    for i in range(len(state)):
        if i & bit or (i & cmask) != cmask:
            continue
        j = i | bit
        x, y = state[i], state[j]
        state[i] = a * x + b * y
        state[j] = c * x + d * y


def _apply_swap(state: list[complex], q1: int, q2: int, controls: tuple[int, ...] = ()) -> None:
    b1, b2 = 1 << q1, 1 << q2
    cmask = sum(1 << c for c in controls)
    for i in range(len(state)):
        if (i & b1) and not (i & b2) and (i & cmask) == cmask:
            j = (i & ~b1) | b2
            state[i], state[j] = state[j], state[i]


def simulate_reference(n: int, circuit: list[dict[str, Any]]) -> list[complex]:
    if n > REFERENCE_MAX_QUBITS:
        raise BackendUnavailable(f"reference simulator handles <= {REFERENCE_MAX_QUBITS} qubits; install moonlab for {n}")
    state = [0j] * (1 << n)
    state[0] = 1 + 0j
    for op in circuit:
        g, qs, ps = op["gate"], op["qubits"], op["params"]
        if g in FIXED_1Q:
            _apply_1q(state, FIXED_1Q[g], qs[0])
        elif g in PARAM_1Q:
            _apply_1q(state, PARAM_1Q[g][1](*ps), qs[0])
        elif g in CONTROLLED:
            nc = CONTROLLED[g][0]
            _apply_1q(state, CONTROLLED[g][2](*ps), qs[nc], tuple(qs[:nc]))
        elif g == "swap":
            _apply_swap(state, qs[0], qs[1])
        elif g == "cswap":
            _apply_swap(state, qs[1], qs[2], (qs[0],))
    return state


# ---------------------------------------------------------------- moonlab backend
def load_moonlab() -> Any | None:
    """Return moonlab.QuantumState, or None when the package / C library is unavailable."""
    try:
        from moonlab import QuantumState  # type: ignore[import-not-found]
    except Exception:  # noqa: BLE001 - ImportError, OSError (missing libquantumsim), ...
        return None
    return QuantumState


def moonlab_version() -> str | None:
    try:
        import moonlab  # type: ignore[import-not-found]
        return str(getattr(moonlab, "__version__", "unknown"))
    except Exception:  # noqa: BLE001
        return None


def simulate_moonlab(n: int, circuit: list[dict[str, Any]], qs_cls: Any = None) -> list[complex]:
    qs_cls = qs_cls or load_moonlab()
    if qs_cls is None:
        raise BackendUnavailable("moonlab is not installed (pip install moonlab)")
    if n > MOONLAB_MAX_QUBITS:
        raise PayloadError(f"{n} qubits exceeds the moonlab state-vector limit ({MOONLAB_MAX_QUBITS})")
    st = qs_cls(n)
    for op in circuit:
        g, q, ps = op["gate"], op["qubits"], op["params"]
        if g in ("h", "x", "y", "z", "s", "sdg", "t", "tdg"):
            getattr(st, g)(q[0])
        elif g == "i":
            pass
        elif g in ("rx", "ry", "rz"):
            getattr(st, g)(q[0], ps[0])
        elif g in ("p", "phase"):
            st.phase(q[0], ps[0])
        elif g == "sx":  # SX = e^{i pi/4} RX(pi/2); global phase kept exact
            st.rx(q[0], math.pi / 2)
        elif g == "u3":  # U3 = e^{i(phi+lam)/2} RZ(phi) RY(theta) RZ(lam)
            st.rz(q[0], ps[2]); st.ry(q[0], ps[0]); st.rz(q[0], ps[1])
        elif g in ("cx", "cnot"):
            st.cnot(q[0], q[1])
        elif g == "cz":
            st.cz(q[0], q[1])
        elif g == "cy":
            st.sdg(q[1]); st.cnot(q[0], q[1]); st.s(q[1])
        elif g in ("cp", "cphase"):
            st.cphase(q[0], q[1], ps[0])
        elif g == "crz":
            st.rz(q[1], ps[0] / 2); st.cnot(q[0], q[1]); st.rz(q[1], -ps[0] / 2); st.cnot(q[0], q[1])
        elif g == "swap":
            st.swap(q[0], q[1])
        elif g in ("ccx", "toffoli"):
            st.toffoli(q[0], q[1], q[2])
        elif g == "cswap":
            st.cnot(q[2], q[1]); st.toffoli(q[0], q[1], q[2]); st.cnot(q[2], q[1])
    vec = [complex(a) for a in st.get_statevector()]
    phase = _moonlab_global_phase(circuit)
    return [a * phase for a in vec] if phase != 1 else vec


def _moonlab_global_phase(circuit: list[dict[str, Any]]) -> complex:
    ph = 1 + 0j
    for op in circuit:
        if op["gate"] == "sx":
            ph *= cmath.exp(0.25j * math.pi)
        elif op["gate"] == "u3":
            ph *= cmath.exp(0.5j * (op["params"][1] + op["params"][2]))
    return ph


# ---------------------------------------------------------------- analysis
def bit_index(bits: str, n: int) -> int:
    if not isinstance(bits, str) or len(bits) != n or set(bits) - {"0", "1"}:
        raise PayloadError(f"bitstring {bits!r} must have exactly {n} characters of 0/1 (qubit {n - 1} leftmost)")
    return int(bits, 2)


def apply_pauli(state: list[complex], pauli: str, n: int) -> tuple[list[complex], complex]:
    sign = 1 + 0j
    p = pauli.strip()
    if p.startswith("-"):
        sign, p = -1, p[1:]
    elif p.startswith("+"):
        p = p[1:]
    p = p.upper()
    if len(p) != n or set(p) - set("IXYZ"):
        raise PayloadError(f"Pauli string {pauli!r} must have {n} characters from IXYZ (qubit {n - 1} leftmost)")
    out = list(state)
    for pos, ch in enumerate(p):
        if ch != "I":
            _apply_1q(out, PAULI[ch], n - 1 - pos)
    return out, sign


def expectation(state: list[complex], pauli: str, n: int) -> float:
    ps, sign = apply_pauli(state, pauli, n)
    val = sign * sum(a.conjugate() * b for a, b in zip(state, ps))
    return val.real


def entropy_bits(state: list[complex], subsystem: list[int], n: int) -> float:
    if not isinstance(subsystem, list) or not subsystem or len(set(subsystem)) != len(subsystem) \
            or any(not isinstance(q, int) or q < 0 or q >= n for q in subsystem):
        raise PayloadError(f"subsystem {subsystem!r} must be distinct qubits in 0..{n - 1}")
    a = sorted(subsystem)
    b = [q for q in range(n) if q not in a]
    if len(a) > len(b):
        a, b = b, a
    if not a:
        return 0.0
    da, db = 1 << len(a), 1 << len(b)
    if da > 64:
        raise PayloadError("entanglement entropy limited to the smaller side having <= 6 qubits")
    # psi as da x db matrix; rho_A = psi psi^dagger
    psi = [[0j] * db for _ in range(da)]
    for idx, amp in enumerate(state):
        if amp == 0:
            continue
        ia = sum(((idx >> q) & 1) << k for k, q in enumerate(a))
        ib = sum(((idx >> q) & 1) << k for k, q in enumerate(b))
        psi[ia][ib] = amp
    rho = [[sum(psi[i][k] * psi[j][k].conjugate() for k in range(db)) for j in range(da)] for i in range(da)]
    return -sum(l * math.log2(l) for l in _hermitian_eigvals(rho) if l > 1e-15)


def _hermitian_eigvals(m: Matrix, sweeps: int = 100) -> list[float]:
    """Complex Hermitian Jacobi eigenvalue iteration (small matrices only, no NumPy)."""
    n = len(m)
    a = [row[:] for row in m]
    for _ in range(sweeps):
        off = sum(abs(a[i][j]) ** 2 for i in range(n) for j in range(n) if i != j)
        if off < 1e-28:
            break
        for p in range(n):
            for q in range(p + 1, n):
                apq = a[p][q]
                if abs(apq) < 1e-300:
                    continue
                app, aqq = a[p][p].real, a[q][q].real
                phase = apq / abs(apq)
                theta = 0.5 * math.atan2(2 * abs(apq), aqq - app)
                c, s = math.cos(theta), math.sin(theta)
                # rotation J with J[p][p]=c, J[q][q]=c, J[p][q]=s*phase, J[q][p]=-s*conj(phase)
                for k in range(n):
                    akp, akq = a[k][p], a[k][q]
                    a[k][p] = c * akp - s * phase.conjugate() * akq
                    a[k][q] = s * phase * akp + c * akq
                for k in range(n):
                    apk, aqk = a[p][k], a[q][k]
                    a[p][k] = c * apk - s * phase * aqk
                    a[q][k] = s * phase.conjugate() * apk + c * aqk
    return [a[i][i].real for i in range(n)]


def parse_state(vec: Any, n: int, what: str) -> list[complex]:
    if not isinstance(vec, list) or len(vec) != (1 << n):
        raise PayloadError(f"{what} must list 2^{n} = {1 << n} amplitudes as [re, im]")
    out = []
    for v in vec:
        if isinstance(v, list) and len(v) == 2:
            out.append(complex(_num(v[0], what), _num(v[1], what)))
        else:
            out.append(complex(_num(v, what), 0))
    norm = math.sqrt(sum(abs(a) ** 2 for a in out))
    if norm < 1e-12:
        raise PayloadError(f"{what} is the zero vector")
    return [a / norm for a in out]


def fidelity(a: list[complex], b: list[complex]) -> float:
    return abs(sum(x.conjugate() * y for x, y in zip(a, b))) ** 2


# ---------------------------------------------------------------- verification
def choose_backend(n: int, requested: str, qs_cls: Any) -> str:
    if requested not in ("auto", "reference", "moonlab"):
        raise PayloadError(f"backend must be auto, reference or moonlab (got {requested!r})")
    if requested == "reference":
        if n > REFERENCE_MAX_QUBITS:
            raise PayloadError(f"reference backend supports <= {REFERENCE_MAX_QUBITS} qubits")
        return "reference"
    if requested == "moonlab":
        if qs_cls is None:
            raise BackendUnavailable("backend 'moonlab' requested but moonlab is not installed (pip install moonlab)")
        return "moonlab"
    if n <= REFERENCE_MAX_QUBITS:
        return "reference"
    if qs_cls is None:
        raise BackendUnavailable(f"{n} qubits > {REFERENCE_MAX_QUBITS}: needs moonlab (pip install moonlab)")
    return "moonlab"


def verify(payload: dict[str, Any], backend: str | None = None, qs_cls: Any = "load") -> dict[str, Any]:
    if not isinstance(payload, dict):
        raise PayloadError("payload must be a JSON object")
    if payload.get("verifier", NAME) != NAME:
        raise PayloadError(f"payload targets verifier {payload.get('verifier')!r}, not {NAME!r}")
    n = payload.get("num_qubits")
    if not isinstance(n, int) or isinstance(n, bool) or not 1 <= n <= MOONLAB_MAX_QUBITS:
        raise PayloadError(f"num_qubits must be an integer in 1..{MOONLAB_MAX_QUBITS}")
    circuit = normalize_circuit(payload.get("circuit"), n)
    tol = _num(payload.get("tolerance", DEFAULT_TOL), "tolerance")
    if not 0 < tol <= MAX_TOL:
        raise PayloadError(f"tolerance must be in (0, {MAX_TOL}]")
    claims = payload.get("claims")
    if not isinstance(claims, dict) or not claims:
        raise PayloadError("claims must be a non-empty object")
    known = {"probabilities", "amplitudes", "fidelity", "entanglement_entropy", "expectations",
             "stabilizers", "deterministic_bits", "norm"}
    unknown = set(claims) - known
    if unknown:
        raise PayloadError(f"unknown claim type(s): {sorted(unknown)}; supported: {sorted(known)}")

    if qs_cls == "load":
        qs_cls = load_moonlab()
    requested = (backend or os.environ.get("UNSOLVED_QUANTUM_BACKEND") or payload.get("backend") or "auto").lower()
    used = choose_backend(n, requested, qs_cls)
    state = simulate_reference(n, circuit) if used == "reference" else simulate_moonlab(n, circuit, qs_cls)

    report: dict[str, Any] = {"verifier": NAME, "num_qubits": n, "gate_count": len(circuit), "backend": used,
                              "moonlab_available": qs_cls is not None, "tolerance": tol, "checks": []}
    if used == "reference" and qs_cls is not None:
        try:
            other = simulate_moonlab(n, circuit, qs_cls)
            diff = max(abs(x - y) for x, y in zip(state, other))
            report["moonlab_cross_check"] = {"max_abs_diff": diff, "agrees": diff <= CROSS_CHECK_TOL}
        except Exception as exc:  # noqa: BLE001 - a moonlab bug must not change the reference verdict
            report["moonlab_cross_check"] = {"error": str(exc)[:200], "agrees": False}

    checks: list[dict[str, Any]] = report["checks"]

    def add(kind: str, target: str, claimed: Any, actual: Any, ok: bool) -> None:
        checks.append({"claim": kind, "target": target, "claimed": claimed, "actual": actual, "ok": bool(ok)})

    probs = [abs(a) ** 2 for a in state]
    if "norm" in claims:
        nv = math.sqrt(sum(probs))
        add("norm", "state", claims["norm"], nv, abs(nv - _num(claims["norm"], "norm")) <= tol)
    if "probabilities" in claims:
        pc = claims["probabilities"]
        if not isinstance(pc, dict) or not pc:
            raise PayloadError("claims.probabilities must map bitstrings to probabilities")
        listed = set()
        for bits, val in pc.items():
            idx = bit_index(bits, n)
            listed.add(idx)
            add("probability", bits, val, probs[idx], abs(probs[idx] - _num(val, f"probability {bits}")) <= tol)
        rest = sum(p for i, p in enumerate(probs) if i not in listed)
        add("probability", "unlisted outcomes (total)", 0.0, rest, rest <= tol * max(1, len(probs)))
    if "amplitudes" in claims:
        ac = claims["amplitudes"]
        if not isinstance(ac, dict) or not ac:
            raise PayloadError("claims.amplitudes must map bitstrings to [re, im]")
        for bits, val in ac.items():
            idx = bit_index(bits, n)
            if not (isinstance(val, list) and len(val) == 2):
                raise PayloadError(f"amplitude {bits} must be [re, im]")
            want = complex(_num(val[0], "amplitude"), _num(val[1], "amplitude"))
            got = state[idx]
            add("amplitude", bits, [want.real, want.imag], [got.real, got.imag], abs(got - want) <= max(tol, 1e-8))
    if "fidelity" in claims:
        fc = claims["fidelity"]
        if not isinstance(fc, dict) or "min" not in fc:
            raise PayloadError("claims.fidelity needs 'min' and 'target_state' or 'target_circuit'")
        if "target_state" in fc:
            target = parse_state(fc["target_state"], n, "fidelity.target_state")
        elif "target_circuit" in fc:
            tc = normalize_circuit(fc["target_circuit"], n)
            target = simulate_reference(n, tc) if used == "reference" else simulate_moonlab(n, tc, qs_cls)
        else:
            raise PayloadError("claims.fidelity needs 'target_state' or 'target_circuit'")
        f = fidelity(target, state)
        fmin = _num(fc["min"], "fidelity.min")
        if not 0 <= fmin <= 1:
            raise PayloadError("fidelity.min must be in [0, 1]")
        add("fidelity", "target", fmin, f, f >= fmin - tol)
    for item in _as_list(claims.get("entanglement_entropy"), "entanglement_entropy"):
        if not isinstance(item, dict) or "subsystem" not in item or "value" not in item:
            raise PayloadError("entanglement_entropy items need 'subsystem' and 'value'")
        e = entropy_bits(state, item["subsystem"], n)
        add("entanglement_entropy", str(item["subsystem"]), item["value"], e,
            abs(e - _num(item["value"], "entropy")) <= max(tol, 1e-7))
    for item in _as_list(claims.get("expectations"), "expectations"):
        if not isinstance(item, dict) or not isinstance(item.get("pauli"), str) or "value" not in item:
            raise PayloadError("expectations items need 'pauli' (str) and 'value'")
        v = expectation(state, item["pauli"], n)
        add("expectation", item["pauli"], item["value"], v, abs(v - _num(item["value"], "expectation")) <= max(tol, 1e-9))
    for s in _as_list(claims.get("stabilizers"), "stabilizers"):
        if not isinstance(s, str):
            raise PayloadError("stabilizers must be Pauli strings")
        v = expectation(state, s, n)
        add("stabilizer", s, 1.0, v, abs(v - 1.0) <= max(tol, 1e-9))
    if "deterministic_bits" in claims:
        db = claims["deterministic_bits"]
        if not isinstance(db, dict) or not db:
            raise PayloadError("deterministic_bits must map qubit index -> 0/1")
        for qk, bit in db.items():
            try:
                q = int(qk)
            except (TypeError, ValueError):
                raise PayloadError(f"deterministic_bits key {qk!r} is not a qubit index") from None
            if not 0 <= q < n or bit not in (0, 1):
                raise PayloadError(f"deterministic_bits {qk}: {bit} out of range")
            p1 = sum(p for i, p in enumerate(probs) if (i >> q) & 1)
            pbit = p1 if bit == 1 else 1 - p1
            add("deterministic_bit", f"q{q}", bit, pbit, pbit >= 1 - tol)

    report["all_claims_hold"] = all(c["ok"] for c in checks)
    report["status"] = "verified" if report["all_claims_hold"] else "claims_failed"
    return report


def _as_list(v: Any, what: str) -> list[Any]:
    if v is None:
        return []
    if not isinstance(v, list):
        raise PayloadError(f"claims.{what} must be a list")
    return v


def main(argv: list[str]) -> int:
    if len(argv) != 2:
        print(__doc__.strip().split("Usage:")[1], file=sys.stderr)
        return 2
    require = os.environ.get("UNSOLVED_REQUIRE_MOONLAB") == "1"
    if require and load_moonlab() is None:
        print(json.dumps({"verifier": NAME, "status": "error",
                          "error": "UNSOLVED_REQUIRE_MOONLAB=1 but moonlab is not installed"}))
        return 3
    try:
        payload = json.loads(pathlib.Path(argv[1]).read_text(encoding="utf-8"))
        report = verify(payload)
    except BackendUnavailable as exc:
        print(json.dumps({"verifier": NAME, "status": "skipped_backend_unavailable", "error": str(exc)}, indent=2))
        return 3
    except (PayloadError, json.JSONDecodeError, OSError) as exc:
        print(json.dumps({"verifier": NAME, "status": "invalid_payload", "error": str(exc)}, indent=2))
        return 2
    report["moonlab_version"] = moonlab_version()
    print(json.dumps(report, indent=2))
    return 0 if report["all_claims_hold"] else 1


if __name__ == "__main__":
    sys.exit(main(sys.argv))
