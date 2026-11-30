#!/usr/bin/env python3
"""quantum-moonlab verifier tests (verifiers/quantum-moonlab/verify.py).

  python tests/test_quantum_moonlab_verifier.py

Dependency-free: the reference simulator is exercised directly, the Moonlab backend through a fake
QuantumState class (real moonlab is used for an extra cross-check only when it is installed, or required
when UNSOLVED_REQUIRE_MOONLAB=1).
"""
from __future__ import annotations

import importlib.util
import json
import math
import os
import pathlib
import subprocess
import sys
import tempfile
import unittest

ROOT = pathlib.Path(__file__).resolve().parent.parent
VDIR = ROOT / "verifiers" / "quantum-moonlab"
SCRIPT = VDIR / "verify.py"
spec = importlib.util.spec_from_file_location("quantum_moonlab_verify", SCRIPT)
qv = importlib.util.module_from_spec(spec)
assert spec.loader is not None
spec.loader.exec_module(qv)
sys.path.insert(0, str(ROOT / "tools"))
import unsolved  # noqa: E402

REAL = qv.load_moonlab()
REQUIRE = os.environ.get("UNSOLVED_REQUIRE_MOONLAB") == "1"
if REQUIRE and REAL is None:
    raise RuntimeError("UNSOLVED_REQUIRE_MOONLAB=1 but moonlab is not installed")

BELL = [{"gate": "h", "qubits": [0]}, {"gate": "cx", "qubits": [0, 1]}]


def payload(n: int, circuit: list, claims: dict, **extra) -> dict:
    return {"verifier": "quantum-moonlab", "num_qubits": n, "circuit": circuit, "claims": claims, **extra}


def run(p: dict, **kw) -> dict:
    kw.setdefault("qs_cls", None)
    return qv.verify(p, **kw)


class FakeQuantumState:
    """Stands in for moonlab.QuantumState, delegating the math to the reference simulator."""
    calls: list[str] = []

    def __init__(self, n: int) -> None:
        self.n, self.ops = n, []

    def __getattr__(self, name: str):
        gate_map = {"cnot": "cx", "phase": "p", "cphase": "cp", "toffoli": "ccx"}

        def gate(*args):
            FakeQuantumState.calls.append(name)
            qs = [a for a in args if isinstance(a, int)]
            ps = [a for a in args if isinstance(a, float)]
            self.ops.append({"gate": gate_map.get(name, name), "qubits": qs, "params": ps})
            return self
        return gate

    def get_statevector(self):
        return qv.simulate_reference(min(self.n, 12), self.ops) if self.n <= 12 else self._big()

    def _big(self):
        vec = [0j] * (1 << self.n)
        vec[0] = vec[-1] = complex(1 / math.sqrt(2))
        return vec


class ReferenceStates(unittest.TestCase):
    def test_bell(self) -> None:
        r = run(payload(2, BELL, {"probabilities": {"00": 0.5, "11": 0.5}, "stabilizers": ["XX", "ZZ", "-YY"],
                                  "entanglement_entropy": [{"subsystem": [1], "value": 1.0}], "norm": 1}))
        self.assertEqual(r["status"], "verified", r)
        self.assertEqual(r["backend"], "reference")

    def test_ghz(self) -> None:
        n = 5
        circ = [{"gate": "h", "qubits": [0]}] + [{"gate": "cx", "qubits": [i, i + 1]} for i in range(n - 1)]
        r = run(payload(n, circ, {"probabilities": {"0" * n: 0.5, "1" * n: 0.5}, "stabilizers": ["X" * n, "IIIZZ"],
                                  "entanglement_entropy": [{"subsystem": [0, 1], "value": 1.0}]}))
        self.assertTrue(r["all_claims_hold"], r)

    def test_examples_pass(self) -> None:
        files = sorted(VDIR.glob("example_*.json"))
        self.assertGreaterEqual(len(files), 4)
        for f in files:
            self.assertEqual(run(json.loads(f.read_text()))["status"], "verified", f.name)

    def test_grover_two_qubits_finds_marked(self) -> None:
        r = run(json.loads((VDIR / "example_grover_2.json").read_text()))
        self.assertEqual(r["status"], "verified")

    def test_qec_syndrome_bitflip(self) -> None:
        base = json.loads((VDIR / "example_bitflip_syndrome.json").read_text())
        self.assertTrue(run(base)["all_claims_hold"])
        base["claims"] = {"deterministic_bits": {"3": 0}}
        self.assertFalse(run(base)["all_claims_hold"])

    def test_bit_order_qubit0_is_rightmost(self) -> None:
        r = run(payload(3, [{"gate": "x", "qubits": [0]}], {"probabilities": {"001": 1.0}}))
        self.assertTrue(r["all_claims_hold"])

    def test_amplitude_phase_and_fidelity(self) -> None:
        circ = [{"gate": "h", "qubits": [0]}, {"gate": "s", "qubits": [0]}]
        s2 = 1 / math.sqrt(2)
        r = run(payload(1, circ, {"amplitudes": {"1": [0, s2]},
                                  "fidelity": {"target_circuit": [{"gate": "rx", "qubits": [0], "params": [-math.pi / 2]}], "min": 0.999999},
                                  "expectations": [{"pauli": "Y", "value": 1.0}]}))
        self.assertTrue(r["all_claims_hold"], r)
        r = run(payload(1, circ, {"fidelity": {"target_state": [[1, 0], [0, 0]], "min": 0.9}}))
        self.assertFalse(r["all_claims_hold"])

    def test_all_gates_unitary(self) -> None:
        for g, arity in qv.ARITY.items():
            need = qv.PARAM_1Q[g][0] if g in qv.PARAM_1Q else qv.CONTROLLED[g][1] if g in qv.CONTROLLED else 0
            circ = [{"gate": "h", "qubits": [q]} for q in range(3)]
            circ.append({"gate": g, "qubits": list(range(arity)), "params": [0.37] * need})
            r = run(payload(3, circ, {"norm": 1.0}))
            self.assertTrue(r["all_claims_hold"], g)


class InvalidClaims(unittest.TestCase):
    def test_wrong_probability_fails(self) -> None:
        r = run(payload(2, BELL, {"probabilities": {"00": 0.6, "11": 0.4}}))
        self.assertEqual(r["status"], "claims_failed")

    def test_unlisted_mass_fails(self) -> None:
        self.assertFalse(run(payload(2, BELL, {"probabilities": {"00": 0.5}}))["all_claims_hold"])

    def test_wrong_stabilizer_and_entropy(self) -> None:
        self.assertFalse(run(payload(2, BELL, {"stabilizers": ["YY"]}))["all_claims_hold"])
        self.assertFalse(run(payload(2, BELL, {"entanglement_entropy": [{"subsystem": [0], "value": 0.0}]}))["all_claims_hold"])

    def test_malformed_payloads_rejected(self) -> None:
        bad = [
            payload(2, BELL, {}),
            payload(2, [{"gate": "foo", "qubits": [0]}], {"norm": 1}),
            payload(2, [{"gate": "cx", "qubits": [0, 0]}], {"norm": 1}),
            payload(2, [{"gate": "h", "qubits": [5]}], {"norm": 1}),
            payload(2, [{"gate": "rx", "qubits": [0]}], {"norm": 1}),
            payload(2, BELL, {"probabilities": {"0": 1.0}}),
            payload(2, BELL, {"stabilizers": ["XQ"]}),
            payload(2, BELL, {"made_up": 1}),
            payload(2, BELL, {"norm": 1}, tolerance=0.5),
            payload(0, BELL, {"norm": 1}),
            {**payload(2, BELL, {"norm": 1}), "verifier": "other"},
        ]
        for p in bad:
            with self.assertRaises(qv.PayloadError, msg=json.dumps(p)):
                run(p)


class BackendDispatch(unittest.TestCase):
    def setUp(self) -> None:
        FakeQuantumState.calls = []

    def test_large_circuit_without_moonlab_is_skipped_not_passed(self) -> None:
        circ = [{"gate": "h", "qubits": [0]}]
        with self.assertRaises(qv.BackendUnavailable):
            run(payload(13, circ, {"norm": 1}))

    def test_large_circuit_dispatches_to_moonlab(self) -> None:
        n = 13
        circ = [{"gate": "h", "qubits": [0]}] + [{"gate": "cx", "qubits": [i, i + 1]} for i in range(n - 1)]
        r = qv.verify(payload(n, circ, {"probabilities": {"0" * n: 0.5, "1" * n: 0.5}}), qs_cls=FakeQuantumState)
        self.assertEqual(r["backend"], "moonlab")
        self.assertTrue(r["all_claims_hold"])
        self.assertIn("cnot", FakeQuantumState.calls)

    def test_small_circuit_reference_is_authority_with_cross_check(self) -> None:
        r = qv.verify(payload(2, BELL, {"stabilizers": ["ZZ"]}), qs_cls=FakeQuantumState)
        self.assertEqual(r["backend"], "reference")
        self.assertTrue(r["moonlab_cross_check"]["agrees"])

    def test_broken_moonlab_does_not_change_verdict(self) -> None:
        class Broken(FakeQuantumState):
            def get_statevector(self):
                raise RuntimeError("boom")
        r = qv.verify(payload(2, BELL, {"stabilizers": ["ZZ"]}), qs_cls=Broken)
        self.assertTrue(r["all_claims_hold"])
        self.assertFalse(r["moonlab_cross_check"]["agrees"])

    def test_forced_backends(self) -> None:
        with self.assertRaises(qv.BackendUnavailable):
            qv.verify(payload(2, BELL, {"norm": 1}), backend="moonlab", qs_cls=None)
        r = qv.verify(payload(2, BELL, {"norm": 1}), backend="moonlab", qs_cls=FakeQuantumState)
        self.assertEqual(r["backend"], "moonlab")
        with self.assertRaises(qv.PayloadError):
            qv.verify(payload(2, BELL, {"norm": 1}), backend="gpu", qs_cls=None)

    def test_moonlab_gate_mapping_matches_reference(self) -> None:
        for g, arity in qv.ARITY.items():
            need = qv.PARAM_1Q[g][0] if g in qv.PARAM_1Q else qv.CONTROLLED[g][1] if g in qv.CONTROLLED else 0
            circ = qv.normalize_circuit([{"gate": "h", "qubits": [q]} for q in range(3)]
                                        + [{"gate": "t", "qubits": [1]},
                                           {"gate": g, "qubits": list(range(arity))[::-1], "params": [0.81] * need}], 3)
            a = qv.simulate_reference(3, circ)
            b = qv.simulate_moonlab(3, circ, FakeQuantumState)
            self.assertLess(max(abs(x - y) for x, y in zip(a, b)), 1e-9, g)

    @unittest.skipUnless(REAL is not None, "moonlab not installed (pip install moonlab)")
    def test_real_moonlab_agrees(self) -> None:
        for f in sorted(VDIR.glob("example_*.json")):
            r = qv.verify(json.loads(f.read_text()), qs_cls=REAL)
            self.assertTrue(r["moonlab_cross_check"]["agrees"], f.name)
            self.assertEqual(r["status"], "verified")


class CliAndRegistry(unittest.TestCase):
    def _cli(self, *args: str, env: dict | None = None) -> subprocess.CompletedProcess:
        return subprocess.run([sys.executable, *args], cwd=ROOT, capture_output=True, text=True,
                              env={**os.environ, **(env or {})}, check=False)

    def test_registered(self) -> None:
        self.assertEqual(unsolved.GENERIC_VERIFIERS["quantum-moonlab"], SCRIPT)
        self.assertEqual(unsolved.generic_verifier_for_file(VDIR / "example_bell_state.json"), SCRIPT)
        self.assertIsNone(unsolved.generic_verifier_for_file(ROOT / "verifiers/phys-0001-qldpc/example_steane_7_1_3.json"))

    def test_exit_codes(self) -> None:
        self.assertEqual(self._cli(str(SCRIPT), str(VDIR / "example_bell_state.json"),
                                   env={"UNSOLVED_QUANTUM_BACKEND": "reference"}).returncode, 0)
        with tempfile.TemporaryDirectory() as d:
            fail = pathlib.Path(d, "f.json")
            fail.write_text(json.dumps(payload(2, BELL, {"probabilities": {"01": 1.0}})))
            self.assertEqual(self._cli(str(SCRIPT), str(fail)).returncode, 1)
            bad = pathlib.Path(d, "b.json")
            bad.write_text("{not json")
            self.assertEqual(self._cli(str(SCRIPT), str(bad)).returncode, 2)
            if REAL is None:
                big = pathlib.Path(d, "big.json")
                big.write_text(json.dumps(payload(14, [{"gate": "h", "qubits": [0]}], {"norm": 1})))
                out = self._cli(str(SCRIPT), str(big))
                self.assertEqual(out.returncode, 3)
                self.assertEqual(json.loads(out.stdout)["status"], "skipped_backend_unavailable")
                self.assertEqual(self._cli(str(SCRIPT), str(VDIR / "example_bell_state.json"),
                                           env={"UNSOLVED_REQUIRE_MOONLAB": "1"}).returncode, 3)

    def test_unsolved_verify_routes_by_payload(self) -> None:
        out = self._cli("tools/unsolved.py", "verify", "PHYS-0001", str(VDIR / "example_ghz_3.json"))
        self.assertEqual(out.returncode, 0, out.stderr)
        self.assertIn('"status": "verified"', out.stdout)
        out = self._cli("tools/unsolved.py", "verify", "PHYS-0001", "verifiers/phys-0001-qldpc/example_steane_7_1_3.json")
        self.assertEqual(out.returncode, 0, out.stderr)
        self.assertNotIn("quantum-moonlab", out.stdout)

    def test_docs_mention_verifier(self) -> None:
        for doc in ("CONTRIBUTING.md", "README.md", "verifiers/quantum-moonlab/README.md"):
            text = (ROOT / doc).read_text(encoding="utf-8")
            self.assertIn("quantum-moonlab", text, doc)
            self.assertIn("moonlab", text.lower(), doc)


if __name__ == "__main__":
    unittest.main(verbosity=2)
