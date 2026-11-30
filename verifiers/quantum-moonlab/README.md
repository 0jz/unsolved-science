# quantum-moonlab verifier

Deterministic check of quantum circuit claims: probabilities, amplitudes, fidelity, entanglement entropy,
Pauli expectations, stabilizers and QEC syndrome bits. Works for any problem id; the JSON payload selects it with
`"verifier": "quantum-moonlab"`.

```bash
python tools/unsolved.py verify PHYS-0001 verifiers/quantum-moonlab/example_bell_state.json
python verifiers/quantum-moonlab/verify.py verifiers/quantum-moonlab/example_bitflip_syndrome.json
```

## Backends

| Backend | When | Needs |
|---|---|---|
| `reference` | <= 12 qubits (always the authority there) | nothing (pure Python) |
| `moonlab` | > 12 qubits (up to 32); cross-check for <= 12 when installed | `pip install moonlab` ([tsotchke/moonlab](https://github.com/tsotchke/moonlab), MIT) |

`UNSOLVED_QUANTUM_BACKEND=auto|reference|moonlab` forces a backend. `UNSOLVED_REQUIRE_MOONLAB=1` turns a missing
moonlab into a failure (used in `.github/workflows/quantum-moonlab-verify.yml`). Without moonlab, a > 12 qubit
payload exits 3 with `status: skipped_backend_unavailable`: never a pass.

## Payload

See the docstring of `verify.py` and the examples: `example_bell_state.json`, `example_ghz_3.json`,
`example_bitflip_syndrome.json` (3-qubit bit-flip code with an X error, syndrome ancillas must read `11`), `example_grover_2.json` (2-qubit Grover marked-state search).

Conventions: qubit 0 is the least significant bit; bitstrings and Pauli strings are written with qubit n-1 leftmost.

Exit codes: 0 pass, 1 a claim failed, 2 malformed payload, 3 needs moonlab but it is not installed.
