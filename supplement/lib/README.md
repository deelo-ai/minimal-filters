# Shared Python Library

This folder contains exact Python utilities for working with small combinatorial filters under Zhang and Shell's definitions (ICRA 2022, Defs. 1–2). Several tracks in `supplement/` and the figure script `papers/src/fig/example_fig1.py` import from here directly by adding this folder to `sys.path` (it is not packaged as a pip-installable library).

| File | Description |
|---|---|
| `filters.py` | `Filter` (Def. 1), string semantics, trimming, subset construction (`determinize`), exact `output_simulates` and `simulation_counterexample` (Def. 2), random filter generators, and JSON/DOT I/O |
| `minimize.py` | Exact minimizers for deterministic output simulators using SAT (`python-sat`, multiple strategies), an independent backtracking search, and brute force; `decide` (PFDM-DEC); and a CLI |
| `gadgets.py` | `FilterBuilder`, `NFA`, and reference implementations of Zhang–Shell's example constructions (Figs. 1–3, Construction 13, Lemma 8, Theorem 11) |
| `common.py`, `sso_sat.py` | Helpers for string-single-output (SSO) filters: product families, shift registers, an SSO SAT minimizer, and the product test |
| `open2_check.py` | Generators for the box-graph and box-cycle instances used by `certified-solver/instances.py` |
| `fold_baseline.py` | `fold()`: the union-find folding baseline used by `certified-solver/runner.py` (`fold` method) |
| `tests/` | Unit test suite: run with `cd supplement/lib && python3 -m pytest -q` |

## Requirements

- Python 3 and `python-sat` (`pip install python-sat`)
- `pytest` (only for running `tests/`)
- `matplotlib` (only for the optional plotting helpers in `common.py`)

If `python-sat` is not installed, the minimizers fall back to backtracking and the SAT-based tests are skipped.

These modules were originally written for the earlier version of this project and are preserved here unchanged, aside from updating the `sys.path` lines in `common.py` and `open2_check.py` to point to this folder.
