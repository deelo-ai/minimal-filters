# Shared Python library

Exact tooling for small combinatorial filters (Zhang & Shell, ICRA 2022, Defs. 1–2), used by scripts in
several `supplement/` folders and by `papers/src/fig/example_fig1.py`. The scripts put this folder on
`sys.path` themselves; it is not a package.

| file | contents |
|---|---|
| `filters.py` | `Filter` (Def. 1), string semantics, trimming, subset construction `determinize`, exact `output_simulates` / `simulation_counterexample` (Def. 2), random generators, JSON/DOT I/O |
| `minimize.py` | exact minimisers for deterministic output simulators: SAT (python-sat) with several strategies, an independent backtracking search, brute force; `decide` (PFDM-DEC); a command-line interface |
| `gadgets.py` | `FilterBuilder` and the example constructions of Zhang–Shell (Figs. 1–3, Construction 13, Lemma 8, Theorem 11), `NFA` |
| `common.py`, `sso_sat.py` | helpers for single-output (SSO) filters: product families, shift registers, an SSO SAT minimiser, the product test |
| `open2_check.py` | generators for the box-graph / box-cycle instances used by `certified-solver/instances.py` |
| `fold_baseline.py` | `fold()`: the union-find fold baseline used by `certified-solver/runner.py` (method `fold`) |
| `tests/` | unit tests: `cd supplement/lib && python3 -m pytest -q` |

Requirements: Python 3, `python-sat` (`pip install python-sat`); `pytest` for the tests; `matplotlib` only for
the optional plotting helpers in `common.py`. Without python-sat the minimisers fall back to backtracking and
the SAT tests are skipped.

These modules were written for the earlier version of this work and are copied here unchanged, except that
the `sys.path` lines of `common.py` and `open2_check.py` now point at this folder.
