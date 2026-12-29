# Lean 4 Project: Zhang–Shell Filters in Lean 4 + Mathlib

This Lake project is the shared verification environment for every `.lean` file in the repository.

## Project Contents

- **`Pfdm/Filter.lean`** — Formalizes the core definitions of Zhang and Shell (ICRA 2022, Defs. 1–2): combinatorial filters $(V, V_0, Y, \tau, C, c)$, union semantics, determinism, output simulation, and the decision problem `PFDMDec F.toSpec k` ("there exists a deterministic filter with at most $k$ states that output-simulates $F$"). Lean files under `supplement/` import `Pfdm.Filter` so their theorems target these exact definitions.
- **`Pfdm/Upper.lean`** — Formalizes the subset construction and the $2^{|V|} - 1$ upper bound (imported as `Pfdm.Upper` by `supplement/lean-binary-alphabet/` and `supplement/lean-headline/work/BinMod.lean`).
- **`Pfdm/Table.lean`, `Pfdm/Core.lean`, `Pfdm/Construction.lean`** — Formalize the combinatorial core of the earlier union-semantics reduction (from Succinct 3-Colouring to PFDM-DEC). The headline theorems `main_reduction` and `main_min_size` in `Construction.lean` prove that for the explicit filter $F$ built from an $\ell$-reflexive NFA, $(F, 5 \cdot 2^\ell + 1)$ is a YES instance if and only if the NFA's conflict relation is 3-colourable, and otherwise every deterministic simulator has at least $5 \cdot 2^\ell + 2$ states.
- **`Pfdm/Examples.lean`, `Pfdm/ExamplesTop.lean`** — Non-vacuity checks confirming that both YES and NO instances occur on concrete finite inputs.
- **`Audit.lean`** — Runs `#print axioms` on the main theorems and sweeps all declarations in the `Pfdm` namespace to ensure no non-standard axioms are used.

**Scope of the formalization.** Lean checks the mathematical correctness and size bounds of the explicit constructions. Polynomial-time computability, membership in NEXP, and composition with the Papadimitriou–Yannakakis succinct colouring theorem are proved on paper only. File headers in `Pfdm/*.lean` cross-reference §2 and Appendix B of the theory paper. Some docstrings still reference labels from the earlier project report (`pfdm.tex`, not included here); see [`supplement/INDEX.md`](../supplement/INDEX.md#labels-of-the-earlier-report-pfdmtex) for the mapping to the current theory paper.

## Pinned Versions

- **Lean toolchain:** `leanprover/lean4:v4.38.0-rc2` (specified in `lean-toolchain`)
- **Mathlib:** commit `28937b8d861110361b10e1743d8059f5ce64e728` (pinned in `lakefile.toml`, with all transitive dependencies pinned in `lake-manifest.json`)

Build artefacts under `.lake/` are git-ignored.

## Building and Checking

```sh
cd lean
lake exe cache get          # downloads prebuilt Mathlib for the pinned commit (requires network; several GB)
lake build                  # expected: "Build completed successfully"
lake env lean Audit.lean    # expected: "checked 753 declarations in namespace Pfdm; non-standard axioms: []"
```

To verify any standalone Lean file elsewhere in the repository, run it from `lean/`:

```sh
cd lean && lake env lean ../supplement/fixed-k/lean/Param.lean
```

The multi-module formalization of the main theorem has its own build script that runs against this project: `supplement/lean-headline/work/build.sh` (see [`supplement/lean-headline/README.md`](../supplement/lean-headline/README.md)).

**Offline setup.** If the Mathlib build cache cannot be reached, clone Mathlib at the pinned commit, build it locally, and symlink Mathlib and its dependencies (`mathlib`, `batteries`, `aesop`, `Qq`, `proofwidgets`, `importGraph`, `LeanSearchClient`, `plausible`, `Cli`) into `lean/.lake/packages/`; `lake build` will then run offline.

## Recorded Verification Output

With Lean `4.38.0-rc2` and Mathlib `28937b8`:

- `lake build` completes with `Build completed successfully (1615 jobs)`.
- `lake env lean Audit.lean` reports only the standard axioms (`propext`, `Classical.choice`, `Quot.sound`, or subsets thereof) and finishes with `checked 753 declarations in namespace Pfdm; non-standard axioms: []`.
- There are no occurrences of `sorry`, `admit`, or `native_decide` anywhere in `Pfdm/`.
