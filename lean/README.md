# Lean project: Zhang–Shell filters in Lean 4 + Mathlib

This is the Lake project that every Lean file of the repository is checked against.

* `Pfdm/Filter.lean` formalises the definitions of Zhang & Shell (ICRA 2022, Defs. 1–2): filters
  `(V, V₀, Y, τ, C, c)`, union semantics, determinism, output simulation, and the decision problem
  `PFDMDec F.toSpec k` ("some deterministic filter with at most `k` states output-simulates `F`").
  The Lean files in `supplement/` import it (`import Pfdm.Filter`), so their theorems are about these
  definitions.
* `Pfdm/Upper.lean`: the subset construction and the `2^|V| − 1` upper bound (imported as `Pfdm.Upper`
  by the files in `supplement/lean-binary-alphabet/` and by `supplement/lean-headline/work/BinMod.lean`).
* `Pfdm/Table.lean`, `Pfdm/Core.lean`, `Pfdm/Construction.lean`: the combinatorial core of the earlier
  union-semantics reduction (Succinct 3-Colouring to PFDM-DEC). The main statements are
  `main_reduction` and `main_min_size` in `Construction.lean`: for the explicit filter `F` built from an
  `ℓ`-reflexive NFA, `(F, 5·2^ℓ + 1)` is a YES instance iff the NFA's conflict relation is 3-colourable,
  and every deterministic simulator has at least `5·2^ℓ + 2` states otherwise.
* `Pfdm/Examples.lean`, `Pfdm/ExamplesTop.lean`: non-vacuity checks (both answers occur on finite inputs).
* `Audit.lean`: `#print axioms` for the main statements and a sweep over all declarations of namespace
  `Pfdm`.

What is checked is the correctness of explicit constructions and their size statements. Polynomial
running time, membership in NEXP and the composition with the Papadimitriou–Yannakakis succinct
colouring theorem are proved on paper only. The headers of `Pfdm/*.lean` point to
the theory paper (§2 and Appendix B). Some docstrings still name results of the earlier report of this
project (`pfdm.tex`, not included); `supplement/INDEX.md` (section "Labels of the earlier report") maps
them to the theory paper.

## Pins

* Lean toolchain: `leanprover/lean4:v4.38.0-rc2` (`lean-toolchain`).
* Mathlib: commit `28937b8d861110361b10e1743d8059f5ce64e728` (`lakefile.toml`; all dependencies are pinned
  in `lake-manifest.json`).

Build products (`.lake/`) are git-ignored.

## Build and check

```sh
cd lean
lake exe cache get          # prebuilt Mathlib for the pinned commit (needs network; several GB)
lake build                  # expect "Build completed successfully"
lake env lean Audit.lean    # expect "checked 753 declarations in namespace Pfdm; non-standard axioms: []"
```

A single Lean file elsewhere in the repository is checked from this folder, for example

```sh
cd lean && lake env lean ../supplement/fixed-k/lean/Param.lean
```

The multi-module development of the main theorem has its own build script, which runs inside this
project: `supplement/lean-headline/work/build.sh` (see `supplement/lean-headline/README.md`).

If the Mathlib cache cannot be reached, clone Mathlib at the pinned commit, build it, and symlink it
and its packages into `lean/.lake/packages/` (`mathlib`, `batteries`, `aesop`, `Qq`, `proofwidgets`,
`importGraph`, `LeanSearchClient`, `plausible`, `Cli`); `lake build` then runs offline.

Recorded result (Lean 4.38.0-rc2, Mathlib `28937b8`): `lake build` prints `Build completed successfully
(1615 jobs)`; `lake env lean Audit.lean` reports only the standard axioms `propext`, `Classical.choice`
and `Quot.sound` (or a subset) and ends with `checked 753 declarations in namespace Pfdm; non-standard
axioms: []`. There is no `sorry`, `admit` or `native_decide` in `Pfdm/`.
