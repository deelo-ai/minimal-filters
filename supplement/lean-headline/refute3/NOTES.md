# Refuter #3 (lean-rest), focus: prior literature and how significant the result really is

## Re-check
Main.lean recompiled against work/out:
'Headline.MAIN' depends on axioms: [propext, Classical.choice, Quot.sound].
The definitions Filter, Spec, Simulates, PFDMDec and IsDeterministic in lean/Pfdm/Filter.lean
match Zhang–Shell under union semantics. Raw.Tileable is the standard 2^n x 2^n tiling with a fixed origin tile.

## Main finding: the conjunct shape of MAIN can be met by a trivial classical "reduction"
lean/Cheat.lean proves TRIVIAL_MAIN without sorry; it depends only on the standard axioms.
For every Raw R it shows R.Tileable <-> PFDMDec (cheat R.Tileable).toSpec 1, and the filter is
single-coloured, SSO, acyclic, has 2 vertices and 2 observations, and meets the same size and bit bounds.
`cheat P` decides P inside its colour function.
So the iff together with the size, SSO and acyclicity conjuncts says nothing about whether the map
R ↦ finalFilter R is a reduction. That rests on (i) people reading the noncomputable definitions
and (ii) the running time, which is not formalised. LEMMA_N2 is the part with real content
(a family recognised by an NFA with polynomially many states cannot be arbitrary).
Command:
  cd lean && \
  lake env bash -c "LEAN_PATH=\$LEAN_PATH:../supplement/lean-headline/work/out lean ../supplement/lean-headline/refute3/lean/Cheat.lean"

## Literature
- arXiv:2609.18261 (Senellart–Gnatenko, "Descriptive Complexity in Lean") is the earlier paper behind 2612.18682.
  It has 73 machine-checked completeness results over 14 classes, proved by first-order reductions
  with bridges to Turing machines. Library: github.com/PierreSenellart/descriptive-complexity. I could not
  reach it from here because GitHub access is not enabled for that repo. The track read the abstract of
  2612.18682 only and never checked which classes these libraries cover. So "no prior formalisation of a
  succinct/NEXP reduction" is not established, and running time is a gap that existing Lean infrastructure
  may close, not a barrier.
- Abstract of arXiv:2612.18682 (lit/abs.xml in this directory, and the track's own file): 134 PODS/ICDT
  hardness and completeness results, 115 of them machine-checked in Lean. Many database-theory results are
  NEXPTIME/EXPTIME-complete, so a prior Lean NEXP-hardness formalisation is plausible but unverified.
