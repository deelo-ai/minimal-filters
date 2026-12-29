# Index of Results

This index maps every numbered theorem, proposition, corollary, conjecture, and open problem in both papers — along with the lemmas tracked by each paper's verification appendix — to its supporting evidence:

- where to find the complete proof;
- the corresponding Lean 4 file and main declarations, where formalized;
- a reproduction command that checks the result on small instances, where applicable;
- its overall verification status.

All result numbers match [`papers/theory.pdf`](../papers/theory.pdf) and [`papers/robotics.pdf`](../papers/robotics.pdf). Status summaries are condensed from Appendix A of each paper, which is authoritative. Because the working reports inside `supplement/` sometimes use internal track names or labels (such as "Theorem N1" or "Theorem B"), the [Supplement folders](#supplement-folders) section below cross-references them to the paper numbers, and [Labels of the earlier report](#labels-of-the-earlier-report-pfdmtex) translates legacy references to `pfdm.tex`.

### Verification Labels

- **Lean:** Formalized in Lean 4 + Mathlib with no `sorry`, depending only on standard axioms.
- **Lean core:** Only the named combinatorial core is formalized in Lean.
- **Paper:** Written proof audited by separate AI agents (*checking agents*). No result has been reviewed by a human expert.
- **Computation:** Exact verification on finite test instances.
- **Cited:** External theorem from the literature, not re-proved here.

### Running the Checks

Run all commands from the repository root:

- **Python:** Requires `python-sat`, plus `numpy` and `scipy` for the linear-programming checks.
- **Lean:** Initialize the `lean/` project once with `(cd lean && lake exe cache get && lake build)`.
- **Single Lean files:** Check with `(cd lean && lake env lean ../supplement/<path>)` (the tables below list only `<path>`). Two multi-module developments — `lean-headline/work/` and `lean-subcube-chain/` — use their own `build.sh` scripts, and `lean-headline/refute3/lean/Cheat.lean` requires the headline build first (see the Thm 7.1 row).
- Text after `→` indicates the tail of the expected output.
- Commands marked `†` require external building-map datasets not included in this repository (see [`docs/DATA.md`](../docs/DATA.md)).

## Theory paper

### Main theorems

| # | Result | Full proof | Lean (file: declarations) | Check | Status |
|---|---|---|---|---|---|
| Thm 1.1 | PFDM-DEC with binary k is NEXP-complete; hard for acyclic SSO filters with 2 observations and 2 colours | §7.1, assembling §§3–6 | via Thm 7.1 | the headline build under Thm 7.1 | Lean for the construction only; running time on paper; tiling cited [Fur84] |
| Thm 1.2 | Succinct Gold theorem: (i) DISJOINT-SEP is NEXP-complete, already over {a,b}; (ii) still hard for unambiguous NFAs; (iii) in NP if one side is a DFA | (i) §7.1; (ii) Thm 8.1; (iii) Thm 8.2(a) | (i) for a growing alphabet: `lean-headline/work/TheoremC.lean`: `Pfdm.pfdm_iff_sep`, with Thm 7.1 | `(cd supplement/subcube-hit && python3 -B equiv_check.py)` → `Theorem C identities verified on 120 random instances`; Lean: the headline build (Thm 7.1) | (i) Lean (growing alphabet) and paper ({a,b}); (ii)–(iii) see §8 |
| Thm 7.1 | The Lean theorem: correctness and polynomial size of the explicit chain Tiling → SUBCUBE-HIT → SSO filter → separation | §7.2; [`lean-headline/README.md`](lean-headline/README.md) | `lean-headline/work/Main.lean`: `Headline.MAIN`, `LEMMA_N2`; axiom audit `Audit3.lean`. A trivial non-uniform map also satisfies the statement (`lean-headline/refute3/lean/Cheat.lean`, `TRIVIAL_MAIN`), see §7.2 | `(cd supplement/lean-headline/work && ./build.sh)` (all 23 modules and the audit, 3–5 minutes) prints `checked 1399 theorem/def declarations (incl. auxiliary) in 23 modules; non-standard axioms: []`, then per-module counts and five compiler-generated names (`*_unsafe_rec`, `*.ctorIdx._impl`): code-generation helpers that the kernel does not use, see [`lean-headline/README.md`](lean-headline/README.md). `Cheat.lean`, after the headline build: `(cd lean && lake env bash -c "LEAN_PATH=\$LEAN_PATH:../supplement/lean-headline/work/out lean ../supplement/lean-headline/refute3/lean/Cheat.lean")` → `'Cheat.TRIVIAL_MAIN' depends on axioms: [propext, Classical.choice, Quot.sound]` | Lean |

### Preliminaries and upper bounds (§2)

| # | Result | Full proof | Lean (file: declarations) | Check | Status |
|---|---|---|---|---|---|
| Lemma 2.2 | Basic facts (normal form of simulators) | §2.1 | `fixed-k/lean/Param.lean`: `pfdmDec_iff_fin` | Lean file | Lean, paper |
| Thm 2.3 | Membership: PFDM-DEC with binary k is in NTIME(2^O(n)) ⊆ NEXP | §2.2 | – | – | Paper |
| Thm 2.4 | Polynomial budgets: PSPACE-complete for k ≤ p(n), PSPACE-hard at k = 1 | §2.2 | – | – | Paper; essentially implicit in [ZS22] |
| Lemma 2.6 | Cell lemma for SSO filters | §2.3; [`subcube-hit/README.md`](subcube-hit/README.md) Lemma 1.2 | `sso-nexp-hardness/lean/SSO.lean`: `Pfdm.sso_pfdmDec_iff_cover` (equivalent cover form) | Lean file | Lean (equivalent form), paper |
| Thm 2.7 | Product test for a deterministic candidate ([ZS22b, Lemma 11]) | §2.3 | – | – | Paper; from [ZS22b] |
| Cor 2.8 | SSO PFDM-DEC with polynomially bounded k is NP-complete (NP-hard at k = 4) | §2.3 | – | – | Paper |
| Lemma 2.9 | minsep is the least closed Bad_sep-independent cover | §2.4; `subcube-hit/README.md` Lemma 2.1 | – | – | Paper |

### Sections 3–6: the reduction chain

| # | Result | Full proof | Lean (file: declarations) | Check | Status |
|---|---|---|---|---|---|
| Thm 3.1 | Theorem C: SSO filters and separation instances are inter-reducible, with minsep = max(min(F), 2) | §3; `subcube-hit/README.md` Theorem C | variant of (i): `lean-headline/work/TheoremC.lean`: `Pfdm.pfdm_iff_sep`, `sep_disjoint`; (ii) not formalised | `(cd supplement/subcube-hit && python3 -B equiv_check.py)` → `Theorem C identities verified on 120 random instances` | (i) Lean variant, paper, computation; (ii) paper, computation |
| Cor 3.2 | Binary alphabet: a two-colour SSO filter over {a,b} is a separation instance | §3 | – | – | Paper |
| Lemma 4.2 | Antipodal bit gadget | §4.2; `subcube-hit/README.md` Lemma N.1 | `subcube-hit/lean/Gadget.lean`: `pair_hits_gadget`, `two_points_classify`, `test_reads_bit` | Lean file | Lean, paper |
| Lemma 4.3 | Presentation: a polynomial layered NFA (and, in a sketch, a single DFA) for the family | §4.3 (NFA in full, DFA sketched); `subcube-hit/README.md` Lemma N.2 | an alternative NFA: `LEMMA_N2` in `lean-headline/work/Main.lean` (from `LemmaN2.lean`) | `(cd supplement/lean-subcube-chain && python3 -B n2check/lean_family_vs_nfa.py 77 6 1 4)` → `OK: 6 instances` | NFA: Lean (alternative NFA), paper, computation; DFA: paper sketch, size measured on 18 instances |
| Thm 4.4 | SUBCUBE-HIT is NEXP-complete (h = K iff tileable) | §4.4; `subcube-hit/README.md` Theorem N1 | `lean-headline/work/Tiling.lean`: `TilingN1.N1`, `TilingN1.N1_exact`, `TilingN1.budget_eq` | `(cd supplement/subcube-hit/nexp && python3 -B subcube_nexp.py 3 20 1 3)` → `OK: 20 instances (tiling exists: 5, not: 15); …` | Lean for the explicit family; membership on paper; DFA form uses the sketch of Lemma 4.3 |
| Thm 5.2 | Embedding of SUBCUBE-HIT into SSO filters: h·T + 3 ≤ min(F_N) ≤ h·T + P_max + 2 | §5.2; `subcube-hit/README.md` Theorem B; floor identity in [`exact-spec-gap-transfer/README.md`](exact-spec-gap-transfer/README.md) | `lean-headline/work/ThmBLower.lean`, `ThmBUpper.lean`, `ThmBSSO.lean`: `ThmB.thmB`, `ThmB.thmB_bounds`, `ThmB.lower`, `ThmB.upper`, `ThmB.FB_sso` | headline build (Thm 7.1) | Lean, paper |
| Cor 5.3 | The chromatic number of the conflict graph of Det(F) is NEXP-hard for SSO filters | §5.2 | – | – | Paper |
| Lemma 5.4 | Colour compression to two colours | §5.3; [`sso-nexp-hardness/README.md`](sso-nexp-hardness/README.md) Lemma 7.1 | `lean-headline/work/SSOCover.lean`: `Pfdm.compress_iff`, `Pfdm.F2_sso` | headline build | Lean, paper |
| Thm 6.2 | Exact alphabet reduction Bin(G) to two observations | §6, with Lemmas 6.3–6.6 | `lean-headline/work/BinMod.lean`, `ExtraMod.lean`: `Bin.minStates_binFin`, `Bin.binFin_iff`, `bin_sso`, `bin_acyclic` | `(cd supplement/ufa-hardness-second-proof && python3 -B test_bin2.py 101 25)` → `summary {True: 25} …` | Lean, paper, computation (170 filters) |
| Lemmas 6.3–6.6 | Reached sets, upper bound, separated phases, extraction of a simulator | §6 | as Thm 6.2 | – | Lean, paper |

### Section 8: unambiguous and deterministic presentations

| # | Result | Full proof | Lean (file: declarations) | Check | Status |
|---|---|---|---|---|---|
| Thm 8.1 | DISJOINT-SEP stays NEXP-hard for acyclic UFAs (polynomial alphabet; {a,b} via Bin′) | §8.1 (two proofs); Bin′ only in `sso-nexp-hardness/README.md`; second proof in [`ufa-hardness-second-proof/README.md`](ufa-hardness-second-proof/README.md) | core: Lemma 8.3 and Helly (below) | `(cd supplement/ufa-hardness-second-proof && python3 -B test_unamb.py 1 2 3 3 4242)` → `summary {True: 3}` | Paper, Lean cores, computation (78 instances); checked less thoroughly; the second proof needs the DFA of Lemma 4.3 |
| Thm 8.2 | Succinctness dichotomy: (a) in NP if one side is a DFA; (b) NEXP-hard otherwise | §8: proof of (a); (b) is Thm 8.1 | – | – | Paper |
| Lemma 8.3 | Local injectivity implies unambiguity | §8.1 | `ufa-hardness-second-proof/lean/UnambLemma.lean`: `run_unique_of_locInj`, `unambiguous_of_spine` | Lean file | Lean, paper |
| Lemma 8.4 | For a DFA N, F_N is locally injective on reached sets | §8.1 (sketch); `ufa-hardness-second-proof/README.md` | – | – | Paper |
| Thm 8.5 | h(T+1) ≤ minsep ≤ hT + P_max + 2 for the separation instance of Thm 5.2 | §8.1; `ufa-hardness-second-proof/README.md` | Helly and counting: `ufa-hardness-second-proof/lean/SubcubeHelly.lean`: `subcube_helly`, `hitting_le_classes` | `(cd supplement/ufa-hardness-second-proof && python3 -B sep_gap.py 3 1 3 991)` → `min_sep=12 h(T+1)=12 equal=True`, `summary {True: 3}` | Paper, Lean core, computation (119 families) |

### Section 9: approximation

| # | Result | Full proof | Lean (file: declarations) | Check | Status |
|---|---|---|---|---|---|
| Hypothesis H | (unnumbered) The label-cover hypothesis behind Thm 9.2 | §9.1; [`union-inapprox-base/README.md`](union-inapprox-base/README.md) | core: `union-inapprox-base/lean/LCHyp.lean` | – | Paper, Lean core; rests on cited PCP and parallel-repetition theorems |
| Lemma 9.1 | Reached sets of the power construction | §9.1 (sketch); [`union-inapprox/README.md`](union-inapprox/README.md) | – | `(cd supplement/union-inapprox && python3 -B code/check_leanpow.py 77 25 noexact 4)` → `ALL OK {'ok': 25}` | Paper, computation |
| Thm 9.2 | Under H, GapPFDM with ratio 2^(n^(1−ε)) is NEXP-hard (union specifications) | §9.1; `union-inapprox/README.md` Theorem N | – | `(cd supplement/union-inapprox/code && python3 -B check_params.py)` → `OK` | Paper, conditional on H; computation (180 + 500 instances) |
| Thm 9.4 | Sandwich for co-normal powers: minsep(A) ≤ minsep(D_k A) ≤ max(2, minsep(A)^k), and more | §9.2 (sketch); [`exact-spec-gap-products/README.md`](exact-spec-gap-products/README.md) §3 (Theorem P) | `exact-spec-gap-products/lean/GapClosure.lean`: `frac_clique_conormal`, `dist_states_differ`, `double_count` | `(cd supplement/exact-spec-gap-products/code3 && python3 -B graphs_nolo.py K2)` → `sep(A)=2 chi(G*G)=4 sep(D2)=4 P(c)ok=True P(b)ok=True` | Paper, Lean core, computation (6 graphs) |
| Thm 9.5 | Exact specifications: NP-hard to approximate minsep within 2^(N^δ) for δ < 1/3 (some δ′ > 0 for 2-colour SSO filters) | §9.2; `exact-spec-gap-products/README.md` §5 (Theorem G) | core (see the folder README) | – | Paper, Lean core; cites [FK98, Zuc07] |

### Section 10: fine-grained bounds

| # | Result | Full proof | Lean (file: declarations) | Check | Status |
|---|---|---|---|---|---|
| Thm 10.1 | Fixed k: ETH-tight exponents 2^Θ(\|Y\|+\|V\|) | §10.1 (sketch); [`fixed-k/README.md`](fixed-k/README.md) Theorems A–D and T | `fixed-k/lean/Param.lean`: `pfdmDec_iff_fin`, `pfdmDec_pad_iff` | logs in `supplement/fixed-k/deep2/`, commands in `fixed-k/README.md` | Paper, Lean core, computation |
| Thm 10.2 | Nondeterminism bounded by g costs n^Θ(g) | [`bounded-nondeterminism/README.md`](bounded-nondeterminism/README.md) Theorems 1, 3, 4 | core: `bounded-nondeterminism/lean/BlockInc.lean` | Lean file; computations in the folder README | Paper, Lean core, computation |

### Appendix B: union specifications

All proofs are in Appendix B. B.11 and B.12 reproduce the earlier union-semantics reduction of this
project.

| # | Result | Lean (file: declarations) | Status |
|---|---|---|---|
| Lemma B.1, Lemmas B.4–B.10 | Merging initial vertices; the source NFA, reached sets, output table, rigid clique, completeness, soundness | – (their combination, Thm B.11, has a Lean core) | Paper |
| Fact B.2 | Succinct 3-Colouring is NEXP-complete (Papadimitriou–Yannakakis) | – | Cited [PY86] |
| Thm B.11 | Exact identity: (N, ℓ) is 3-colourable iff min(F) ≤ 5·2^ℓ + 1 | `lean/Pfdm/Construction.lean`: `main_reduction`, `main_min_size` | Lean (core), paper |
| Thm B.12 | NEXP-hardness under union semantics, already for acyclic filters with one colour per vertex | as B.11 | Paper; Lean core; cites [PY86] |
| Cor B.13 | PFDM-DEC ∈ PSPACE iff PSPACE = NEXP; not in NP ∪ coNP; not in NTIME(2^(n^ε)) | – | Paper |
| Thm B.14 | Part (c) of Cor B.13 | – | Paper |
| Thm B.15 | Not NEXP-hard for \|C\| = 1 or \|Y\| = 1, so (2, 2) is the least hard pair | – | Paper |
| Lemmas B.16, B.17, B.19 | Lassos; a single run suffices; dilation | – | Paper |
| Thm B.18 | One-letter alphabet: coNP-complete, hard for every fixed k ≥ 1 | – | Paper |
| Thm B.20 | NEXP-complete on acyclic filters of several restricted kinds | – | Paper |
| Lemmas B.22–B.24 | Shape, projection, prefix tree (for Thm B.20) | – | Paper |
| Thm B.25 | The NP side: NP when the number of information states is polynomial | – | Paper |
| Prop B.26 | Acyclic filters: NEXP-complete (binary k); Σ₂P, NP-hard at k = 4, coNP-complete at k = 1 (unary k) | – | Paper |
| Prop B.27 | A shift register | – | Paper |
| Thm B.28 | Inapproximability below 3/2 | – | Paper |
| Lemma B.30, Thm B.31 | Output table and exact identity for box presentations | – | Paper |
| Lemma B.32 | 3-colouring to hypergraph 2-colouring | – | Paper |
| Thm B.33 | No \|V\|^(1−ε)-approximation unless P = NP, already for deterministic input | – | Paper |
| Cor B.34 | Separating DFAs, union variant: NEXP-complete over {a,b} | – | Paper |

The Lean core is checked with `(cd lean && lake build && lake env lean Audit.lean)` →
`checked 753 declarations in namespace Pfdm; non-standard axioms: []`.

### Appendix C: barriers

| # | Result | Full proof | Lean (file: declarations) | Check | Status |
|---|---|---|---|---|---|
| Items 1–2 | Self-products give only additive or bounded gains | App. C; `exact-spec-gap-products/README.md` §2 (Theorem A) | `exact-spec-gap-products/lean/GapClosure.lean`: `additive_barrier` | Lean file | Paper, Lean inequality |
| Item 3 | Cell-certified soundness cannot give a multiplicative gap | App. C; [`exact-spec-cell-barrier/README.md`](exact-spec-cell-barrier/README.md), `exact-spec-gap-transfer/README.md` | averaging step, in the folders' `lean/` | LP checks in the folders | Paper, modulo [LN93] |
| Item 4 | Wildcard designs are capped | App. C; [`exact-spec-wildcard-barrier/README.md`](exact-spec-wildcard-barrier/README.md) | `exact-spec-wildcard-barrier/lean/Wildcard.lean`, `WeightClass.lean` | `(cd supplement/exact-spec-wildcard-barrier/code && python3 -B weight_class.py 7 50 2)` → `violations 0`; `(cd supplement/exact-spec-wildcard-barrier/code && python3 -B verify_ca.py ../refute1/ca510_N70.txt 5)` → `uncovered t-sets=0 -> CA: True` | Paper, Lean core, computation (640 instances) |
| Item 5 | The family Y_n, on which closure beats every cell argument | App. C; `exact-spec-cell-barrier/README.md` | lower bound: `exact-spec-cell-barrier/lean/CellCover.lean`: `lower` | `(cd supplement/exact-spec-cell-barrier/code && python3 -B compactfam.py 4)` → `kappa=3 no_4_state_sep=True explicit_5_state_DFA_separates=True` | Paper, Lean lower bound, computation (n ≤ 9) |
| Conj C.1 | minsep(D_k A) = minsep(A)^k for every acyclic A | – | – | evidence in `exact-spec-gap-products/README.md` | Conjecture; ≥ 60 instances at k = 2, no counterexample |

## Robotics paper

Each topic folder's `README.md` ends with its full reproduction commands.

| # | Result | Full proof | Lean (file: declarations) | Check | Status |
|---|---|---|---|---|---|
| Lemma 2.4 | Clique bound | standard [OS17, SMRO17] | – | – | Standard |
| Obs 3.1 | The examples of Zhang–Shell (WAFR 2022) are consistent with reading R1, not with the literal reading R2 | §3.1 | – | – | Reading of the text |
| Lemma 3.2 | Saturation (Lemma S) | §3.1; [`wafr22-smo-literal/README.md`](wafr22-smo-literal/README.md) | – | used by all smo checks | Paper |
| Thm 3.3 | fm(df → smo) under R2 is PSPACE-complete | §3.2; `wafr22-smo-literal/README.md` | `wafr22-smo-literal/lean/RigidTrack.lean`: `rigid_unique`, `rigid_exists`, `step`, `track` | `(cd supplement/wafr22-smo-literal && python3 -B v2/r2red.py 1 60)` → `instances 60 universal 39 agree (min<=k iff universal, and min>k-1) 60` | Paper, Lean core, computation (360 instances) |
| Thm 3.4 | fm(df → smo) under R1 is PSPACE-complete | §3.3 (outline); [`wafr22-smo-relaxed/README.md`](wafr22-smo-relaxed/README.md) | `wafr22-smo-relaxed/lean/R1Core.lean`: `step`, `colour_sub`, `rigid_unique`, `wildcard`, … | solver: `(cd supplement/wafr22-smo-relaxed && python3 -B validate.py 5 300)` → `bad 0 …`; reduction runs (`red_smo.py`) in the README | Paper, Lean core, computation (168 + 560 instances) |
| Obs 3.5 | Without the padding letter the construction is not a reduction | §3.3 | – | log `supplement/wafr22-smo-relaxed/nopad_s4.txt` | Computation (27 of 28 NO instances have min ≤ k) |
| Thm 3.7 | Under R1, smo stays PSPACE-complete with singleton colours | §3.3 (idea); [`wafr22-sso-open-half/README.md`](wafr22-sso-open-half/README.md) | remark: `wafr22-sso-open-half/refute3/SsoLVacuous.lean` | `(cd supplement/wafr22-sso-open-half && python3 -B intendedA.py 5 400)` → `{(False, False, False, None): 168, (True, True, False, False): 232}` | Paper, computation |
| Lemma 3.9 | Extended fooling sets | §3.4 | `wafr22-sso-open-half/lean/ProbeCollapse.lean`: `ext_fooling_card`, `ext_fooling_surj` | Lean file | Lean |
| Prop 3.10 | Coexistence and exact-budget collapse | §3.4 | `wafr22-smo-relaxed/lean/SSOBarrier.lean`: `coexist`, `reach_subsingleton_of_disjoint`, `succ_unique_of_disjoint` | Lean file | Lean plus a routine step |
| Thm 3.11 | Probe collapse: min_sso ≤ k iff min_det ≤ k | §3.4 | `wafr22-sso-open-half/lean/ProbeCollapse.lean`: `probe_collapse` | Lean file | Lean plus a routine step |
| Problem 3.12 | Open: is fm(df → sso) under R1 PSPACE-hard? | §3.4. The "tracker" route was refuted | `wafr22-sso-open-half/lean/TrackerDeath.lean`: `tracker_death` | `wafr22-sso-open-half/README.md` | Open |
| Lemma 4.1 | Derived filter of a beam world | §4.1; [`beam-worlds/README.md`](beam-worlds/README.md) | – | – | Paper |
| Thm 4.2 | Exact universality: every filter is a planar grid beam world | §4.2 (idea); `beam-worlds/README.md` | – | `(cd supplement/beam-worlds/v2 && python3 -B t_labels.py 6 3 hard 2 dir4,und5)` → `checks 4 mismatches 0 …` | Paper, computation (333 + 161 checks) |
| Cor 4.3 | Transfer of all hardness results to beam worlds | §4.2 | – | – | Paper |
| Prop 4.4 | One undirected label: min ≤ 2 | §4.2 | `beam-worlds/lean/OneLabel.lean`: `two_states` | `(cd supplement/beam-worlds/v2 && python3 -B onelabel.py 4 1000)` → `checked 1000 mismatches 0 …` | Paper, Lean core, computation |
| Thm 5.1 | k = 1 classification of beam worlds | §5.1; `beam-worlds/README.md`, [`alias-free-worlds/README.md`](alias-free-worlds/README.md) | `beam-worlds/lean/RevProbe.lean`: `refute_iff`, `run_cancel`, `run_back` | `(cd supplement/beam-worlds/v2 && python3 -B rev_k1.py 1 400 dir)` → `… claimA mismatches 0 claimB mismatches 0 …`; `(cd supplement/beam-worlds/v2 && python3 -B cnf_rev.py 1 200 dir)` → `… mismatches 0 …` | Paper, Lean core, computation |
| Lemma 5.3 | Pumping and free killing | §5.2 | `alias-free-worlds/lean/Pump.lean`: `pump`, `refutation_preserved`, `unkillable_survives`, … | Lean file | Lean (generic) |
| Lemma 5.4 | Unkillable tokens move by a group | §5.2 | – | groups up to S₉ | Classical |
| Thm 5.5 | Verification is in coNP for injective (alias-free) worlds | §5.2 (outline); `alias-free-worlds/README.md` §2 | via Lemma 5.3 | `(cd supplement/alias-free-worlds/code && python3 -B certcheck.py 1 400 rev)` → `… 'sound_fail': 0, 'word_fail': 0 …` | Paper, computation (9,765 pairs) |
| Cor 5.6 | Σ₂P for unary k | `alias-free-worlds/README.md` §3.1 | – | – | Paper |
| Cor 5.7 | One state, injective worlds: coNP-complete | `alias-free-worlds/README.md` §3.2 | – | – | Paper |
| Cor 5.8 | Acyclic dock components | `alias-free-worlds/README.md` §3.3 | – | `(cd supplement/alias-free-worlds/code && python3 -B test_tree_k1.py 32 300)` → `{'agree': 738, 'mismatch': 0, …}` | Paper, computation |
| Thm 5.9 | Permutation worlds: optimal estimators are coset automata of least index | §5.3 (outline); [`permutation-and-reversible-worlds/README.md`](permutation-and-reversible-worlds/README.md) §5.2 | – | `(cd supplement/permutation-and-reversible-worlds && python3 -B group_test.py 101 40 5 dir)` → `… checked 40 mismatches 0 …` | Paper, computation (1,050 + 2,193 worlds) |
| Cor 5.10 | Group worlds: Σ₂P for every k, coNP-hard for fixed k | `permutation-and-reversible-worlds/README.md` | – | – | Paper |
| Thm 5.11 | Binary budgets: NEXP-complete on reversible alias-free beam worlds | §5.4 (idea); `permutation-and-reversible-worlds/README.md`, `beam-worlds/README.md` | – | `(cd supplement/permutation-and-reversible-worlds && python3 -B test_revnexp.py 1 10 1 2)` → `SUMMARY seed=1 N=10 m=1 n=2 bad=0` | Corrected paper proof, **not re-checked by an independent checking agent**; computation |
| Thm 6.1 | Monotone corridors: min(F) ≤ 2^(n−1) | §6.1; [`corridors/README.md`](corridors/README.md) | – | `(cd supplement/corridors/v3 && python3 -B checkC.py 7)` → `n=7: 64 blocks = 2^(n-1), closed under all 28814 monotone partial functions: OK` | Paper, computation |
| Prop 6.2 | The corridor bound is tight for n ≤ 28 and n = 30 | [`corridor-tightness-and-ring/README.md`](corridor-tightness-and-ring/README.md) §2 | – | C program `supplement/corridor-tightness-and-ring/r2/poibb3.c` (build with `gcc -O2`), see the README | Computer-assisted (single C program for n ≥ 20) |
| Thm 6.3 | A two-letter ring needs 2^n − 1 states | §6.2 (outline); `corridor-tightness-and-ring/README.md` | `corridor-tightness-and-ring/lean/RingBound.lean`: `ring_finite_7_20` (by `decide`) | `(cd supplement/corridor-tightness-and-ring && python3 -B ringcheck.py 4 300 1)` → `… violations 0` | Paper (n ≥ 7), SAT (n ≤ 6), Lean for n = 7..20 |
| Thm 6.4 | Corridors with offices and anonymous detectors | §6.3 (outline); [`synthetic-floor-plans/README.md`](synthetic-floor-plans/README.md) | `synthetic-floor-plans/lean/PropA.lean`: `selfsust`, `correct`, `lb2`, `lb3`, … | `(cd supplement/synthetic-floor-plans/r2 && python3 -B thmA_full.py 4 300)` → `bad 0 []` | Paper, Lean core, computation (33,866 exhaustive + 3,000 random) |
| Lemma 7.2 | Localisation | §7.1 | `real-building-maps/lean/IdBeamsFull.lean`: `loc` | Lean file | Lean |
| Thm 7.3 | Unique beams, connected, n ≥ 3: U_det = n iff the room graph is triangle-free; n + 1 ≤ U_det ≤ n + t + 1 otherwise | §7.2; [`real-building-maps/theorem_idbeams.md`](real-building-maps/theorem_idbeams.md) Theorem 1 | `real-building-maps/lean/IdBeamsFull.lean`: `min_ge`, `upper`, `lower`, `lower_tri`, `min_gt_of_triangle`, `exists_n_iff` | `(cd supplement/real-building-maps/code && python3 -I idbeam_small.py 5)` → `… triangle-free violations: 0` | Lean except the upper bound n + t + 1 (paper, computation) |
| Thm 7.4 | Any multigraph: exact value when there is no triangle | §7.3; `real-building-maps/theorem_idbeams.md` Theorem 3 | connected case as Thm 7.3 | refuters' checks listed in `theorem_idbeams.md` | Paper, computation (≈ 2,300 random, 54 rewired) |
| Cor 7.5 | Partial instrumentation | §7.3; `real-building-maps/theorem_idbeams.md` Corollary 1 | – | † `(cd supplement/real-building-maps/code && python3 -I quotient_check.py ../csv/ipa.jsonl)` | Paper, computation (1,141 real instances) |
| Thm 7.6 | Localisation-status reporter: L_st = N₃ + χ′_s(G₃) + 1 | §7.4 (outline); `real-building-maps/theorem_idbeams.md` Theorem 2 | – | `(cd supplement/real-building-maps/code && python3 -I idbeam_small_L.py 5)` → `# n=5: 21 graphs, 0 mismatches` | Paper, computation |
| §8 | Certified minima on 20 ipa maps and 1,000 HouseExpo plans | §8; [`real-building-maps/README.md`](real-building-maps/README.md), [`certified-solver/README.md`](certified-solver/README.md) | certificate lemmas: `certified-solver/lean/` | solver cross-check: `(cd supplement/certified-solver && python3 -B test_cross.py 50)` → `instances 50 mismatches 0`; certificates: † `python3 -I supplement/certified-solver/check_cert.py <filter.json> <cert.json>` (needs `drat-trim` for SAT lower bounds) | Certificates checked by an independent checker and `drat-trim` |

The Lean files for the robotics paper are listed in its Appendix B. Each file can be checked individually with `(cd lean && lake env lean ../supplement/<topic>/lean/<File>.lean)`.

## Supplement folders

Each directory below has a descriptive name chosen for this repository, and its `README.md` is the working report behind the paper sections it supports. Because internal notes and logs often use the original research-track names (shown in brackets) and internal theorem labels (shown in quotation marks after the paper number), this list serves as a Rosetta Stone. See [`docs/PROCESS.md`](../docs/PROCESS.md) for background on the research rounds.

**Theory paper**

- [`sso-nexp-hardness/`](sso-nexp-hardness/) `[sso-hard]`: second proof of Thm 1.1 (§7.3, "Theorems 1–3"; historically the first); colour compression (Lemma 5.4); spine-restricted $\mathrm{Bin}'$ and UFA hardness (Thm 8.1).
- [`subcube-hit/`](subcube-hit/) `[sso-upper]`: Thm 4.4 ("Theorem N1"), Thm 3.1 ("Theorem C"), Thm 5.2 ("Theorem B"), the antipodal bit gadget (Lemma 4.2, "Lemma N.1"), Lemma 4.3 ("Lemma N.2") and its DFA-size measurements, and Lemmas 2.6 and 2.9.
- [`lean-headline/`](lean-headline/) `[lean-rest]`: the unified Lean theorem of Thm 7.1 (`Headline.MAIN`, in `work/`), its build script, mutation tests, and the `TRIVIAL_MAIN` counterexample.
- [`lean-subcube-chain/`](lean-subcube-chain/) `[lean-subcube]`: earlier Lean chain $\text{Tiling} \to \text{SUBCUBE-HIT} \to \text{SSO}$ (superseded by `lean-headline/`), plus the Lemma 4.3 cross-check.
- [`lean-binary-alphabet/`](lean-binary-alphabet/) `[lean-bin]`: original Lean development of $\mathrm{Bin}(G)$ (Thm 6.2, labelled `thm:B` in the earlier report), now integrated into `lean-headline/work/`.
- [`ufa-hardness-second-proof/`](ufa-hardness-second-proof/) `[ufa-indep]`: second proof of Thm 8.1, including Lemmas 8.3–8.4, Thm 8.5 (the Helly step), and computational checks of Thm 6.2.
- [`union-inapprox-base/`](union-inapprox-base/) `[approx]`: foundational lemmas and Hypothesis H for union inapproximability (initial exponent $1/2$); `earlier-notes/` holds the cited notes `[O2]`.
- [`union-inapprox/`](union-inapprox/) `[approx-deps]`: Lemma 9.1 and Thm 9.2 ("Theorem N"), establishing $2^{n^{1-\varepsilon}}$ inapproximability.
- [`exact-spec-gap-products/`](exact-spec-gap-products/) `[gap-closure]`: products and co-normal powers (Thm 9.4, "Theorem P"), Thm 9.5 ("Theorem G"), Appendix C items 1–2 ("Theorem A"), and Conj C.1 ("Conjecture M").
- [`exact-spec-gap-transfer/`](exact-spec-gap-transfer/) `[sso-gap]`: transferring gaps to SSO filters, the product calculus, and the floor identity used in Thm 5.2 and Appendix C item 3.
- [`exact-spec-cell-barrier/`](exact-spec-cell-barrier/) `[gap-lc]`: Appendix C item 3 (no multiplicative gap from cell-certified soundness) and item 5 (the family $Y_n$).
- [`exact-spec-wildcard-barrier/`](exact-spec-wildcard-barrier/) `[gap-lp]`: Appendix C item 4 (the cap on wildcard designs) and covering arrays.
- [`fixed-k/`](fixed-k/) `[param]`: Thm 10.1 ("Theorems A–D and T"): fixed $k$, ETH-tight exponents, and padding.
- [`bounded-nondeterminism/`](bounded-nondeterminism/) `[intermediate]`: Thm 10.2 ("Theorems 1, 3, 4"): the $n^{\Theta(g)}$ classification.
- [`literature-check/`](literature-check/) `[novelty2]`: literature and novelty audits behind §11 (related work), together with the search scripts.

**Robotics paper**

- [`wafr22-smo-literal/`](wafr22-smo-literal/) `[semantics]`: Thm 3.3, $\mathrm{fm}(\mathrm{df} \to \mathrm{smo})$ under the literal reading R2, and Lemma 3.2 ("Lemma S").
- [`wafr22-smo-relaxed/`](wafr22-smo-relaxed/) `[semR1]`: Thm 3.4, $\mathrm{fm}(\mathrm{df} \to \mathrm{smo})$ under the relaxed reading R1; Obs 3.5; and Prop 3.10 (the `sso` barrier).
- [`wafr22-sso-open-half/`](wafr22-sso-open-half/) `[sso-r1]`: Thm 3.7, Lemma 3.9, Thm 3.11 (probe collapse), Problem 3.12, and the refuted tracker route.
- [`beam-worlds/`](beam-worlds/) `[robot]`: the beam-world model (Lemma 4.1), universality (Thm 4.2), one undirected label (Prop 4.4), and the $k = 1$ classification (Thm 5.1).
- [`alias-free-worlds/`](alias-free-worlds/) `[rev-polyk]`: injective worlds — Lemma 5.3, Thm 5.5 (coNP verification), and Cors 5.6–5.8.
- [`permutation-and-reversible-worlds/`](permutation-and-reversible-worlds/) `[reversible]`: Thm 5.9 (coset automata), Cor 5.10, and Thm 5.11 (binary budgets on reversible worlds).
- [`corridors/`](corridors/) `[statecx]`: Thm 6.1, the $2^{n-1}$ corridor bound (`session1/` holds the first session's scripts).
- [`corridor-tightness-and-ring/`](corridor-tightness-and-ring/) `[conjC]`: Prop 6.2 (tightness of the corridor bound), Thm 6.3 (the $2^n - 1$ ring bound), and the C search programs.
- [`synthetic-floor-plans/`](synthetic-floor-plans/) `[robot-case]`: Thm 6.4 (corridors with offices) and the 761-plan synthetic study (`runs.tar.xz`).
- [`real-building-maps/`](real-building-maps/) `[robot-real]`: Lemma 7.2, Thms 7.3, 7.4, 7.6, and Cor 7.5 (`theorem_idbeams.md`), the §8 study on `ipa` and HouseExpo maps, certificates in `r3/`, figure CSVs, and the rewiring control.
- [`certified-solver/`](certified-solver/) `[algo]`: the exact solver `lazymin.py`, independent certificate checker `check_cert.py`, Lean certificate lemmas, and §8 benchmarks.

**Shared**

- [`lib/`](lib/): shared Python library (filters, exact minimizers, gadgets) and its unit tests.
- [`../lean/`](../lean/): the Lake project against which every Lean file is checked; `Pfdm/Filter.lean` formalizes the Zhang–Shell definitions.

## Labels of the earlier report (`pfdm.tex`)

Many working notes, scripts, and Lean comments refer to `pfdm.tex`, the project's earlier draft (see [`docs/PROCESS.md`](../docs/PROCESS.md)). That draft is not included because the theory paper supersedes it and incorporates every result needed here. The table below translates its legacy labels into the current theory paper.

> **Note:** In `pfdm.tex`, the label `thm:B` referred to the alphabet reduction (now **Thm 6.2**), *not* to the theory paper's Thm 5.2 (which later working notes call "Theorem B").

| `pfdm.tex` label or section | What it is | In `papers/theory.pdf` |
|---|---|---|
| `lem:normal`, `lem:det`, `lem:incomp`, `cor:clique`; Section 2 | normal form, determinisation, incompatibility, fooling sets | Lemma 2.2 |
| `thm:nexp`; Section 3 | membership in NTIME(2^O(n)) | Thm 2.3 |
| `prop:pspace-upper` | PSPACE upper bound for polynomially bounded k | Thm 2.4 |
| `thm:product` | product test | Thm 2.7 |
| `cor:sso`; Section 6.4 | SSO inputs: NP-complete for polynomial k, NP-hard at k = 4 | Cor 2.8 |
| `con:bin`, `rem:bin`; Section 5.1 | the alphabet reduction Bin(G) | Construction 6.1, §6 |
| `thm:B`, `cor:binary` | exact alphabet reduction, min ↦ (\|Y\|+1)·min + 1 | Thm 6.2 |
| `lem:bin-reach`, `lem:bin-upper`, `lem:bin-phases`, `lem:bin-extract` | the lemmas behind Bin | Lemmas 6.3, 6.4, 6.5, 6.6 |
| Section 4 (4.1–4.7), `thm:main` | the union-semantics reduction from Succinct 3-Colouring | Appendix B.2, Thms B.11–B.12 |
| `fact:py` | Succinct 3-Colouring is NEXP-complete | Fact B.2 |
| `lem:source` | the source NFA | Lemma B.4 |
| `con:F`; Section 4.3; rules (T1)–(T13) | the filter F(N, ℓ) | Construction B.5 |
| output table, rows S1–S7 | output table of F | Lemma B.7 |
| `lem:no` | soundness | Lemma B.10 |
| `thm:red` | exact identity: 3-colourable iff min(F) ≤ 5·2^ℓ + 1 | Thm B.11 |
| `thm:D`; Section 5.3 | (2, 2) is the least hard pair | Thm B.15 |
| Section 6.1, `thm:unary-alph`, Appendix A.4 | one-letter alphabet | Thm B.18 |
| `thm:union`, `con:FU`, Section 5.4, Appendix A.2 | unions of DFAs and other acyclic classes | Thm B.20, Construction B.21 |
| `thm:nexp-classes`; Section 6.3 | the NEXP side of restricted nondeterminism | Thm B.20 |
| `thm:np-classes` | the NP side | Thm B.25 |
| `thm:intermediate` (Theorems 6.6–6.8 with `thm:np-classes` and `thm:nexp-classes`, cited in some notes as "§6.6") | the polylogarithmic (intermediate) regime | refined by Thm 10.2 |
| `thm:approx`; Section 6.5, Appendix A.3 | inapproximability below 3/2 | Thm B.28 |
| `con:FP`, `lem:FP-table`, `thm:box` | box presentations F[P] | Construction B.29, Lemma B.30, Thm B.31 |
| `cor:sep` | separating DFAs, union variant | Cor B.34 |
| `prop:tiling`, `thm:A`; Section 5.2, Appendix A.1 | a five-colour tiling filter F¹ giving two observations and two colours under union semantics | not carried over; superseded by the chain of §§4–6 (Thm 1.1) |
| Section 8 | the Lean core | [`../lean/`](../lean/); Lean footnotes in §2 and Appendix B |
| Section 9 (`sec:open`), "open question *n*", `open1`–`open5` notes | the earlier open questions and the agents' notes on them | taken up in the theory paper: union freedom by Thm 1.1, approximation by §9, fixed thresholds by §10.1, the intermediate regime by §10.2; what remains open is in §12. Of the notes only `open2_approx.md` is kept, in [`union-inapprox-base/earlier-notes/`](union-inapprox-base/earlier-notes/) |
