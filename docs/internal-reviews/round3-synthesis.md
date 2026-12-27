# SYNTHESIS, round 3: senior referee report across rounds 1–3

Inputs read:
- `docs/internal-reviews/round2-synthesis.md` (rounds 1–2);
- the seven round-3 `README.md` files under `supplement/*`: gap-lp, gap-closure,
  gap-lc, sso-r1, rev-polyk, lean-rest and robot-real;
- the refuter break summaries for each track.

I edited nothing in the repository or in the track folders. All my re-runs are on copies or write their output to
`docs/internal-reviews/round3-synthesis-checks`. Python was run with `-B`.

Grading scale, harsh and unchanged from rounds 1–2:
- **Theory.** A means a main result a strong theory venue would take on its own. B means solid and publishable as
  part of a paper. C means routine or folklore.
- **Robotics.** Would the Shell/O'Kane/LaValle filter community use or cite it?
- **Confidence.** The probability that the statement is true *as now written*.

---

## 0. Spot checks re-run in this session

### Lean
Toolchain lean-4.38.0-rc2, repo Mathlib, `lake env lean` from `lean`. Logs:
`round3-synthesis-checks/lean_singles.log`, `round3-synthesis-checks/out_*.txt`, `round3-synthesis-checks/lr/build.log`.

| File | Result |
|---|---|
| **lean-rest, full clean rebuild** of all 23 modules + `Audit3` from fresh copies into an empty `out/` (`round3-synthesis-checks/lr/`) | **0 errors**, 4m34s. `Headline.MAIN`, `LEMMA_N2`, `MAIN'`, `sepX_finite`, `Pfdm.pfdm_iff_sep`, `EndToEnd.tiling_iff_pfdm{,2,_fin}` depend only on [propext, Classical.choice, Quot.sound]; `sep_disjoint` on [propext, Quot.sound]. Sweep: `checked 1399 theorem/def declarations … in 23 modules; non-standard axioms: []`. I grepped the construction files: `finalFilter`, `finalK` and `sepX` are defined by composition (`binFin ∘ F2 ∘ FX`, `sepOf FX`) and never mention `Tileable`. |
| gap-lp `Wildcard.lean`, `WeightClass.lean` | 0 errors; all listed theorems standard axioms (`half_cover_test`: [propext] only). |
| gap-closure `GapClosure.lean` | 0 errors; `additive_barrier(_small)`, `frac_clique_conormal`, `double_count` standard; `dist_states_differ` [propext]. |
| gap-lc `CellCover.lean` | 0 errors; `Sep.cellCover_of_separator` and `compatible_of_separates` use **no axioms**; `Index.lower`, `points_of_coloring` and the rest are standard. |
| rev-polyk `Pump.lean` | 0 errors, standard axioms. |
| robot-real `IdBeamsFull.lean` | 0 errors, standard axioms. I read `Est`, `Valid`, `V`, `Conn`: `exists_n_iff` genuinely says "connected, ≥ 3 rooms ⇒ (∃ valid n-state deterministic estimator ↔ triangle-free)". |
| sso-r1 `ProbeCollapse.lean`, `TrackerDeath.lean` | 0 errors, standard axioms. |

`grep` finds no `sorry`, `admit`, `native_decide` or `axiom` declaration in any of these sources.

### Computation
Fresh seeds where the script takes one. Log: `round3-synthesis-checks/chain.log`.

| Claim | Command (cwd = track code folder) | My output |
|---|---|---|
| gap-lp R2 / R.1 (bad address ⇒ μ>0; otherwise μ ≤ 1/2) | `weight_class.py 7 200 2` | 200 instances, 40 with a bad address, **0 violations**, max μ without a bad address = **0.5** |
| gap-lp W1 identity, all points | `wildcard_check.py 9 30 2 full` | `ok 30`, 15 with gap>0, 0 mismatches |
| gap-lp CAN(5,10) ≤ 70 | `verify_ca.py ../refute1/ca510_N70.txt 5` | 0 uncovered 5-sets |
| gap-lc Q′ (Y_n: κ=3, min_sep = n+1) | `compactfam.py 5` | n=2..5: κ=3, no n-state separator, explicit (n+1)-DFA separates |
| rev-polyk Theorem V checker | `certcheck.py 41 150 oneway` | 296 extracted certificates accepted, 0 completeness failures; 287 accepted random certificates, **0 soundness failures, 0 word failures** (279 words); max group order 362,880 = \|S₉\| |
| sso-r1 E refuted on par2 | `refute2/runE2.py par2 n rest`, `… full` | rest: 16 UNSAT, 17 SAT; full: 17 UNSAT, 18 SAT (both with refuter 2's symmetry breaking; the unhinted full-17 check was not re-run) |
| gap-closure P(b,c), non-circular | `graphs_nolo.py K2`, `C4` | sep(D₂)=4, P(b) and P(c) ok, search from lo=1 |
| robot-real lab_f id: U_det = 65 | `check_cert.py ../r3/lab_f/filter.json ../r3/lab_f/cert.json` | clique 63; checker's own CNF (13.07M clauses) UNSAT at 64, **DRAT VERIFIED**; 65-state witness OK; `CERTIFIED 65 <= min(F) <= 65 (OPTIMUM)` in 48 s |

I did not re-derive the long paper proofs line by line. Exceptions, checked by hand:
- gap-lp R2;
- gap-closure Theorem G's parameter chain (YES (n^ε+3)^k against NO n^{(1−ε)k}, N = O(k³n³));
- the Lean statements of `exists_n_iff` and `MAIN`.

All three are correct as stated.

---

## 1. Ranked list of all surviving results (rounds 1–3)

### Tier 1

**1. SSO PFDM-DEC and DISJOINT-SEP are NEXP-complete with binary k.** This holds for acyclic filters with 2
observations and 2 colours, and for minimal complete DFAs separating two disjoint finite NFA languages.

**Change in round 3 (lean-rest).** The whole chain Exp-Tiling → SUBCUBE-HIT → SSO (2 obs, 2 colours, acyclic) →
DISJOINT-SEP is now one Lean theorem, `Headline.MAIN`, with polynomial size bounds. The dependencies that round 2
listed as not in Lean are now closed as follows.
- **Lemma N.2** is discharged by an alternative verified branch NFA (≤ 2368·X⁵ states, `LEMMA_N2`). The paper's
  own DFA is still only computationally checked.
- **Theorem C(i)** is in Lean (`pfdm_iff_sep`, for all SSO filters).
- **Finiteness of L₁, L₀** is in Lean (`sepX_finite`).
- **The composition** Bin ∘ compress ∘ F_N is in Lean.

I reproduced the clean build.

What is still not machine-checked:
- **Reduction-hood.** Refuter 3's `TRIVIAL_MAIN` shows that MAIN's statement is also met by a trivial classical
  map. Uniformity is therefore only "by reading the definitions" (which I grepped), and running time is on paper.
  The one non-trivialisable formal content is LEMMA_N2 plus the general theorems (B, C(i), Bin, compress).
- **Fürer's tiling theorem.** A neighbouring Lean library (Senellart, DescriptiveComplexity) has
  `wideTiling_NEXPTIME_complete` for a slightly different tiling variant; the bridge is not built.
- **The fixed-alphabet DISJOINT-SEP.** In the Lean version the alphabet grows with the instance (≤ 90X² letters);
  the bit-letter version is on paper.

Assessment:
- **Confidence: 97%** (up from 95%).
- **Theory: B+/A−** (unchanged).
- **The MPR 2017 blocker is still open.** No round-3 track touched it, and it is still the only item that could
  lower this grade.
- **Robotics: B−.**

**2. UFA hardness** (rounds 1–2; unchanged). Minimal DFA separation of two disjoint acyclic unambiguous NFAs is
NEXP-hard with binary k, and NP-complete with a DFA on one side.
- **Confidence: 85%. Theory: B+. Robotics: C.**

**3. GapPFDM (general union specifications) with ratio 2^{n^{1−ε}} is NEXP-hard** (approx-deps; unchanged).
- **Confidence: 75%. Theory: B+. Robotics: C+.**

### Tier 2: solid, publishable components

**4. NEW: exponential-ratio NP-hardness for SSO/DISJOINT-SEP (gap-closure Theorem G).** For every δ < 1/3 it is
NP-hard to approximate the minimal complete DFA separating two disjoint acyclic NFAs (polynomial alphabet) within
2^{N^δ}. The same holds for 2-colour acyclic SSO filters, with some δ′ > 0, via Theorem C(ii).

How it works:
- Feige–Kilian/Zuckerman colouring gap, applied through the free disjunctive power D_k.
- D_k has polynomial size for NFA-presented samples, and its value is sandwiched between χ_f(Dist)^k and sep^k
  (Theorem P).

Framing corrections that all three refuters forced, and that I endorse:
- Polynomial-ratio NP-hardness was **already known** (Pitt–Warmuth 1993; CLN14 n^{1−ε}) via tries and C(ii).
- The method is Linial–Vazirani/Feige OR-power amplification.
- In OPT terms the gap is OPT^{Θ(1/ε)}.
- The only new point is that the ratio becomes exponential in the input size.

**This corrects round 2's item 14 ("no multiplicative SSO hardness was obtained").** Multiplicative hardness
exists. What is missing is a multiplicative **NEXP**-hard gap.

Assessment:
- **Confidence: 85%.** Theorem P is a paper proof with Lean cores. FK98+Zuckerman is cited via CLN14 Thm 3.3. The
  sandwich was re-checked non-circularly on 6 graphs.
- **Theory: C+/B−.** A short transplant, but it belongs in Paper I because it fixes the approximation landscape.
- **Robotics: C.**

**5. SUBCUBE-HIT NEXP-complete (N1)** (unchanged).
- Lemma N.2 is now also discharged in Lean via LEMMA_N2.
- **Confidence: 97%. Theory: B−** (OBDD-succinct).

**6. NEW: alias-free (injective) worlds, rev-polyk.**
- **Theorem V.** For unions of partial-injection filters, with dead ends allowed, "D is not a simulator" has
  polynomial certificates checkable with Schreier–Sims. So **verification is in coNP**.
- **Corollary Σ₂.** min ≤ k with k in unary is in **Σ₂P**, extending round-2 G1 from group worlds.
- **C1.** k = 1 is coNP-complete for injective unions. So round-1's PSPACE-hardness at k = 1 needs entry
  aliasing, not merely one-way motion.
- **C2.** For acyclic beam components, k = 1 is in P.

This is the first real progress on round-2 open problem O1. It does not settle it: the true class lies between
max(NP, coNP)-hard and Σ₂P.

Evidence:
- **Novelty.** Lemma 4 is classical Schützenberger-group machinery. What is new is the free maximal killing via
  pumped probes. The literature search was arXiv only.
- **Lean.** Generic pumping lemmas only.
- **Tests.** The literal checker was tested in both directions, and I re-ran it (0 soundness and 0 word failures,
  groups up to S₉). There are three independent refuter codes, and **no refuter found a break**.

Assessment:
- **Confidence: 85%** (Theorem V and Σ₂ membership); C2 90%.
- **Theory: B−. Robotics: B.** "Small estimators in alias-free worlds are a Σ₂P question; aliasing is what makes
  k = 1 PSPACE-hard" is a clean, citable message.

**7. ZS22b Thm 2, smo half, settled under both readings** (semR1 T1; unchanged).
- Round 3 (sso-r1) added **Theorem A**: smo under R1 stays PSPACE-complete on singleton-coloured inputs. This is
  incremental (C), and its "sso_L" corollary is vacuous (Lean-checked by refuter 3).
- **Theorem B**, probe collapse, is in Lean and generalises B2 (C+).
- **The strict sso half is still OPEN.** The v1 route, property E, is **refuted** on par2 (rest 17, full 18; I
  reproduced it with symmetry breaking).
- **Confidence: 85%** (T1). **Theory: B−. Robotics/community: B+.**

**8. Ring Thm R; n^{Θ(g)}; ETH-tight fixed k; reversible Thm B/G; corridor C/C\*** (all unchanged from round 2;
grades as there).

**9. NEW: identity-beam closed forms and real-map study (robot-real).**
- **Theorem 1.** In a connected building with n ≥ 3 rooms, unique doorway beams and an unknown start:
  - U_det ≥ n;
  - U_det = n iff the room graph is triangle-free;
  - with a triangle, n+1 ≤ U_det ≤ n+t+1.

  (1), (2) and the lower bound in (3) are **in Lean**, including the localisation lemma, and I compiled and read
  them. The n+t+1 upper bound is a paper proof plus `check_ub` on 20 maps.
- **Theorem 3 / Corollary 1** (any multigraph, partial instrumentation): U_det = max(1, Σ w(C)) when there is no
  zone triangle. This is a paper proof with large computational cross-checks.
- **Theorem 2:** L = N₃ + χ′_s(G₃) + 1. A paper proof.

Important correction:
- U_det is the **deterministic** minimum. Zhang–Shell allow nondeterministic output filters, whose minimum is
  ≤ n always, so the triangle effect is a determinism effect.
- The saving over the given n-vertex filter is **zero**.

Empirical part:
- **Data:** 20 annotated ipa buildings (8 laser scans) and 1,000 HouseExpo houses.
- **Certification:** certified optima, with lab_f = 65 re-verified by me.
- **Instance sizes:** median certified tracker 22 beliefs on ipa and 8 on HouseExpo.
- **Rewiring control:** a degree-preserving rewiring gives the same easiness, so it comes from the sensing models
  and sizes, not from real topology.
- **Robot runs:** none, and no sensor noise.

Assessment:
- **Confidence:** Theorem 1 (1)–(3a) 98%; (3b), Theorem 2 and Theorem 3 85%; data 90%.
- **Theory: C** (elementary).
- **Robotics: B−.** It is the first certified minima on public real building maps found, with closed forms that
  explain them. The practical message is mostly negative: about 1 bit of saving, and none against the input
  filter.

### Tier 3: barriers, structure and minor results

**10. The SSO multiplicative-NEXP barrier package** (round-2 sso-gap plus round 3: gap-lp, gap-closure, gap-lc).
Every route tried has a proof that it cannot deliver a constant-factor NEXP-hard SSO/SEP gap in its usual form.
- **gap-closure Theorem A.** Self-products of the known K vs K+1 gaps give only ratio 1+o(1). The Lean inequality
  is checked; the result is almost trivial.
- **Theorem X.** χ_f(Dist A) is PSPACE-approximable for every NFA-presented instance. So Dist-certified gaps are
  capped at O(n) unless NEXP = PSPACE. This is modulo Luby–Nisan, which is cited, not re-derived.
- **gap-lc Theorem K and Corollary B.**
  - Any soundness proof that uses only pairwise cell conflicts is capped by PSPACE-approximable quantities (B1/B2
    modulo Luby–Nisan; **B3 elementary**).
  - The CLN-type succinct colouring route falls under B3.
  - Pure LY hypercube set-cover families collapse (H1).
- **gap-lc Theorem Q′.** Closure beats every cell argument by a factor Ω(|V|) on an explicit family (κ = 3,
  min = n+1, |V| = 4n+3). This is linear, below the B1 threshold. **This is the only positive evidence** that a
  non-cell (closure) soundness argument has room.
- **gap-lp W1–W3, R2 and Prop R.**
  - On the wildcard image, h = (2+μ)A exactly and the LP is blind.
  - The conditional transfer works only for δ ≤ 1/2, because GapWILDCARD_δ is in P for δ > 1/2 (I re-checked the
    argument and the data).
  - So **this design caps at 5/4**.
  - A constant factor through it needs tests confined to subcubes of dimension < 2/δ.
- **Conjecture M** (free D_k exactly multiplicative). There are ≥ 60 non-forced k = 2 instances and no
  counterexample. k ≥ 3 is untested (out of memory). Under M, a (1+1/poly) NEXP-hard base gap in sep would
  self-improve to any constant; no reduction provides such a base gap.

Assessment:
- **Confidence: 85%** for the proved parts.
- **Theory: C+/B− as a package.** A barrier map, not a theorem anyone would cite alone.
- **Grades of withdrawn parts:** v1 Prop 4.1 (false), "3/2 always available", "closure is the only remaining
  route", "no amplification of K vs K+1" (strawman) and "first multiplicative inapproximability" were all
  correctly withdrawn.

**11. Integrality gaps (gap-lp G1/G2).** The shift family has gap Θ(log m) with a 4-state DFA. ω(log m) versus
O(log m) reduces to covering arrays. 49 ≤ CAN(5,10) ≤ 70 (I verified the array).
- **Theory: C.** No quantitative progress over round 2.

**12. Tooling and minor results**, unchanged:
- Bin in Lean;
- the certified solver;
- the corridor-with-offices Thm A;
- the robot-case synthetic study;
- the round-1 minor results.

### Withdrawn or corrected in round 3 (all correctly)
- **gap-lp:**
  - v1 Prop 4.1 is false (3-class and weight-act counterexamples);
  - "3/2 gap always available" and "integrality gap off the critical path" are withdrawn;
  - the design cap is corrected from 3/2 to 5/4.
- **gap-closure:**
  - "first multiplicative inapproximability" for G is withdrawn;
  - Theorem R's headline "false for every natural product" is withdrawn;
  - the "26/26" evidence for M (22 forced) is recounted;
  - the R3 threshold is corrected from 60 to 104.
- **gap-lc:**
  - "no amplification by value maps" is withdrawn (strawman);
  - "machine-checked" for K is lowered;
  - "closure is the only remaining place" is withdrawn;
  - H1 is narrowed to pure LY.
- **sso-r1:**
  - Theorem A's SSO significance is withdrawn (vacuous);
  - "reduces to E" and the "dichotomy" are withdrawn;
  - E is refuted;
  - the v1 intended simulator is invalid.
- **rev-polyk:** "O1 settled" and "separates Σ₂P from NEXP" are withdrawn.
- **lean-rest:**
  - "MAIN certifies the reduction" is lowered;
  - "no prior formalisation of a succinct NEXP reduction" is false (DescriptiveComplexity);
  - the "barrier" label is withdrawn.
- **robot-real:**
  - "U = ZS minimum" becomes U_det;
  - Theorem 1′ is replaced by Theorem 3;
  - the Corollary 1 wording was false;
  - "real buildings are easy / evidence against NEXP/PSPACE" is withdrawn.

---

## 2. What changed this round, in one paragraph

Round 3 attacked the two weaknesses of the round-2 headline: SSO gaps are only additive, and there is no real
robotics data.

**Gaps.** No multiplicative NEXP-hardness was obtained, and three independent tracks converged on why.
- Self-products cannot amplify exponentially small relative gaps.
- Every cell- or Dist-certified soundness argument is PSPACE-approximable.
- The SUBCUBE wildcard design caps at 5/4.

Two genuinely new facts came out of this:
- multiplicative hardness *does* exist at the NP level, up to 2^{N^δ} (Theorem G, modest);
- closure-based arguments provably see Ω(|V|) more than cell arguments (Q′).

**Robotics.** The first real-map data arrived, with Lean-checked closed forms. Their message is calibrating, not
triumphant. The most robotics-relevant theory progress came from rev-polyk: injective worlds are in Σ₂P, and
aliasing drives k = 1 hardness.

**Verification.** The NEXP headline's combinatorial chain is now a single Lean theorem, including Lemma N.2 and
DISJOINT-SEP. It is honestly graded as "correctness of an explicit construction, not reduction-hood".

**Net grade movement:**
- Paper I: unchanged (B+, borderline A−), with confidence up.
- Paper II: unchanged at B robotics; content stronger, and it now has real maps.
- No grade went up a letter.

---

## 3. Recommended papers

### Paper I (theory; STACS/MFCS/ICALP-B, or TCS/LMCS)

**Title:** *Exact specifications do not help: succinct Gold theorems for minimal separating DFAs and combinatorial
filters*

**Abstract.** Gold showed that finding a minimum DFA consistent with an explicit sample is NP-complete. We study
the succinct version, where the positive and negative samples, or the output specification of a combinatorial
filter, are given by nondeterministic automata, and the size bound k is given in binary.

We show that finding a minimum complete DFA separating two disjoint finite languages given by acyclic NFAs is
NEXP-complete. Equivalently, minimising a combinatorial filter with string-single-output specifications is
NEXP-complete, already for acyclic filters over two observations and two colours. Hardness persists when both
languages are given by unambiguous NFAs, while a DFA on either side brings the problem down to NP.

The proof passes through SUBCUBE-HIT, the minimum number of points hitting a DFA-presented family of subcubes. The
correctness and polynomial size of the entire explicit construction, tiling → SUBCUBE-HIT → filter → two
observations → separation, is a single Lean 4 theorem.

On approximation:
- For general (union) specifications the minimum is NEXP-hard to approximate within 2^{n^{1−ε}}.
- For exact specifications it is NP-hard to approximate within 2^{N^δ} (δ < 1/3).
- Every known NEXP-hard gap for exact specifications is additive. We prove that the natural routes to a
  multiplicative NEXP-hard gap fail: self-products, cell-certified soundness and subcube wildcard designs. We
  isolate what a successful reduction would need.

We complete the picture with an ETH-tight 2^{Θ(|Y|+|V|)} bound for fixed k, and the n^{Θ(g)} cost of g-bounded
nondeterminism.

**Theorems and verification status:**

| # | Theorem | Status |
|---|---|---|
| 1 | SUBCUBE-HIT (DFA/NFA-presented) NEXP-complete | Semantics and exact budget: **Lean**. Poly-size automaton: **Lean** (alternative branch NFA, LEMMA_N2); paper DFA: computation. Membership: paper. |
| 2 | Embedding Thm B, floor identity | **Lean** |
| 3 | SSO PFDM-DEC NEXP-complete, 2 obs, 2 colours, acyclic | Correctness and size of the explicit construction: **Lean** (`Headline.MAIN`). Reduction-hood (uniformity, poly time): paper/inspection. Fürer: cited. |
| 4 | DISJOINT-SEP NEXP-complete (finite languages) | C(i) and finiteness: **Lean** (growing alphabet). Fixed-alphabet bit-letter version: paper. |
| 5 | UFA hardness (2 proofs); DFA side in NP | Lean cores (U.0, Helly); rest paper + computation |
| 6 | GapPFDM 2^{n^{1−ε}} NEXP-hard | Paper; cited PCP (GOS24) and Holenstein; computation |
| 7 | **NEW** DISJOINT-SEP/SSO NP-hard within 2^{N^δ} (Thm G, via free disjunctive power, Thm P) | Paper; Lean cores of P; cited FK98+Zuckerman; SAT checks |
| 8 | **Barrier section:** additive barrier (A, Lean inequality); PSPACE ceilings (round-2 C3; Thm X; Thm K/B, B3 elementary); 5/4 design cap (R2) and span reduction (Prop R, Lean core); closure gap Q′ (Lean lower bound + code) | Paper + Lean cores; B1/B2/X modulo Luby–Nisan |
| 9 | Fixed-k ETH-tight; n^{Θ(g)} | Paper + computation |

**Grade if MPR does not pre-empt Theorem 3: theory B+, borderline A−** (unchanged). The barrier section and
Theorem 7 make the paper more complete and pre-empt the obvious referee question ("is it hard to approximate?").
They do not raise the letter.

**Hard blockers before submission:**
1. A human with library access must read Maletti–Pilz–Richter (SOFSEM 2015 / TCS 2017) and Shimakawa et al. 2015.
2. The DescriptiveComplexity library (Senellart) must be cited.
3. Remove every "machine-checked reduction" wording; say "machine-checked correctness of the explicit
   construction".

### Paper II (robotics; WAFR, IJRR-theory or T-RO)

**Title:** *What does a minimal estimator cost? Semantics, aliasing and certified minimisation of combinatorial
filters on real buildings*

**Abstract.** Zhang and Shell's union semantics for combinatorial filters admits minimal estimators far smaller
than the belief tracker, but the decision problems behind them are subtle.

We settle the smo half of their output-simulation problem: it is PSPACE-complete under both readings of the
definition. We explain why exact-budget reductions cannot settle the sso half.

We isolate the physical feature that drives hardness, which is **aliasing**, not irreversibility:
- In worlds whose motions are partial injections, dead ends allowed, checking a candidate estimator is in coNP via
  group-theoretic certificates, and deciding whether a polynomial-size estimator exists is in Σ₂P.
- With entry aliasing, even k = 1 is PSPACE-complete.
- In permutation worlds, optimal estimators are coset automata.
- With binary budgets, even reversible alias-free beam worlds are NEXP-complete.

For doorway-beam sensing we give closed forms: a deterministic plausible-room estimator needs exactly n states iff
the room graph has no triangle (machine-checked), and we give an exact formula for any partial instrumentation.

We certify minimal estimators on 20 annotated building maps (8 laser scans) and 1,000 HouseExpo floor plans. The
minima match the closed forms. Deterministic minimisation saves about one bit over the belief tracker and nothing
over the input filter. A random-rewiring control shows that the observed easiness comes from the sensing models,
not from building topology.

**Theorems and verification status:**

| # | Theorem | Status |
|---|---|---|
| 1 | fm(df→smo) PSPACE-complete under R1 and R2 (+ singleton-colour variant) | Lean cores; paper; 390 + 728 + 25 instances |
| 2 | sso barriers B1/B2, probe collapse | **Lean** cores |
| 3 | **NEW** Theorem V (coNP verification), Σ₂P membership, C1 (k=1 coNP-complete for injective), C2 (acyclic ⇒ P) | Paper; generic Lean lemmas; literal checker tested (thousands of pairs, 3 independent refuter codes, my re-run) |
| 4 | k=1 one-way PSPACE (needs aliasing); Thm G coset automata; reversible binary-k NEXP-complete | Paper + computation (Thm B constants corrected; not re-refereed) |
| 5 | **NEW** Identity-beam Theorem 1 (triangle-free iff n) | **Lean** for (1), (2), (3a); paper + check_ub for (3b) |
| 6 | **NEW** Theorem 3 / Corollary 1 (any multigraph, partial instrumentation); Theorem 2 (status reporter, χ′_s) | Paper + exhaustive n ≤ 6 + real-map and control cross-checks |
| 7 | Corridor C/C\*, ring R, corridor-with-offices A | As in round 2 |
| 8 | Certified real-map study + rewiring control + synthetic study | DRAT/check_cert certificates; open instances listed (office_e [39,65], NLB [57,71]) |

**Grade: robotics B (solid WAFR), theory B−.** It is still not an A, for these reasons:
- there are no robot runs and no sensor noise;
- the practical saving is about 1 bit;
- the closed-form theorems are elementary;
- the Σ₂P result leaves the exact class open.

It is now honest and data-backed. The "lacks real data" criticism is partly answered: real maps yes, real robots
no.

### No third paper
- The corridor/ring material stays in Paper II.
- The barrier material stays in Paper I.
- Conjecture M is not a paper.

---

## 4. Remaining gaps and honest odds

**Blocking (not research):**
- MPR and Shimakawa must be read by a human with library access. This could lower Paper I's headline.
- Cite DescriptiveComplexity.
- Paper prose for Lemma N.2 (the paper DFA, or switch the paper to the Lean branch NFA).
- Bin′ and the fixed-alphabet Theorem C, both short.

**Open mathematics, with my odds that one more round of the same kind succeeds:**

| Problem | Odds | Notes |
|---|---|---|
| Constant-factor (or 1+1/poly) **NEXP**-hard gap for SSO/SEP | **< 10%** | Three rounds and six tracks produced only barriers. Every surviving route needs either closure-based soundness exploiting more than Q′'s linear factor, or a subcube-confined PCP for NEXP (HL) with O(1)-dimensional tests. Both are research-programme scale. |
| Strict fm(df→sso) under R1 (NP vs PSPACE) | 15–20% | The tracker route is dead (E refuted). This needs budget slack or a membership idea. |
| Exact class of injective-world PFDM, fixed/poly k (Σ₂P-hardness or collapse) | 20% | Concrete and well posed after Theorem V; DP-hardness is the natural next step. |
| Conjecture M (proof, or a k=3 test) | 15% proof; a k=3 test is feasible with more memory | Even a proof gives nothing without a 1/poly base gap. |
| Exact U_det with triangles; office_e/NLB | 50% | Low value. |
| Real robot runs / sensor noise | Not achievable in this environment | The only route to a robotics A. |

**Verdict.** Rounds 2 and 3 have raised **confidence and honesty**, not grades. Each further round of this shape
has produced barriers and withdrawals at a steady rate, with no letter-grade change since round 1. I recommend
the following:
- **stop the research rounds**;
- **write Papers I and II now**, after the MPR check;
- treat the multiplicative-NEXP question and strict sso-R1 as open problems stated in the papers;
- if one more targeted effort is funded, the best value is the injective-world class question (rev-polyk O1′),
  which is concrete and robotics-relevant, not the SSO gap.
