# SYNTHESIS, round 2: senior referee report across rounds 1 and 2

Inputs I read: `docs/internal-reviews/round1-synthesis.md` (round 1), the ten round-2 `README.md` files under
`supplement/*` (round-2 tracks), and the refuter break summaries. I re-ran 9 Lean files and
11 computational checks myself. All logs are in `docs/internal-reviews/round2-synthesis-checks`, and I
edited nothing in the repository or in the track folders. The Lean builds were run on copies or by
`lake env lean`, and Python was run with `-B`.

Grading scale, the same as round 1 and deliberately harsh:
- **Theory.** A means a main result a strong theory venue would take on its own. B means solid and publishable
  as part of a paper. C means routine or folklore.
- **Robotics.** Would the Shell/O'Kane/LaValle filter community use or cite it?
- **Confidence.** The probability that the statement is true *as now written*.

---

## 0. Spot checks re-run in this session

**Lean.** Toolchain lean-4.38.0-rc2 with the repo Mathlib, `lake env lean FILE` from `lean`.

| File | Result |
|---|---|
| lean-bin `v2/Bin2.lean` | 0 errors. The sweep prints `checked 149 declarations in namespace Pfdm.Bin; non-standard axioms: []`, `opaque/unsafe/partial: []`. `minStates_binFin` states literally `minStates (binFin G γ0 γ1).toSpec = (card Y + 1) * minStates G.toSpec + 1`. `bin_acyclic` and `bin_isDeterministic` are present. |
| lean-bin `v2/Compose2.lean` | 0 errors. `bin_F2_iff` and `bin_F2_sso` depend on [propext, Classical.choice, Quot.sound]. |
| lean-subcube (copied to a scratch folder `synth2/ls/`, not kept; clean build of all 13 files; log `round2-synthesis-checks/ls.out`) | 0 errors, 1m12s. `EndToEnd.tiling_iff_pfdm`, `tiling_iff_pfdm2`, `tiling_iff_pfdm_fin`, `ThmB.thmB`, `ThmB.lower`, `TilingN1.N1_exact` and `SubcubeHit.exact_budget` depend only on the standard three axioms. I read `Tiling` and `Inst`: the Tiling predicate is the genuine 2^n×2^n domino problem with origin tile. |
| conjC `lean/RingBound.lean` | `ring_finite_7_20 does not depend on any axioms` (kernel `decide`). |
| robot-case `lean/PropA.lean` | 0 errors. `lb3` uses no axioms; `D3_valid` and `H_of_min` use the standard three. |
| semR1 `lean/R1Core.lean`, `lean/SSOBarrier.lean` | 0 errors, standard axioms. |
| ufa-indep `lean/UnambLemma.lean`, `lean/SubcubeHelly.lean` | 0 errors, standard axioms. |
| sso-gap `lean/Product.lean` | 0 errors. `floor_identity`, `ratio_bound`, `ratio_bound_bin`, `cover_product`, `heavy_point` and `hit_lower` use the standard three. |

`grep` finds no `sorry`, `admit`, `native_decide` or `axiom` declaration in any of these files.

**Computation.** Fresh seeds were used where the script takes one.

| Claim | Command (cwd = track folder) | My output |
|---|---|---|
| approx-deps Thm N, Lemmas 5.3–5.5 | `code/check_leanpow.py 77 25 noexact 4` | `ALL OK {'ok': 25}` |
| approx-deps parameter fix | `code/check_params.py` | `OK` |
| reversible Thm B, corrected constants | `r2/count_check.py 77 20 1 check` | `bad=0 worst P_und/P*=0.983`, exact simulator checks up to 83,278 pairs |
| robot-case Thm A | `r2/thmA_full.py 4 300` | `bad 0` over 1,398 worlds (exhaustive ≤4 segments plus 300 random) |
| robot-case one-way counterexample | `supplement/certified-solver/check_cert.py` on `refute2/cert_10_0_1True_{base,oneway}` | `CERTIFIED 2<=min<=2` and `CERTIFIED 7<=min<=7`, both OPTIMUM |
| semR1 T1 (padded) | `red_smo.py 91 12 pad 3` | 6 universal: min≤k True, min≤k−1 False. 6 non-universal: min≤k False. 0 disagreements. |
| semR1 T1′ (unpadded breaks) | `red_smo.py 92 8 nopad 3` | 3/3 NO instances wrongly have min≤k, as claimed |
| conjC Lemma Y withdrawn | `r2/lemYcx.py` | n=3, 4, 5 counterexamples valid, `good y exists: False` |
| conjC Thm R, n=4, 5 | `refute2/ringsat.py 4 14`, `4 15`, `5 30`, `5 31` | UNSAT at 2^n−2; 15 and 31 maximal chains at 2^n−1 |
| sso-gap T2 | `code/test_product.py 91 30` | 0 failures; C5×C5 h=8, τ*=6.25 |
| ufa-indep S.3′ (\|D\|<h, real UNSAT) | `sep_gap.py 3 1 3 991` | 3/3 `min_sep = h(T+1) = 12` |
| ufa-indep §U pipeline | `test_unamb.py 1 2 4 5 4242` | `summary {True: 5}` |
| lean-subcube Lemma N.2 cross-check | `n2check/lean_family_vs_nfa.py 77 6 1 4`; mutant `MUTANT=noP5` | `OK: 6 instances`; the mutant is caught (`76 vs 86` patterns) |

I did not re-derive by hand any of the new round-2 proofs beyond reading the statements and key steps. The
exception is the approx-deps parameter arithmetic in §5.6, which I re-checked: it is correct with D≥2.
Theorem R's combinatorial lemmas and reversible's Lemma B.3 I read only at the level of structure.

---

## 1. Ranked list of all surviving results (rounds 1+2)

### Tier 1

**1. SSO PFDM-DEC and DISJOINT-SEP are NEXP-complete with binary k.** This holds already for acyclic filters with
one initial vertex, 2 observations and 2 colours, and for minimal complete DFAs separating two disjoint finite NFA
languages.

There are three independent routes: sso-hard, sso-upper (N1 → Thm B → Thm C → Bin) and semantics Thm 1. Round 2
added:
- **Machine-checked correctness of the whole combinatorial chain** Exp-Tiling → SUBCUBE-HIT → SSO PFDM-DEC, at
  every size, with a finite input filter and an SSO, 2-colour output (lean-subcube).
- **Bin (`thm:B`) machine-checked**, including acyclicity and determinism preservation (lean-bin).
- An **independent adversarial re-derivation of sso-hard Thm 6.1** plus a fresh implementation (ufa-indep).

Not checked in Lean:
- the poly-size automaton of Lemma N.2. It has only computational evidence (144 instances) plus the Lean Gray
  facts;
- every running time;
- Fürer's tiling theorem;
- Theorem C (DISJOINT-SEP);
- the composition of `bin_sso` with F_N. This is trivial, but not literally stated as one Lean theorem.

Assessment:
- **Confidence: 95%** (up from 90%).
- **Theory: B+/A−** (unchanged). Novelty "not found" (novelty2 H1), but **MPR 2017 is unread and its two
  abstract listings conflict**. This is a hard blocker for submission, not a formality.
- **Robotics: B−.**

**2. UFA hardness: minimal DFA separation of two disjoint acyclic *unambiguous* NFAs is NEXP-hard (binary k), and
NP-complete when one side is a DFA (sso-hard Thm 4/5).** Round 2 made two changes.
- Thm 6.1 and Prop 3.1 were independently re-derived, and a *second proof* was found over polynomial alphabets
  via the sso-upper route: F_N is locally injective for layered DFAs (Lemma S.1), with the new bound
  h(T+1) ≤ min_sep (S.3′, Helly step in Lean, tight on all 119 computed families).
- **The slogan "ambiguity-free nondeterminism costs an exponential" is withdrawn.** It is a succinctness
  dichotomy: with unary k the problem is NP-complete for every NFA presentation.
- The NP side is prior work: Pfleeger via Neider, and KLS Thm 3 with the binary-k remark. The one-DFA/one-NFA
  case is a routine extension.

Over {a,b}, both proofs share Bin′, which is *not* in Lean. Its spec equality with Bin is proved on paper only.

Assessment:
- **Confidence: 85%** (up from 75%).
- **Theory: B+** (down from A− "if it survives"). It survived, but the honest framing is "a succinct-Gold theorem
  for UFA-presented samples", which is a clean corollary-level advance, not a standalone main theorem.
- **Robotics: C.**

**3. Inapproximability: for each fixed ε, GapPFDM with ratio 2^{n^{1−ε}} is NEXP-hard** (approx-deps Thm N).
- Hard instances: vertex-single-output filters, 3 observations (2 via Bin), and a huge constant number of
  colours.
- Ratio 2^n is trivial.
- Consequence: no poly-time 2^{n^{1−ε}}-approximation, unconditionally.

This supersedes round 1's B* (2^{n^{1/2−ε}}). The construction is supplement/union-inapprox-base's Lemma 5.1 automaton used directly
as the filter. The F[·] gadget, and with it the "√n barrier" (Prop P), is avoided.

Round 2 also closed SYNTHESIS risks (ii) and (iii):
- PCP: Gur–O'Connor–Spooner, arXiv:2411.07972, Thm 1 / 7.1(ii), text read; the classical scaled-up PCP is cited
  first.
- Parallel repetition: Holenstein, arXiv:cs/0607139, Thm 4, read and applicable.
- The O2 identity (D1) and power lemma (D2) were independently re-derived and re-implemented.

Remaining conditionality: supplement/union-inapprox-base Theorem A (the standard scaled PCP → LC → colouring route) and Lemma 4.1
(a tableau slot presentation, computational checks only). Both are routine, but neither is independently
re-derived. One real slip in the written parameter choice (D=1) was found and fixed.

Assessment:
- **Confidence: 75%.**
- **Theory: B+.** The method is folklore (novelty2 H4). New: the exponent, the automaton-presented setting, and
  the observation that exactness is what cost the square root.
- **Robotics: C+.**
- Open: 2^{εn}; two observations with two colours.

### Tier 2: solid, publishable components

**4. SUBCUBE-HIT is NEXP-complete for DFA-presented families (sso-upper N1).** It is now **machine-checked in
semantic form for all sizes**: genuine points, binary bit index, exact budget h ≥ K with equality iff tileable
(lean-subcube `TilingN1.N1_exact`). Lemma N.2, the poly-size DFA, has computational evidence only.

**Novelty is downgraded** (novelty2 H3, after a real refutation). A DFA over {0,1,*} for length-m words is a
natural-order OBDD of the characteristic vector, so this is an OBDD-succinct problem. NEXP membership is
subsumed, and hardness plausibly follows from a Veith-type upgrade lemma.
- **Confidence: 95%.**
- **Theory: B−** (down from B+/A−). Present it as the explicit, Lean-checked tool behind item 1, not as a new
  phenomenon.
- **Robotics: C.**

**5. ZS22b Theorem 2, smo half, is now settled under both readings of Def. 3.**
- R2 (literal): PSPACE-complete (semantics Thm P, round 1).
- R1 (relaxed, the reading under which ZS22b's own examples are correct): **PSPACE-complete (semR1 T1, new)**.
  Hardness holds even on instances where min ≥ k always.

Evidence for T1:
- 728 padded instances across four independent solvers, with 0 disagreements;
- the Lean core: wildcard lemma, rigid confinement;
- the necessity of the parity padding, shown by T1′ and reproduced by me.

The sso half, fm(df→sso) under R1, remains **open between NP and PSPACE**. B2 shows that exact-budget reductions
collapse to the deterministic case (Lean core).
- **Confidence: 85%** for T1. Two NO-direction steps are hand-checked, and the input uses multi-output vertices
  with a polynomial alphabet.
- **Theory: B−.**
- **Robotics/community: B+**, the most directly relevant repair of a published Shell-group claim. Phrase it as
  completing ZS22b's proof, not refuting it.

**6. Ring theorem (conjC Thm R): min(G_n) = 2^n − 1 for all n ≥ 4.** G_n is the 2-letter rotation+slide ring.
- The proof covers n ≥ 7, with the finite arithmetic for n = 7..20 kernel-checked by `decide`. n = 4..6 come
  from two agreeing SAT encodings; I reproduced 4 and 5.
- **R′:** the bound holds whenever words realise all orientation-preserving partial injections.
- New compared with statecx: every n ≥ 9, and a computer-free n = 7, 8.

Weak points: Lemma W step 3 is written informally, and the generation fact is brute-forced only to n ≤ 10.
- **Confidence: 85%.**
- **Theory: B−** (clean, elementary).
- **Robotics: B−.** An explicit transitive 2-letter world needs the full belief tracker.

**7. Restricted-nondeterminism classification n^{Θ(g)}** (intermediate, round 1).
- **Confidence: 85%.**
- **Theory: C+/B−** (down from B). novelty2 H5: the size bound is descriptional folklore. Present it as a natural
  interpolation.
- **Robotics: B−.**

**8. ETH-tight 2^{Θ(|Y|+|V|)} for fixed k** (param, round 1).
- **Confidence: 85%.** The FHV15 overlap is unverified, but FHV15 Lemma 15 is itself refuted by Lingg et al.
- **Theory: B−. Robotics: B.**

**9. Reversible worlds.**
- **(a) Theorem B (round 2):** with binary k, BEAM-PFDM is NEXP-complete on reversible, alias-free beam worlds
  (directional and undirected). This is conditional on N1, whose combinatorics are now in Lean; Lemma N.2 is
  computational. The constants were wrong in v1 and are now fixed: P* with 8n, plus the parity Lemma B.3 for the
  undirected model. The corrected proof has **not** been re-refereed; my rerun gives bad=0.
- **(b) Theorem G:** in permutation worlds, min equals the least index of a colour-coherent subgroup, so coset
  automata are optimal. It is coNP-hard for every fixed k, and 3,243 worlds were cross-checked.
- **(c) Round-1 k=1 classification (robot Thm R):** PSPACE for one-way motion, coNP for two-way.

Assessment:
- **Confidence:** B 70%; G 90%; k=1 85%.
- **Theory:** B− (B); C+/B− (G).
- **Robotics: B** for the package.
- B does **not** answer O1 proper (fixed or polynomial k). Its hard instances need optimal estimators
  exponentially larger than the world. The "dead ends separate NEXP from PH" slogan is withdrawn.

**10. Corridor estimator Thm C (2^{n−1}, explicit) + Thm C\* tightness for monotone corridors at every n ≤ 28 and
n = 30.**
- C\* is computer-assisted: an uncertified C branch-and-bound with the new hand-proved HB bound, cross-validated
  against Python and three refuter programs. The finite relaxation provably fails at n = 29 and 31.
- Sensing-only C′ is still open for n ≥ 6, and Lemma Y is withdrawn (false at n = 3, 4, 5; reproduced).
- **Confidence:** Thm C certain; C\* 85%.
- **Theory: C+. Robotics: B−.** robot-case shows the Thm C estimator is *not* practical on landmark corridors:
  0.8–1.8× the tracker, while the true min there is n.

### Tier 3: tooling, robotics material and minor results

**11. Bin (`thm:B`) machine-checked** (lean-bin): identity, vertex count, colours, SSO, acyclicity, determinism.
- **Confidence: 99%.**
- **Theory: C** (formalisation of a paper lemma).
- Value: it removes the top unverified dependency of round 1 for approx B\*₂, param Thm D and sso-upper N2. It
  does **not** cover Bin′ (sso-hard) or Bin_sep (intermediate). Bin_sep has 0/9000 spec mismatches as
  computational evidence.

**12. Corridor-with-offices classification (robot-case Thm A): min ∈ {1,2,3}, decided by adjacency of office
segments.** Parts 1–2 are in Lean. 36,866 worlds match exact SAT, and I re-ran 1,398 with 0 bad.
- **Confidence: 90%.**
- **Theory: C. Robotics: C+/B−** (narrow, but exact and size-independent).

**13. Certified union-minimisation case study (robot-case)** on 761 synthetic beam/doorway floor plans.
- Medians: savings of 2–5× in states but only about 1.3 bits.
- Feasibility frontier: around 50–100 beliefs for this solver.
- Calibrated against ZS22 Fig. 1.
- Corrected negative findings: one-way doors are **not** monotone (2 → 7 counterexample, certificate re-checked
  by me); a compass does not make every instance easy; the Thm C estimator is impractical.
- **Robotics: B−.** It is the first certified union-semantics benchmark found. Its limits: synthetic maps, global
  localisation only, a short budget. Saberifar–Mohades–Razzazi–O'Kane already compare naive and reduced filters
  on beam worlds.

**14. SSO approximation barrier (sso-gap).**
- T1 transfers gaps exactly (floor identity in Lean).
- T3/C3: τ* of a DFA-presented family is (1+ε)-approximable in PSPACE via Luby–Nisan. So the SUBCUBE route can
  give SSO ratio at most O(n) unless NEXP = PSPACE.
- Prop S: polynomial thresholds give Σ2^p.
- Prop W: no heavy colour class.
- T2: product calculus. This is classical: Scheinerman–Ullman, Geller–Stahl, Lovász.

**No multiplicative SSO hardness was obtained**, not even constant-factor.
- **Confidence: 85%.** Luby–Nisan's precision is not re-derived.
- **Theory: C+/B−.** It is a correct ceiling, explicitly not tight (window [1+2^{−Θ(m)}, O(m)]).

**15. Round-1 minor results, unchanged:**
- trace-semantics realizability EXPTIME-complete and intersection PSPACE-complete (novelty T1/T2; B−/C+);
- the certified exact solver (algo; theory C, practice B; no speedup over the eager baseline);
- planar beam-world universality (robot Thm 1; B− robotics);
- statecx Thm B\*, Props P and G; sso-upper Thm A (likely overlaps MPR's state bound and Jirásková–Pighizzini);
- param Thm 9 and Remark R; robot Prop U.

### Withdrawn or corrected in round 2 (all correctly)
- **novelty2:**
  - "SUBCUBE-HIT not covered by the OBDD meta-theorems" (false);
  - "MPR model coincides exactly" and the 60% estimate;
  - "FHV likely substantial overlap".
- **ufa-indep:** "min_sep = hT+1 on m=1" (a misreport; the truth is h(T+1)); the exponential-ambiguity slogan.
- **lean-bin:** "fully machine-checked in literal form" and "end to end" (Compose).
- **lean-subcube:** "removes an informal domination step"; Thm B(a) prose without "H nonempty" (the Lean was
  always right).
- **sso-gap:** "machine-checked" labels for T2/W; "sharp ceiling".
- **approx-deps:** the D=1 parameter slip; "answers open question 1 essentially completely"; "threshold
  2^{n^{1−o(1)}}"; the BV14 PCP attribution.
- **robot-case:**
  - "one-way doors shrink estimators";
  - "compass makes every instance easy";
  - "2–3 types hold all unsolved cases";
  - "first quantitative answer".
- **conjC:** Lemma Y; the "n=20: 5 failures" count (true count 10,020); the "machine-checked" status of C\*.
- **semR1:** "every rigid-counting reduction fails for sso" (B2 is now exact-budget only).
- **reversible:** the wrong P_max constants and missing undirected bound; "settles O1"; "dead ends separate NEXP
  from PH".

---

## 2. Novelty status of each headline after novelty2

All verdicts mean "not found under the access limits". Publishers, MPR's host, Dagstuhl and ECCC were blocked,
and Semantic Scholar was rate-limited but partially worked.

| Headline | Status | Must-cite / blocker |
|---|---|---|
| H1: SSO / DISJOINT-SEP NEXP-complete | **Not found; probably novel.** The hard instances are don't-care NFAs in MPR's sense under any reading. | **BLOCKER:** MPR SOFSEM 2015 / TCS 658 (2017) is unread, and its two listings conflict ("PSPACE-hard nondeterministic case" vs "nondeterministic and deterministic NP-complete"). The more natural reading is dcNFA minimisation, which would be no threat. Also unread: Shimakawa–Hagihara–Yonezaki RP 2015 (bounded LTL realizability NEXP-complete; a threat only if its hard instances are poly-size finite safety specs). Cite KLS, Neider, Pfleeger, Gold, KLVY, Raju–Ehlers–Topcu, Hofman–Martens, Place–Zeitoun. |
| H2: DFA/UFA dichotomy | The DFA side is **prior work** (Pfleeger/Neider, KLS Thm 3). The UFA side is **not found**. | Present it as "UFA side new, DFA side known plus a routine extension". |
| H3: SUBCUBE-HIT (DFA-presented) | **Weak novelty.** It is an OBDD-succinct problem, and a Veith/BLT upgrade plausibly gives it. | Cite Veith 1998, Balcázar–Lozano–Torán 1992, Papadimitriou–Yannakakis 1986. Veith's exact hypotheses are unverified. |
| H4: 2^{n^{1−ε}} inapproximability | The exponent and automaton setting are **not found**. Some 2^{n^c} gap is **folklore** (FGLSS + MIP=NEXP). | Cite CFLS 1995, the Marathe–Hunt–Stearns line, Gruber–Holzer (from memory), Pitt–Warmuth, Chalermsook et al. |
| H5: n^{Θ(g)} | Size bound **folklore-type**; completeness **not found**. | Goldstine–Kintala–Wotschke, Ravikumar–Ibarra (unread). |
| H6: ETH-tight fixed k | Deterministic-input overlap with FHV15 **possible, unverified**. The nondeterministic picture is **not found**. | FHV15 (table unread), Fernau–Krebs, Lingg et al. 2022. |
| semR1 T1 (ZS22b smo under R1) | **No prior proof.** The Semantic Scholar citation check is complete: 2 citers, both Zhang–Shell. | ZS22b Lemma 6, Lemma 9 (which proves only hardness of checking a candidate). |
| conjC Thm R | Not found (arXiv only; Semantic Scholar failed). | Fernandes 2000 (rank of POPI_n). |
| reversible Thm G | Not found; low confidence about priority. | Schreier–Sims; standard semigroup theory. |
| robot-case case study | **Not the first comparison:** Saberifar–Mohades–Razzazi–O'Kane 1703.00812 did naive-vs-reduced on beam worlds. "First union-semantics *certified* benchmark" survives. | Also the Sakcak–LaValle et al. line (not compared). |
| Bin and subcube formalisations | No prior mechanisation of combinatorial filters found. | Gäher–Kunze (mechanised Cook–Levin) for context. |

---

## 3. The best paper(s) that can now be written

My recommendation is **two papers**, plus an optional short note. The robotics material is now honest and
better-calibrated, but not strong enough to carry the complexity results, and vice versa.

### Paper I (theory; target ICALP-B/MFCS/STACS, or a journal such as TCS/LMCS)

**Title:** *Exact specifications do not help: succinct Gold theorems for minimal separating DFAs and combinatorial
filters*

**Abstract (draft).** Gold showed that finding a minimum DFA consistent with an explicit sample is NP-complete.
We study the succinct version, where the sample, or the output specification of a combinatorial filter, is
given by a nondeterministic automaton, and the target size k is given in binary.

We show that finding a minimum complete DFA separating two disjoint finite languages given by acyclic NFAs is
NEXP-complete. Equivalently, minimising a combinatorial filter with string-single-output (exact) specifications
is NEXP-complete, already over two observations and two colours. Hardness persists when both languages are given
by unambiguous NFAs, while a DFA on either side drops the problem to NP.

The proof goes through SUBCUBE-HIT, a covering problem for DFA-presented families of subcubes: the minimum number
of points hitting every subcube. The combinatorial core of the whole reduction chain, tiling → SUBCUBE-HIT →
filter minimisation → two observations, is machine-checked in Lean 4 for all sizes.

For general (union) specifications, the minimum is NEXP-hard to approximate within 2^{n^{1−ε}} for every ε>0,
whereas ratio 2^n is trivial. Through the SUBCUBE route the exact-specification case cannot exceed ratio O(n)
unless NEXP = PSPACE. We complete the picture with:
- an ETH-tight 2^{Θ(|Y|+|V|)} bound for fixed k;
- the n^{Θ(g)} cost of g-bounded nondeterminism.

**Theorems, with verification status:**

| # | Theorem | Status |
|---|---|---|
| 1 | SUBCUBE-HIT, DFA-presented, NEXP-complete (N1 + Lemma N.2) | Semantic reduction and exact budget **Lean** (lean-subcube). Lemma N.2 automaton: **paper + computation** (144 instances, mutants caught). Membership: paper (and subsumed by OBDD-succinct results). |
| 2 | Embedding Thm B: hT+3 ≤ min(F_N) ≤ hT+P_max+2, F_N SSO, finite | **Lean** (ThmB, ThmBFin). Floor identity h = ⌊min/T⌋ with n′ chosen: arithmetic **Lean** (sso-gap). |
| 3 | SSO PFDM-DEC NEXP-complete, 2 colours | Correctness of composition **Lean** (`tiling_iff_pfdm2`). Running time: paper. |
| 4 | Two observations (Bin) | Bin identity, acyclicity, determinism, SSO **Lean** (lean-bin). Composition with F_N: paper (one line). |
| 5 | DISJOINT-SEP NEXP-complete (Thm C) | **Paper only**, plus SAT evidence. Also a second route via sso-hard Thm 6.1: paper, independently re-derived, 298 instances. |
| 6 | UFA hardness (Thm 4), with two proofs | Lemma U.0 and the Helly step **Lean**. Lemma S.1, S.3′, U.1 and Bin′ spine: **paper**, plus 119 exact min_sep and 78 + 5 (mine) pipeline instances. |
| 7 | DFA side NP (Thm 5(a)) | Paper; credit Pfleeger/Neider/KLS. |
| 8 | GapPFDM 2^{n^{1−ε}} NEXP-hard | **Paper.** Conditional on scaled PCP (GOS24 / classical), Holenstein, supplement/union-inapprox-base Thm A, Lemma 4.1. The O2 identity and powers are re-derived. Finite lemmas of the round-1 approx are in Lean; Thm N's Lemmas 5.3–5.5 are paper + computation (180 own, 500+ referee instances). |
| 9 | SSO ceiling (C3, Prop S, W) | **Paper**; arithmetic and averaging in Lean. |
| 10 | Fixed-k ETH-tight; n^{Θ(g)} classification | **Paper**; computational checks from round 1. |

**Overall grade if MPR does not pre-empt H1: theory B+, borderline A−.** An honest referee would say the following.
- The techniques are standard succinct-NEXP, scaled PCP and folklore upgrade lemmas.
- The contribution is a clean, complete map of a natural problem that had a stated gap, with an unusual amount of
  mechanised verification.
- That is a good STACS/MFCS paper, and an ICALP paper only if the reviewers value the UFA statement.

If MPR turns out to have proved NEXP-hardness under reading (a), this drops to B: the UFA result and the
approximation exponent would remain.

### Paper II (robotics/WAFR, IJRR-theory or T-RO short)

**Title:** *What does a minimal estimator cost? Semantics, reversibility and certified minimisation for
combinatorial filters*

**Abstract (draft).** Zhang and Shell's union semantics for combinatorial filters admits minimal estimators far
smaller than the belief tracker. The decision problems behind them, however, are subtle.

We settle the complexity of the smo half of their output-simulation problem from deterministic inputs: it is
PSPACE-complete under both readings of the definition. The sso half lies between NP and PSPACE, and we show why
exact-budget reductions cannot settle it.

We isolate physical features:
- Irreversibility alone makes the k=1 problem PSPACE-complete, against coNP for reversible worlds.
- In permutation worlds, optimal estimators are exactly coset automata of a colour-coherent subgroup.
- With a binary budget, even reversible, alias-free beam worlds are NEXP-complete.

On the positive side:
- monotone corridors admit an explicit estimator with 2^{n−1} states, tight for every n ≤ 30 except 29;
- a 2-letter rotation-and-slide ring needs all 2^n−1 belief sets;
- corridor-with-offices worlds have minimal estimators of size 1, 2 or 3, decided by office adjacency.

A certified case study on 761 synthetic floor plans shows that minimal estimators typically save 2–5× in states
(about 1–2 bits). One-way doors can increase estimator size by 3.5×, and certification is feasible up to roughly
50–100 belief states.

**Theorems, with verification status:**

| # | Theorem | Status |
|---|---|---|
| 1 | Theorem P (R2) and T1 (R1): fm(df→smo) PSPACE-complete | Lean cores (pigeonhole, track, wildcard, rigid). Paper for the rest. 390 + 728 instances. |
| 2 | B1/B2 barrier for sso | B2 core **Lean**. |
| 3 | k=1 reversibility (PSPACE vs coNP), planar beam universality | **Paper** + computation (round 1). |
| 4 | Thm G (coset automata) + fixed-k coNP-hardness | **Paper** + 3,243 worlds. |
| 5 | Thm B reversible binary-k NEXP-complete | **Paper**; corrected constants not yet re-refereed. Depends on Paper I Thm 1. |
| 6 | Corridor Thm C (+ C\* for n ≤ 28, 30) | C: paper (5 lines). C\*: computer-assisted, uncertified C program. |
| 7 | Ring Thm R, R′ | Paper + kernel-checked arithmetic + SAT for n ≤ 6. |
| 8 | Corridor-with-offices Thm A | Parts 1–2 **Lean**; part 3 paper; 36k worlds. |
| 9 | Certified case study + solver | DRAT/checker certificates (algo); synthetic data. |

**Grade: robotics B (solid WAFR-level), theory B−.** It is still not an A for robotics, for three reasons:
- there are no real maps, sensors or robots;
- the practical message is mostly negative or modest ("1–2 bits");
- the headline hardness lives where optimal estimators are exponentially larger than the world.

### Optional note
*Order-preserving partial injections and chain covers.* It would contain Thm R, C\*, the HB bound and the C′
partial results. This fits a combinatorics venue (C+/B−) only if C′ is proved. Otherwise fold it into Paper II.

---

## 4. Remaining gaps, and whether another round would change grades

**Blocking for Paper I.**
1. **Read MPR 2017 (and the SOFSEM version)** and Shimakawa et al. 2015. Every route through this proxy is
   blocked, so it needs library access by a human. This is the only item that could *lower* the top grade.
2. Write Lemma N.2's automaton and state bound as a full paper proof. Formalising it in Lean would make the
   NEXP-hardness chain "machine-checked except for running times and Fürer". That would be a real selling point,
   but it would change confidence (95% → 98%), not the grade.
3. Theorem C (DISJOINT-SEP from SSO), Bin′ and Bin_sep are paper-only. They are short, and Lean for Bin′ is
   feasible by analogy with Bin2.

**Open mathematics that would move grades.**
- **Constant-factor (or any multiplicative) inapproximability for SSO.** The ceiling says it must come from the
  SUBCUBE LP integrality gap (only Θ(log m) exhibited) or from closure-based reductions. This is the one result
  that would push Paper I to a clear A−. Round 2 tried and produced only barriers. I estimate under 25% that
  another round succeeds.
- **fm(df→sso) under R1** (NP vs PSPACE). It would complete ZS22b Thm 2 and raise Paper II's political value.
  It needs budget slack or same-colour co-reached gadgets. Odds are moderate.
- **Reversible worlds at fixed or polynomial k** (O1 proper). This would be the robotics-relevant separation. No
  idea is on the table.
- **2^{εn} inapproximability, and 2 observations with 2 colours** for the exponential gap. These are incremental.
- **Conjecture C′** (sensing-only, n ≥ 6) and C\* for all n. Natural invariants are now refuted (Lemma Y, φ,
  hereditary). This needs a new idea, and its effect on the grade is small.

**Robotics.** The only route to a robotics A is a real case study: real floor plans or scans, real sensor
models, a minimal estimator that matters for a physical resource (memory, bandwidth, or an interpretable
controller), and a positive algorithmic result at realistic sizes. Another round of synthetic experiments will
not change the grade.

**Verdict.** Round 2 mainly raised **confidence**, not grades:
- Machine-checked: Bin, and the full combinatorial NEXP chain for SSO.
- Independently re-derived: the UFA result, with a second proof.
- Fixed: the approximation dependencies.
- Settled: ZS22b's smo half under R1.

Two grades went **down** after honest novelty and framing work: SUBCUBE-HIT (OBDD-succinct) and the UFA slogan
(succinctness, not ambiguity). One headline went **up** in strength: the exponent 1/2 → 1−ε.

Another round of the same kind is **unlikely to change any grade**. The grade-changing items are:
- reading MPR (could lower H1);
- an SSO multiplicative gap (would raise Paper I);
- real-robot data (would raise Paper II).

Of these, only the SSO gap is a research problem that a further round could address, and its odds are low. The
recommended next step is to **write Papers I and II now**, with MPR read first.
