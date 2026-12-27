# SYNTHESIS: senior referee report across all deepened tracks

Scope: I read the README.md files of all 10 tracks and the refuter summaries. I re-ran 12 commands myself (logs in
`docs/internal-reviews/round1-spot-checks`), and I hand-checked the core of two proofs (sso-upper N1
and approx B*'s exponent arithmetic) and the ZS22b definition used by `semantics`. Grades:

- Theory grade: A = a genuine advance a strong theory venue (ICALP/STACS/MFCS/CSL) would take as the main result.
  B = solid, correct, publishable as part of a paper. C = routine or folklore.
- Robotics grade: is it useful to the Shell/O'Kane/LaValle filter community?
- Confidence: how likely the statement is true as written.

## 0. Spot checks I re-ran (all from scratch in this session)

| Claim | Command (cwd = track folder) | My output |
|---|---|---|
| sso-hard Thm 1, unassisted SAT | `v2/test_apta.py 1 2 8 9001` (new seeds) | `counts {(True,True):6,(False,True):2}`, 0 FAIL: UNSAT at k-1 on all 8; SAT at k exactly on the YES instances |
| sso-hard Thm 4 (UFA) | `v2/test_unamb.py 1 2 6 9001` | all 6 OK (SSO, spine, unambiguity, spec equalities, sanity ambiguity) |
| sso-hard Lean | `lake env lean ../supplement/sso-nexp-hardness/lean/SSO.lean` | the 5 theorems depend only on propext / Classical.choice / Quot.sound |
| sso-upper N1 | `nexp/subcube_nexp.py 77 20 1 3 full` | 4 instances finished before the process was OOM-killed (my bad choice of parameters). All 4 consistent: h>=K, h=K iff tiling, full 2^14 check agrees |
| robot Thm R2/R3 | `v2/rev_k1.py 77 100 dir` | 0 mismatches / 100 (45 with min>1, groups up to 120) |
| statecx Thm C | `v3/checkC.py 6`; `v3/simC.py 7 300` | OK for n=2..6; 0 violations / 2787 product states |
| semantics Thm P | `v2/r2red.py 77 30` | 30/30 agree (22 universal) |
| novelty T1 (side track, not included in this repository) | `novelty/deep2/atm_trace.py 77 30 1 3` | agree 30/30 (8 accepting) |
| approx Lemma 2.2 | `v3/check_cv_patch.py 7 100` | ALL OK |
| intermediate Thm 3 (Bin preserves params) | `bincheck.py 7 20` | all agree (12 SAT-checked) |
| param Thm A | `supplement/fixed-k/deep2/test_enum.py 7 60` | bad 0 |

Hand checks:
- **sso-upper N1** (sec. 4.3): I re-derived the antipodal gadget (Lemma N.1). I also re-derived both directions of
  the exact-budget argument: |H_a| = 2 forces the non-active blocks to be 111 via the two disjoint P1 patterns;
  T_l fixes only 1s, so other addresses never interfere. I found no gap. It is the cleanest proof in the whole
  corpus.
- **approx B***: the exponent arithmetic is right. With n <= C p^{2D+5} and k = p^D, log(ratio) >= k >= n^{1/2-eps}
  once eps(2D+5) >= 7/2. The result inherits everything from the repository's unrefereed O2 identity
  m(F[P]) = alpha + tau·beta and its power lemma.
- **semantics**: ZS22b Def. 3 literally reads "(2) C(F',s) ⊆ C(F,s)" with no quantifier on s
  (`wafr22-smo-literal/lit/zs22b.txt` line 145) (a local text copy of arXiv:2204.00184, not committed). "For all s in Y*" (R2) is one defensible reading. The other (R1, s in
  L(F)) is the one pfdm.tex uses. So Theorem P settles ZS22b's claim **for one reading only**.

I did not re-derive sso-hard Thm 6.1, which has the heavy gadgets. I rely on four readers plus 158 + 425 + 102
computational instances.

## 1. Ranked surviving results

### Tier 1: the results that change the picture

**1. SSO PFDM-DEC with binary k is NEXP-complete.** Hardness holds already for acyclic SSO filters with 1 initial
vertex, 2 observations and 2 colours. The same goes for minimal complete DFA separation of disjoint finite NFA
languages. Sources:
- sso-hard Thm 1 / Cor 2-3;
- sso-upper N2, an independent route via SUBCUBE-HIT;
- semantics Thm 1, a third route: unions of N+1 DFAs with exact min = k.

This settles open question 3 of pfdm.tex. **Three structurally different reductions** by independent tracks, plus
refuters, plus unassisted-SAT checks.
- Confidence: high (about 90%). The three routes would have to fail independently, and none of them has been
  machine-checked end to end.
- Theory grade: **A-/B+**. It is the natural "succinct Gold theorem" and fills a stated gap. The technique is
  standard succinct-NEXP, but making it work *without* don't-care freedom is the actual content, and it needed new
  gadgets in each route.
- Robotics grade: B-. Exact (output-unambiguous) specifications do not make minimal estimator design easier.

**2. UFA dichotomy for separating DFAs (sso-hard Thm 4/5).** With DFA-presented samples the problem is
NP-complete. It is NEXP-complete when both samples are acyclic *unambiguous* NFAs, even one UFA with two final
sets. The NP side is trivial: a DFA side gives a separator of its own size, so k is effectively polynomial. The
content is the UFA hardness.
- Confidence: medium-high (about 75%). It is new this round, only one adversarial reader has checked it, and it is
  backed by 102 + 6 (mine) instance checks of unambiguity and spec equality. Equality of the minima for these
  instances rests on proof, not on SAT.
- Theory grade: **A-** if it survives an independent referee. "Ambiguity-free nondeterminism already costs an
  exponential" is a crisp, quotable automata-theory statement, and I know of nothing like it. Robotics: C+.

**3. SUBCUBE-HIT is NEXP-complete even for DFA-presented families (sso-upper N1).** Equivalently, the chromatic
number of a DFA-presented pattern-inconsistency graph is NEXP-hard. It is an exact reduction, h >= K always and
h = K iff a tiling exists, via the antipodal two-point bit gadget.
- Confidence: high (about 90%). I re-checked it by hand, the gadget core is in Lean, and there are 411 + 4
  instances.
- Theory grade: **B+/A-**. It is a new natural NEXP-complete covering problem (succinct covering arrays / succinct
  colouring with a DFA presentation). It is closure-free, so it isolates the source of hardness and is reusable.
  Robotics: C.

**4. Inapproximability within 2^{n^{1/2-eps}}, unconditionally (approx B*), with a matching method barrier
(Prop. P).** Two observations: 2^{n^{1/3-eps}}.
- Confidence: medium (about 65%). The exponent arithmetic and the finite combinatorics are fine (Lean-checked).
  The risk lies in:
  (i) the repository's own O2 identity and power lemma, re-read but not re-derived;
  (ii) the cited NEXP-PCP with perfect completeness and O(1) queries, whose exact theorem has not been pinned
  down;
  (iii) parallel repetition on succinct games.
- Theory grade: **B+**. It answers open question 1 far beyond 3/2. The technique (succinct PCP, parallel
  repetition, LC to colouring) is folklore, and the stated limit of 1/2 is a property of one construction.
- Robotics: C+. It is a worst-case value-estimation statement on artificial instances.

### Tier 2: solid, publishable components

**5. Exact classification of restricted nondeterminism (intermediate Thm 1-3).** For width, ambiguity, initial
vertices or number of DFAs bounded by g, the problem is complete for ∪_t NTIME(n^{t·g(n^t)}). It is in NP iff g is
bounded, unconditionally, and this already holds over {a,b}. Lemma 5 shows D is the tableau area.
- Confidence: high for the statement (85%). The hierarchy half needs a reduction degree independent of the source
  language, which is argued.
- Theory: B. Clean and complete, but standard scaled tiling.
- Robotics: B-. "Bounded number of localisation hypotheses g costs exactly n^{Theta(g)}" is the most quotable
  sentence for roboticists in the corpus.

**6. ETH-tight two-parameter complexity for fixed k (param Thm T, A, D).** The cost is 2^{Theta(|Y|)+Theta(|V|)}.
The old "doubly exponential" bounds are an alphabet artefact. Deterministic input is FPT in (k, |Y|), and both
parameters are necessary.
- Confidence: high (85%). The k=1 binary lower bound is mostly Fernau-Krebs.
- Theory: B-. Mostly brute force plus a transfer. Its corrective value is real.
- Robotics: B. It tells practitioners that few observation symbols plus a small target estimator gives singly
  exponential complexity, linear in D.

**7. Theorem P (semantics): fm(df→smo) is PSPACE-complete under the literal reading R2 of ZS22b Def. 3.**
- Confidence: high for the theorem as stated (85%). The Lean pigeonhole and track lemmas compile, 390/390
  instances pass, and the R1 contrast data are honest.
- Theory: B-. Robotics/community: **B+ in political value**. It repairs a published claim in Shell's own WAFR
  paper, but only for one of two readings. The relaxed reading that pfdm.tex uses stays open, and the authors may
  say R1 is what they meant.

**8. Corridor theorem (statecx Thm C) with tightness data (C') and the ring contrast (R).** Monotone partial
dynamics on a line give min <= 2^{n-1} with an explicit, implementable estimator: track the belief with its
minimum replaced by cell 0, and output the colour of the maximum. This is tight for n <= 6. Rings with
rotation + slide give 2^n-1 for n <= 8.
- Confidence: Thm C is certain; its proof is 5 lines and I re-checked the invariant. Tightness and the ring
  results are computational only.
- Theory: B- (Theorem B* with its non-pairwise counting is the deeper statecx piece, B).
- Robotics: **B**. This is the most directly robot-usable artefact: a concrete estimator for a natural motion
  model. But a factor-2 saving is modest, and "topology decides" rests on n <= 8 data, not a proof.

**9. k=1 reversibility classification (robot Thm R).** Without aliasing, an unknown start and one-way motion give
PSPACE-complete; two-way motion gives coNP-complete (Schreier-Sims certificates). Thm 1 (planar beam worlds with
5 undirected / 4 directional labels, exact min-preservation) transfers every lower bound to planar robot worlds.
- Confidence: high (85%).
- Theory: B-. Robotics: **B**. It is the first theorem that pins hardness on a *physical* feature
  (irreversibility). Weakness: k=1 only, disconnected buildings, the number of labels grows with the formula.

**10. Trace semantics EXPTIME-complete realizability (novelty T1); intersection-realizability PSPACE-complete
(T2).**
- Confidence: high.
- Theory: B-/C+. Standard APSPACE and Kozen techniques.
- Robotics: B-. They quantify Zhang-Shell's §3.5 design choice: requiring causal consistency makes even existence
  EXPTIME-complete. T2 shows that the "SSO and intersection" grouping in pfdm.tex's open question 3 hides a real
  difference.

### Tier 3: tooling and minor

**11. Certified exact solver (algo Thm C, certificates on 218/218 solved optima, DRAT, Lean lemmas).**
- Confidence: high.
- Theory: C. Robotics/practice: **B**. It is the only piece that a robotics group could *use* tomorrow:
  third-party-checkable optimality of a minimal filter.
- Honest weakness: the speedup over a strong eager baseline is nil (median ratio 1.00). It helps only on large
  determinisations, by 4-25x on 12 instances.

**12. Minor or corrective results.**
- statecx Prop P (belief-quotient bound), Prop G (grid separation).
- sso-upper Thm A (Paull-Unger + Moon-Moser re-attributed), Prop F.
- param Thm 9 (Zuckerman re-expressed), Remark R (needs Fortnow-Santhanam, cited from memory).
- robot Prop U (min <= 2 for one undirected label).
- novelty R1, B1-B3.

All are C, correct and useful as remarks.

**Withdrawn or refuted, and correctly so:**
- sso-hard Remark 9 (Σ2P collapse);
- sso-upper old Thm D/E as headlines;
- robot "one label coNP-complete";
- novelty "first untimed NEXP bounded synthesis" and the A3 state bound;
- algo round-1 speed claims;
- semantics "compatible iff union consistent".

## 2. What the stronger paper is

One coherent paper can be assembled, with a headline that is genuinely stronger than the reviewed version:

> **"Exactness does not help, approximation does not help, and the hardness lives in the alphabet and in
> irreversibility: the complexity of minimal deterministic estimators."**

Core (theory, about 25 pages + appendix):
1. **SSO / exact-specification minimisation is NEXP-complete** (2 obs, 2 colours, acyclic). Present the
   sso-upper route as the main proof: SUBCUBE-HIT, then Theorem B, then Theorem C, then Bin. It is the most
   modular and the most checkable, and its core is in Lean. Mention the sso-hard direct reduction as an
   independent second proof.
2. **The UFA dichotomy** for separating DFAs. This is the automata-theory hook and the most surprising statement:
   DFA samples are NP-complete, unambiguous-NFA samples NEXP-complete.
3. **SUBCUBE-HIT NEXP-complete** as a standalone succinct covering problem: the hard core with no closure.
4. **Inapproximability 2^{n^{1/2-eps}}** plus the barrier proposition. This raises the paper's "< 3/2" to an
   exponential ratio.
5. **Fine-grained map**:
   - ETH-tight 2^{Theta(|Y|+|V|)} for fixed k;
   - the restricted-nondeterminism classification n^{Theta(g)} over {a,b};
   - D is the tableau area.

Robotics section (what makes it relevant to Shell's community, about 8 pages):
6. Planar beam-world universality: all lower bounds hold in planar worlds with 4-5 beam labels (robot Thm 1).
7. Reversibility at k=1: PSPACE for one-way motion vs coNP for two-way motion, without aliasing.
8. Corridor estimator 2^{n-1} (explicit), vs ring 2^n-1 (data): the positive, implementable side.
9. Certified exact minimiser with checkable certificates. Report honestly that the speedup is nil.
10. Semantics: R1 vs R2 changes the complexity. This includes Thm P (literal ZS22b reading PSPACE-complete) and
    trace-realizability being EXPTIME-complete. Phrase it diplomatically as clarifying ZS22b, not as refuting
    it.

Honest overall grade of that combined paper, if items 1-4 survive a real referee:
- **theory A-** (a strong ICALP/MFCS-track paper, or a journal paper in TCS/JCSS/LMCS);
- **robotics B** (a WAFR/IJRR-theory-style paper).

It is not "A in all categories". The robotics side still has no real robot, no real sensor data and no case study
where the minimal estimator matters physically. The only positive algorithmic results are a factor-2 corridor
estimator and a certificate checker. Splitting is probably better:
- (a) an automata/complexity paper: items 1-5;
- (b) a WAFR-style robotics paper: items 6-10, citing (a).

## 3. What is still missing (completeness critic)

**Unverified or weakly verified load-bearing claims.**
1. sso-hard Thm 6.1 (the gadget-heavy core) and the Gray-code DFA step are hand-checked only, with computation at
   l, T <= 3. Since sso-upper's route is independent, the headline survives a failure here. Thm 4 (UFA) has
   *only* the sso-hard route, so Thm 6.1 is load-bearing for the UFA result.
2. Bin (pfdm.tex thm:B, min(Bin G) = (|Y|+1)min(G)+1) is used by sso-upper N2, sso-hard, approx B*₂,
   intermediate Thm 3 and param Thm D, and it is checked only on tiny instances (one exact lower-bound SAT in
   param). **It should be the first Lean target.** It is a single, generic, combinatorial lemma on which five
   results depend.
3. approx relies on the repository's O2 Thm 3.3, Lemma 3.6 and Lemma 7.4, which are not independently
   re-derived. The NEXP PCP (perfect completeness, O(1) queries, poly-time verifier) needs an exact citation:
   BGHSV 2005 / Ben-Sasson-Viola 2014, theorem numbers not checked. Parallel repetition for succinct games is
   applied to the explicit exponential game, which is fine, but it should be stated.
4. sso-upper Theorem B (the embedding into SSO filters) is checked only at m <= 2 in the large-T regime.
5. Lemma R3 / Schreier-Sims (robot) and statecx Steps 0-5 of Thm B* exist only on paper.
6. intermediate "not in NP for all unbounded g": the hierarchy argument for very slowly growing g (needs
   time-constructibility of n^{g(n)} from 1^n in poly time) deserves a careful written lemma.

**Unread sources that could kill novelty.**
- **Moreira-Pighizzini-Reis, TCS 658 (2017)** on don't-care automata minimisation. This directly threatens the
  priority of the disjoint-NFA separation corollary, and possibly the UFA result. It must be read before any
  submission.
- Fernau-Heggernes-Villanger JCSS 2015 (param Thm A/D, fixed-k cases).
- Pfleeger 1973.
- Shimakawa-Hagihara-Yonezaki RP 2015 (trace / bounded synthesis).
- Jiráskova-Pighizzini 2011 (sso-upper Thm A).
- Literature on "learning DFAs from compressed or automaton-presented samples" and "succinct sample
  identification". Searches were keyword-only, Semantic Scholar was always rate-limited (429), and dblp was
  walled. One systematic search through a working bibliographic API is required.

**Directions not tried, or open.**
- Approximation for SSO, and ratio >= 3/2 for SSO. Every gap in the SSO results is additive (K vs K+1). An SSO
  version of the approx machinery would merge Tier-1 items 1 and 4, which is the most valuable single extension.
- Relaxed reading R1 of fm(df→smo) and fm(df→sso), with nondeterministic minimisers: open between NP and PSPACE.
- Reversible worlds at fixed k >= 2 and binary k. The data shows that the known reduction's gap *inverts*, so a
  new idea is needed.
- An all-n proof of the 2^{n-1} lower bound for unions of DFAs / corridors (Conjecture C'), and of the ring
  2^n-1 conjecture (Conjecture R, already reduced to one forced-family statement).
- Approximation exponent between 1/2 and 1. This needs a cheaper rigidity gadget (the Theta(l^2) memory).
- No natural robot benchmark. There is no case study (a real map, a real sensor model) where the minimal filter is
  computed, certified and interpreted. This is the single biggest gap for the robotics grade.

**Most promising next round (in priority order).**
1. **Read MPR 2017** (and do one serious bibliographic sweep) before anything else. That is cheap and decisive for
   novelty.
2. **Lean-formalise Bin (thm:B) and the SUBCUBE-HIT geometry / Theorem B.** Together with the existing Gadget,
   SSO and compress_iff files, this would give a near end-to-end machine-checked NEXP-hardness of SSO
   minimisation. That is rare and a strong selling point.
3. **An independent adversarial re-derivation of sso-hard §U (UFA)** by a fresh reader, plus an attempt to obtain
   the UFA result via the sso-upper route. Is the Theorem B embedding unambiguous? If yes, the UFA result gets a
   second independent proof.
4. **SSO gap amplification**: try to compose the approx power construction with the SUBCUBE-HIT family, which
   has a natural product structure (h of product families). Even a constant-factor SSO gap would be new.
5. **A robotics case study**: a corridor/warehouse world with crash moves and region sensors, the Theorem C
   estimator versus the certified minimum, plus a planar beam world from robot Thm 1. Run on realistic sizes with
   the algo certificate pipeline. This is the only route to a robotics A.
6. Conjecture C' at all n. The structural data (the sum over chains of min(|K|,2) >= 2^n-2) suggests a
   weight/LYM-type proof; it is worth one focused track.

Bottom line, without inflation: the corpus now contains one result at A-/B+ level that is robustly established
(SSO/disjoint-separation NEXP-completeness, triple-proved). It also contains two potentially A- results that each
need one more independent check (the UFA dichotomy; 2^{sqrt n} inapproximability), plus a clean new
NEXP-complete problem (SUBCUBE-HIT). Around these sit a set of solid B fine-grained and robotics-flavoured
theorems. Combined, they make a strong theory paper. They do not yet make a strong robotics paper.
