# Exact specifications: wildcard designs are capped

> **Supports:** theory paper Appendix C item 4.
>
> **Read the paper first;** this is the working report behind it, written during the research rounds
> (see [`docs/PROCESS.md`](../../docs/PROCESS.md)). The `refute*/` subfolders hold the checking agents' reports.
>
> **Internal labels used below:** Theorems W1–W2 = Appendix C item 4; G1/G2 = the integrality gaps discussed there.
>
> **Quick check** (from the repository root): `(cd supplement/exact-spec-wildcard-barrier/code && python3 -B weight_class.py 7 50 2)`

*Original title of the working report:* Track gap-lp (round 3, revised after refutation): multiplicative hardness for SSO via SUBCUBE-HIT

All files are under `supplement/exact-spec-wildcard-barrier`:
* Lean in `lean/`;
* code and logs in `code/`;
* literature notes in `lit/`;
* the three refuters' independent checks in `refute1/`, `refute2/` and `refute3/`.

The pre-refutation version, `FINAL_v1_prerefute.md`, is not kept in this folder; superseded, see docs/PROCESS.md.

## 0. Verdict first

**I did not prove multiplicative NEXP-hardness for SSO PFDM, DISJOINT-SEP or SUBCUBE-HIT, neither constant nor
$1+1/\mathrm{poly}$.** I also settled neither integrality-gap alternative named in the task:
* I have no DFA-presented family with integrality gap $\omega(\log m)$.
* I have no $O(\log m)$ bound for all DFA-presented families.

What survives review is a sharpening of round 2's picture, not a relocation of the problem.

1. **The wildcard identity (W1/W2).** This is a robust form of round 2's N1 encoding. It adds a "false" letter
   $\bot=111$ and lets addresses share blocks. On its image,
   $$h=(2+\mu)A\ \text{exactly},\qquad \tau^*=2A\ \text{exactly when every clause has}\ge2\text{ literal entries}.$$
   Here $\mu$ is the *wildcard density*: the least fraction of addresses whose deletion makes the CSP
   satisfiable. Approximating $h$ on this image is therefore exactly gap-approximating $\mu$, and the LP is blind
   to it.
   * This is the exact, $\sigma$-dependent refinement of round 2's P4 ($K\le\tau^*\le h\le3K/2$) and P5
     ($\max(h(P),\tau_A)\le h\le h(P)+\tau_A$).
   * It sharpens round 2's C3 remark ("a gap must keep $\tau^*$ essentially equal on YES and NO instances").
   * It does **not** show that the integrality-gap size was "never the obstacle". That claim in v1 was a
     tautology and is withdrawn.
2. **Gap transfer with exact constants (W3).** $h\ge2A+v/D$, where $v$ is the number of failed tests and $D$ the
   maximum test degree. If GapWILDCARD$_\delta$ is NEXP-hard, then SSO PFDM-DEC and DISJOINT-SEP are NEXP-hard
   within $(2+\delta)A/(2A+1)\to1+\delta/2$.
   * This formalises, with exact constants, the requirement round 2 already stated in sso-gap §6.
   * **New in this revision (from refuter 2, proved here): the transfer is useful only for $\delta\le1/2$.**
     GapWILDCARD$_\delta$ is in P for every $\delta>1/2$, so by the time-hierarchy theorem it is unconditionally
     not NEXP-hard.
   * **This design can therefore never give more than ratio $5/4$, not the $3/2$ claimed in v1.**
3. **Weight-class lemma and span reduction (Prop. R, Cor. R.1; geometric core machine-checked, new Lean file).**
   * The Hamming-weight classes mod $d+1$ each meet every subcube of dimension $\ge d$.
   * Hence $\mu(\Phi)\le\mu(\Phi_{<d})+1/(d+1)$, where $\Phi_{<d}$ keeps only the clauses whose span has dimension
     $<d$.
   * Consequently GapWILDCARD$_\delta$ reduces in polynomial time to GapWILDCARD$_{\delta/2}$ restricted to spans
     of dimension $<2/\delta$.
   * So "a constant factor needs tests whose spans contain $O(1)$ addresses" is now a theorem about the problem.
     In v1 it was a heuristic about label sizes.
4. **Withdrawn.** v1's Prop. 4.1, "Hamming locality is forced by the block count / presentability", is false as
   stated. Refuters 1 and 2 give counterexamples: a 3-class `act` and the weight `act` both single out antipodal
   corners of the whole cube. Locality *is* forced, but by Prop. R (counting), not by the encoding.
5. **Integrality gaps (G1/G2), unchanged in substance.**
   * The shift family has gap $\ge\log_2m/4$ with a 4-state DFA. This is an alternative, smaller-automaton witness
     of round 2's $\Theta(\log m)$ gap ($\mathcal F_2$), not new quantitative progress.
   * The question in both directions reduces to binary covering arrays / universal sets.
   * The data point is corrected: $49\le\mathrm{CAN}(5,10)\le70$, using refuter 1's array, which I re-verified.

| # | Statement | Status |
|---|---|---|
| **W1** | $h(\mathcal F(\Phi))=2A+\min_\sigma\tau_A(\mathrm{Viol}_\Phi(\sigma))=(2+\mu)A$; $2A\le h\le3A$ | **proved.** Abstract combinatorial core machine-checked (`robust_lower`, `robust_upper`). Domination, the instance-to-model correspondence and Lemma P are on paper. Checked against independent all-points solvers by me and by the three refuters (over 640 instances in total, 0 mismatches) |
| **W2** | $\ge2$ literal entries per clause $\Rightarrow\tau^*=2A$, so $h/\tau^*=1+\mu/2\in[1,5/4]$, and $5/4$ is attained | **proved.** The finite LP facts are in Lean (`half_cover_*`); the $5/4$ bound is via Prop. R |
| **W3** | $D\cdot2A+v\le D\cdot h$; YES $\Rightarrow h=2A$; $h\le3A$. Conditional transfer to SSO and DISJOINT-SEP for $\delta\le1/2$ | **proved.** The inequality is machine-checked; the transfer uses paper Theorems B/C and round-2 T1 |
| **R2** (design cap) | GapWILDCARD$_\delta\in$ P for $\delta>1/2$. Hence this design transfers at most ratio $5/4$ (SUBCUBE), and at most $\to5/4$ (SSO) | **proved** (paper; numerical checks) |
| **R / R.1** | Weight classes meet all spans of dimension $\ge d$; $\mu(\Phi)\le\mu(\Phi_{<d})+1/(d+1)$; GapWILDCARD$_\delta\le_p$ GapWILDCARD$_{\delta/2}$ with spans of dimension $<2/\delta$ | **proved.** The geometric lemma and the averaging step are machine-checked (`lean/WeightClass.lean`); the CSP step is on paper; exhaustive and random checks |
| P4.1 (v1) | "Locality forced by `act`/block count, span dimension $O(\log m)$" | **withdrawn (false)**; replaced by R/R.1 |
| P4.2 | Full-label tests $\Rightarrow\mu\le1/b$ | proved; a special case of R in spirit; typo fixed |
| P4.3 | Some coordinate cut is crossed by $\le d/N$ of the tests | proved (a double count) |
| HL | NEXP-hardness of GapWILDCARD$_\delta$ for a constant $\delta\in(0,1/2]$, i.e. a PCP for NEXP with $O(1)$-dimensional subcube-confined tests | **open.** Formulation credited to round 2 (sso-gap §6). The §4.4 roadmap to $1/\mathrm{poly}$ is a sketch only |
| **G1** | Shift family: $h=\lceil\log_2m\rceil$, $\tau^*\le4$, 4-state DFA | proved (an alternative witness of round 2's $\Theta(\log m)$ gap) |
| **G2** | A universal $O(\tau^*\log m)$ bound would imply $\mathrm{CAN}(t,m)\le C2^t\log m$; $\omega(\log m)$ via $\mathcal F_t$ needs CA lower bounds beyond Roux | proved (reduction); the literature status of the CA question is recalled, **not verified** |

---

## 1. Setting

Notation follows round 2 (`supplement/exact-spec-gap-transfer/README.md`):
* $h(\mathcal F)$ is the least hitting set by points of $\{0,1\}^m$;
* $\tau^*$ is its LP relaxation;
* T1 is the exact transfer $h=\lfloor\min(F_N)/T\rfloor$ through sso-upper Theorem B;
* C3 is the PSPACE ceiling.

**Block-clause instances.** An instance $\Phi=(N,B,\mathrm{act},M_C)$ consists of:
* *addresses* $a\in\{0,1\}^N$, with $A=2^N$;
* $B$ data blocks of 3 bits each;
* $\mathrm{act}:\{0,1\}^N\to[B]$, computed by a DFA $M_{act}$ (its state at the end of the address). The map need
  not be injective;
* a *clause language* $L_C\subseteq\{0,1,*\}^N\Lambda^B$ over $\Lambda=\{T_0,T_1,\bot,\circledast\}$, given by an NFA
  (or DFA) $M_C$.

The SUBCUBE family is $\mathcal F(\Phi)=P1\cup\iota(L_C)$.
* $\iota$ substitutes letterwise: $T_0\mapsto11{*}$, $T_1\mapsto1{*}1$, $\bot\mapsto111$, $\circledast\mapsto{*}{*}{*}$.
* $P1$: for every address $a$ and every $\gamma\in\Gamma=\{0{*}{*},1{*}{*},{*}0{*},{*}1{*},{*}{*}0,{*}{*}1,{*}01\}$, the pattern
  with address $a$, block $\mathrm{act}(a)=\gamma$, and $111$ on every other block. This is N1's gadget,
  Lemma N.1.

*CSP semantics.* Read a clause pattern $(\alpha,\lambda_1..\lambda_B)$ as follows.
* Each $c\in\alpha$ receives $\lambda_{\mathrm{act}(c)}$: a literal $(c,\ell)$ for $T_\ell$, "false" for $\bot$, "true"
  for $\circledast$.
* The clause is the disjunction of these entries.
* Clauses with a "true" entry are trivially satisfied (and trivially hit); they are dropped. After dropping them,
  every address of the span $\alpha$ carries a literal or $\bot$. So "the addresses the clause mentions" and "its
  span" coincide. This matches the Lean model, which uses `addr c`.
* $\mathrm{Viol}_\Phi(\sigma)$ is the set of clauses violated by $\sigma:\{0,1\}^N\to\{0,1\}$.
* $\tau_A(\mathcal S)$ is the least number of addresses meeting every span in $\mathcal S$.

The **wildcard density** is $\mu(\Phi)=\min_\sigma\tau_A(\mathrm{Viol}_\Phi(\sigma))/A$.

N1 (sso-upper §4.2) is the special case with `act` injective on spans, no $\bot$, and a literal at every address
of the span. Facts used: $111\notin\mathrm{pair}(0)\cup\mathrm{pair}(1)$ (Lean `pair_misses_bot`), and $111$ lies in
every letter (`one_hits_T`, `one_hits_bot`).

**Lemma P (presentation; on paper).** $\mathcal F(\Phi)$ is accepted by a layered NFA with
$O(|M_C|)+O(N|M_{act}|+B^2)$ states. If $M_C$ is a DFA, there is a DFA of size polynomial in
$|M_C|\cdot(N|M_{act}|+B^2)$.

*Proof.*
* $\iota$ is a fixed-length code, so substituting it preserves determinism.
* $P1$ is accepted by $M_{act}$ followed by a block counter that checks block $\beta=\mathrm{act}(a)\in\Gamma$ and
  $111$ elsewhere.
* Take the union, or the product for DFAs. All words have length $N+3B$. $\square$

---

## 2. W1/W2: the wildcard identity and the LP value

**Theorem W1.** $h(\mathcal F(\Phi))=2A+\min_\sigma\tau_A(\mathrm{Viol}_\Phi(\sigma))=(2+\mu)A$, and
$2A\le h\le3A$.

*Proof.*

*Step 1 (domination; paper).* Let $\mathrm{clean}(x)$ replace every non-active block of $x$ by $111$. Every
pattern containing $x$ also contains $\mathrm{clean}(x)$:
* $P1$ patterns fix the non-active blocks to $111$;
* every clause letter ($11{*},1{*}1,111,{*}{*}{*}$) contains $111$.

So some optimal hitting set is clean. Clean points $(a,w)$ give exactly the Lean model: $(a,w)$ hits a clause iff
* $(a,\ell)$ is one of its literals and $w\in T_\ell$, or
* $a$ is one of its $\bot$-addresses and $w=111$.

*Step 2 (lower bound; Lean `robust_lower`).*
* $|H_a|\ge2$, by the disjoint gadget patterns $0{*}{*},1{*}{*}$.
* If $|H_a|=2$, then $H_a=\mathrm{pair}(\ell_a)$, by Lemma N.1(b) (`classify_fiber`).
* Let $W$ be the set of addresses with $|H_a|\ge3$. Set $\sigma=\ell$ off $W$.
* Every violated clause is hit at some $(a,w)$. A definite $a$ cannot do this: for a literal entry, N.1(c) forces
  the entry to agree with $\sigma$; for a $\bot$ entry, $111\notin\mathrm{pair}$. So $a\in W$.
* Hence $|H|\ge2A+|W|$.

*Step 3 (upper bound; Lean `robust_upper`).* Take $\mathrm{pair}(\sigma(a))$ at every address, plus $(a,111)$ for
$a$ in a transversal $W$ of the violated spans. The size is $2A+|W|$.

*Cap (`cap`).* Take $W$ to be all addresses. $\square$

**Theorem W2.** If every nontrivial clause has at least two literal entries, then $\tau^*(\mathcal F(\Phi))=2A$.

*Proof.*
* *Upper bound.* By domination, fractional covers may be taken clean. Put weight $1/2$ on
  $(a,110),(a,001),(a,101),(a,010)$ at every address.
  * Every gadget pattern contains exactly 2 of the four points (`half_cover_gadget`).
  * Each $T_\ell$ contains exactly one (`half_cover_test`).
  * A clause has $\ge2$ literal entries, at distinct addresses, so it gets weight $\ge1$.
* *Lower bound.* The $2A$ patterns $(a,0{*}{*}),(a,1{*}{*})$ form a disjoint packing. $\square$

**Corollary W2.1 (corrected).** Under W2's hypothesis, $h/\tau^*=1+\mu/2$. Moreover:
* every span has dimension $\ge1$, so $\mu\le1/2$ by Prop. R ($d=1$, the even-weight class);
* hence $h/\tau^*\in[1,5/4]$;
* $5/4$ is attained: refute3/`r3_max_w2.py` ($N=1$, all four 2-clauses on the edge: $h=5$, $\tau^*=4$) and
  refute2/`targeted.py` (b) ($A=4$: $h=10$, $\tau^*=8$).

On this image $\tau^*$ is the same number $2A$ on YES and NO instances, so no LP/PSPACE argument (round-2 C3) can
separate them. Approximating $h$ here is exactly gap-approximating $\mu$.

*Withdrawn from v1:* "a gap of $3/2$ is always available" and "the integrality-gap size is not on the critical
path". Any factor-$c$ gap reduction whose YES instances have $h=\tau^*$ needs an integrality gap of exactly $c$ on
its NO instances; that is a tautology. Round 2 had already exhibited $\Theta(\log m)$ gaps (sso-gap §7) and had
already said that $\tau^*$ must stay essentially constant across the promise. Moreover, where the LP is blind
(W2's hypothesis), the gap is at most $5/4$, not $3/2$.

**Evidence.**
* *Mine:* `code/wildcard_check.py` gives 312 instances.
  * 42 of them are over all $2^m$ points, with no domination assumed: `run_full_N2.txt` and
    `run_full_N3_hash.txt`.
  * 270 are over clean points: `run_cand_*.txt`.
  * $h$ is computed by SAT and compared with $2A+\tau_{\min}$ by brute force. All agree.
* *Refuter 1:* refute1/`w1_check.py` gives 200 instances, all pattern points, MaxSAT, $N\le3$, $B\in\{1..4\}$
  (maximal block sharing included). 0 failures.
* *Refuter 2:* refute2/`indep_check.py` gives 132 instances over all $2^m$ points, MILP plus LP, with adversarial
  `act` maps: weight mod $B$, random, constant. 0 mismatches.
* *Refuter 3:* refute3/`r3_check.py` gives 31 instances. 0 mismatches.
* *LP side:* `code/lp_check.py` gives $\tau^*=2A$ on all 64 instances meeting W2's hypothesis. **Caveat:** these
  64 were all satisfiable ($\mu=0$). The NO side of W2 ($\mu=1/2$, ratio $5/4$) is witnessed by the refuters'
  targeted instances listed above.

---

## 3. W3: the gap transfer, and the $5/4$ cap of the design

Group the clauses into *tests* $g$. Define:
* $v=\min_\sigma\#\{\text{failed tests}\}$;
* $D=\max_a\#\{g: a\text{ lies in a span of }g\}$.

**Theorem W3 (Lean `gap_tests`, `gap`, `yes_side`, `cap`).** $D\cdot2A+v\le D\cdot h$. If $\Phi$ is satisfiable,
$h=2A$. Always $h\le3A$.

*Proof.* Take $W$ from step 2. Each failed test has a violated clause whose span meets $W$, so $v\le D|W|$.
$\square$

**Corollary W3.1 (conditional; valid range corrected to $\delta\le1/2$).** Let GapWILDCARD$_\delta$ be the promise
problem with YES: $\mu=0$, and NO: $\mu\ge\delta$, for NFA-presented instances. Suppose it is NEXP-hard for some
$\delta\in(0,1/2]$. Then the following hold.
* By Lemma P and W1, GapSUBCUBE with thresholds $2A$ versus $(2+\delta)A$ is NEXP-hard. That is ratio
  $1+\delta/2\le5/4$.
* By round-2 T1 ($A_{T1}=2A$, $B=\lceil(2+\delta)A\rceil$, needs $\delta A>1$), SSO PFDM-DEC (acyclic, 2 colours;
  2 observations via Bin) and DISJOINT-SEP are NEXP-hard within $(2+\delta)A/(2A+1)\to1+\delta/2\le5/4$.

Only the inequality is machine-checked. The steps to SSO and DISJOINT-SEP use the paper Theorems B/C and T1 from
earlier rounds, which were not re-verified here.

**Proposition R2 (the design is capped at $5/4$; proof completed from refuter 2's sketch).** For every
$\delta>1/2$, GapWILDCARD$_\delta\in$ P. Hence, by the time-hierarchy theorem (P $\ne$ NEXP), it is
unconditionally not NEXP-hard under polynomial-time reductions.

*Proof.* Call an address $a$ *bad* if either:
* some clause has span $\{a\}$ and the entry $\bot$ (a "$\bot$-unit"), or
* there are unit clauses $T_0$ and $T_1$ at $a$.

*(i) Bad addresses are detectable in polynomial time.*
* A $\bot$-unit exists iff the product NFA has nonempty language. The product runs $M_C$ on a word whose address
  part lies in $\{0,1\}^N$ (no ${*}$), runs $M_{act}$ in parallel to obtain $\beta=\mathrm{act}(a)$, and uses a
  block counter to require that block $\beta$ spells $\iota(\bot)=111$. Its size is
  $O(|M_C|\cdot|M_{act}|\cdot B)$.
* For contradictory units, run two copies of $M_C$ in lockstep on a common address and on separate block
  strings. Equivalently, run over the alphabet of letter pairs; both have length $3B$. Require $T_0$ at block
  $\beta$ in copy 1 and $T_1$ in copy 2. The size is $O(|M_C|^2|M_{act}|B)$.
* NFA emptiness is in P.

*(ii) A bad address forces $\mu>0$.* A $\bot$-unit, or one of two contradictory units, is violated by every
$\sigma$. So $\mu\ge1/A>0$ and the instance is not YES.

*(iii) With no bad address, $\mu\le1/2$.*
* Every clause with span dimension $\ge1$ is met by the even-weight class $R_0$ (Prop. R, $d=1$; $|R_0|=A/2$).
* The remaining clauses are units. They are consistent, so let $\sigma$ satisfy them.
* Then $\mathrm{Viol}(\sigma)$ has only spans of dimension $\ge1$, and $R_0$ is a transversal. So $\mu\le1/2$.

*Algorithm.* If a bad address exists, answer NO: the instance is not YES. Otherwise answer YES: $\mu\le1/2<\delta$,
so the instance is not NO. $\square$

More generally, if every span has dimension $\ge d_{\min}$, then $\mu\le1/(d_{\min}+1)$, and the SUBCUBE ratio is at
most $1+1/(2(d_{\min}+1))$.

*Evidence.* `code/weight_class.py` part (b):
* 400 random $N=2$ instances (96 with a bad address) and 120 random $N=3$ instances (15 with a bad address);
* bad $\Rightarrow\mu>0$ always; no bad address $\Rightarrow\mu\le1/2$ always, with maximum exactly $1/2$ at $N=2$;
* logs `run_weight_b_N2.txt` and `run_weight_b_N3.txt`.

Refuter 2's refute2/`targeted.py` (c) checks 3000 random $N=3$ instances against $\mu\le1/(d_{\min}+1)$, with no
violation.

*Consequences.*
* The value $3/2$ from $h\le3A$ is reached only on instances that are decidable in P. **The best ratio this design
  can transfer is $5/4$** on SUBCUBE, and $\to5/4$ on SSO.
* The previous "$3/2$ cap, consistent with round-2 P4" is superseded.
* N1's exact-tiling gap ($K$ versus $K+1$, $\delta=1/A$) is the extreme low end.

---

## 4. What a constant factor requires

By W3.1 and R2, constant-factor NEXP-hardness through this design is equivalent to:

> **(HL)** GapWILDCARD$_\delta$ is NEXP-hard for some constant $\delta\in(0,1/2]$.

That is a PCP for NEXP:
* the proof is $\sigma:\{0,1\}^N\to\{0,1\}$;
* the tests are subcube-confined (the span is a subcube; entries are literals or $\bot$);
* the tests are recognisable by a polynomial-size NFA;
* soundness holds in the deletion sense.

**Credit.** This formulation is round 2's (supplement/exact-spec-gap-transfer §6): "a NEXP-hard gap CSP whose constraints live on small
Hamming subcubes of the address space and are recognisable by a polynomial-size automaton". What is new here is
the following:
* the exact constants (W1, W3);
* the equivalence with $\mu$;
* the cap $\delta\le1/2$ (R2);
* the rigorous reduction to constant-dimensional spans (R.1 below).

**Proposition R (weight-class lemma; Lean `WeightClass.meets_class`, `WeightClass.small_class`).** For $d\ge0$ and
$r<d+1$, let $R_r=\{a\in\{0,1\}^N:\ |a|\equiv r\pmod{d+1}\}$.
* (a) Every subcube of dimension $\ge d$ meets every $R_r$.
* (b) Some $r$ has $|R_r|\le2^N/(d+1)$.

*Proof.*
* (a) A subcube with base weight $w_0$ (its fixed ones) and $k\ge d$ free coordinates contains points of every
  weight $w_0,\dots,w_0+k$ (Lean `interval`). These include $d+1$ consecutive integers.
* (b) The classes partition $\{0,1\}^N$; average over them. $\square$

**Corollary R.1 (span reduction).** Let $\Phi_{<d}$ be the instance keeping only the clauses whose span has
dimension $<d$. Then
$$\mu(\Phi_{<d})\le\mu(\Phi)\le\mu(\Phi_{<d})+\min_r|R_r|/A\le\mu(\Phi_{<d})+\frac1{d+1}.$$

*Proof.*
* *Left inequality:* $\mathrm{Viol}_{\Phi_{<d}}(\sigma)\subseteq\mathrm{Viol}_\Phi(\sigma)$.
* *Right inequality:* take $\sigma$ and $W'$ optimal for $\Phi_{<d}$. Then $W'\cup R_r$ is a transversal of
  $\mathrm{Viol}_\Phi(\sigma)$, because the clauses of span dimension $\ge d$ are met by $R_r$ (Prop. R). $\square$

$\Phi\mapsto\Phi_{<d}$ is computable in polynomial time for $d\le N$. Intersect $M_C$ with a DFA that counts the
${*}$'s in the address part, up to $d$; this multiplies the size by $d+1$.

Hence, with $d=\lceil2/\delta\rceil-1$:
* YES instances map to YES instances;
* $\mu\ge\delta$ maps to $\mu\ge\delta-1/(d+1)\ge\delta/2$.

> **GapWILDCARD$_\delta\le_p$ GapWILDCARD$_{\delta/2}$ restricted to spans of dimension $<2/\delta$, i.e. at most
> $2^{2/\delta}$ addresses per test.**

So for constant $\delta$, HL is equivalent to its restriction to constant-size spans. This is the rigorous form
of v1's "spans must be $O(1)$". It holds for every block-clause instance, without labels or presentability
assumptions. The trade-off is quantitative: $\delta$ forces spans of dimension $<2/\delta$ to carry at least half
of the deletion mass. Checks:
* `code/weight_class.py` part (a): all $3^N$ subcubes for $N\le7$ and all $d\le$ dim, 10387 pairs, 0 failures;
* part (b): $\mu(\Phi)\le\mu(\Phi_{<d})+\min_r|R_r|/A$ for all $d$ on 520 random instances, 0 violations.

**Withdrawn: v1 Prop. 4.1 ("locality is forced by the encoding").** v1 claimed that with polynomially many blocks
a test can single out addresses only inside subcubes of dimension $O(\log m)$. The inference from "act must
separate $Q$ from the rest of the span" to "act injective on the span" was a non sequitur. The $\bot$ letter
introduced in this very round breaks the claim.

Counterexamples:
* refute1/`p41_counter.py`: $N=3$, a 3-class `act` (all-zeros / all-ones / other), 3 blocks. Clauses over the whole
  cube with literals at $0^N,1^N$ and $\bot$ elsewhere. Exact $h=17=2A+1$.
* refute2/`targeted.py` (a): weight `act` with $B=N+1$. It singles out the antipodal corners; $h=9=2A+\tau$.

What remains true is only the achievability remark: $\mathrm{act}(a)=Ha$, for $H$ a parity-check matrix of
distance $>d$, separates all points of every $d$-subcube with $B=N^{O(d)}$. The real constraint on spans is Prop.
R and Corollary R.1 (counting), not the encoding.

**Proposition 4.2 (label-size cap, corrected).** Suppose every test at a site $r$ spans all $b$ label-bit
addresses of $r$. Then $\mu\le1/b$, because one wildcard per site suffices and there are $A/b$ sites (v1
mistakenly wrote "$2^N=A/b$"). This is now a special case of the phenomenon in R.1. On its own it does not imply
the $O(1)$-span conclusion; R.1 does.

**Proposition 4.3 (cut lemma).** Suppose all spans have dimension $\le d$. Then
$\sum_i\#\{\text{tests free in coordinate }i\}\le d\cdot\#\text{tests}$, so some coordinate cut is crossed by at
most $d/N$ of the tests. *(Double count.)*

The consequences are heuristic, not a barrier theorem:
* *Splice cheats:* $\sigma(a)=\sigma_{a_i}(a)$ fails only the tests failed inside the two halves plus the
  crossing tests.
* *Dictator cheats:* tables that should be constant along fibres are caught with probability $O(1/N)$.
* This is the reason every copy-and-check design I tried loses a factor $1/N$.
* Refuter 3 gives an instance: the axis-parallel Reed–Muller test rejects $x_1x_2+x_3x_4+\cdots$ with probability
  only about $1/N$.

**4.4 Roadmap to $\delta=1/\mathrm{poly}$ (a sketch, NOT a result).** Babai–Fortnow–Lund's oracle-3SAT queries
the oracle at projections of the variable vector. Its multilinearity test is axis-parallel, and the sum-check
tables are indexed by prefixes, so the tests are plausibly subcube-confined with poly-bit labels.

Paired with W3, a full proof would give NEXP-hardness of SSO/DISJOINT-SEP within $1+1/\mathrm{poly}(n)$, against
the current $1+2^{-\Theta(n)}$. Nothing of this is verified. Required pieces, each unproved:
1. **Max-degree regularity** (refuter 1): $D_{\max}$ must be within $\mathrm{poly}$ of the average degree. BFL's
   tables are read with highly non-uniform frequency, and $h\ge2A+v/D$ uses $D_{\max}$. Padding and
   regularisation must be done explicitly.
2. BFL multilinearity-test soundness: this is cited, not reproved.
3. NFA presentability of every test type.
4. The Poincaré-type bound for constancy along fibres on the Hamming graph, with its $1/\ell$ loss.

There is an alternative I did not explore (refuter 3): embed a constant-gap PCP's constraint graph into a
butterfly or Beneš network with Gray-coded levels, so that the edges are Hamming-local and the loss is $1/N$, as in
Polishchuk–Spielman and Ben-Sasson–Sudan style routing. There, succinct computability of the routing is the
obstacle. I make no significance claim for either route until a proof exists.

---

## 5. Integrality gaps of DFA-presented families

**Proposition G1 (shift family).** Let $S(m)=\{p_{ij}:i<j\}$, where $p_{ij}$ has $1$ at $i$, $0$ at $j$, and ${*}$
elsewhere. Then $h=\lceil\log_2m\rceil$ and $\tau^*\le4$, and $S(m)$ is accepted by a 4-state DFA ($O(m)$ when
layered).

*Proof.*
* A point set gives column subsets $c_i$, and $p_{ij}$ is hit iff $c_i\not\subseteq c_j$.
* *Lower bound:* the columns must be distinct.
* *Upper bound:* list the subsets by non-increasing size.
* *Fractional bound:* the uniform point hits each $p_{ij}$ with probability $1/4$. $\square$

The gap is $\ge\log_2m/4$. Data, from `run_shift.txt`: $\tau^*=2.5, 2.75, 2.846, 3.0$ for $m=5,8,9,12$. Only
$\tau^*\le4$ is proved.

*Credit:* round 2 already had a $\Theta(\log m)$ gap for DFA-presented families ($\mathcal F_2(m)$, via
Kleitman–Spencer/Katona; sso-gap §7, SYNTHESIS item 14). G1 is an alternative witness with a smaller automaton,
not quantitative progress.

**Proposition G2 (covering-array obstacle).** $\mathcal F_t(m)$ (exactly $t$ fixed entries) has a layered DFA with
$O(tm)$ states, $\tau^*=2^t$, and $h=\mathrm{CAN}(t,m)$.
* (a) A universal bound $h\le C\tau^*\log m$ for polynomial-size-DFA families would imply
  $\mathrm{CAN}(t,m)\le C2^t\log m$ for all $t\le m$.
* (b) $\omega(\log m)$ from the families $\mathcal F_t$ needs $\mathrm{CAN}(t,m)/2^t=\omega(\log m)$.

Bounds I know:
* the probabilistic upper bound $O(t2^t\log(m/t))$;
* Roux's recursion, which gives $\ge2^{t-2}\log_2(m-t+2)$ (as quoted in Choi–Kim–Oh, arXiv:1111.0587).

At $m=2t$ the question is whether $\mathrm{CAN}(t,2t)/2^t$ is $\Theta(\log t)$ or $\Theta(t)$. My belief that the
factor-$t$ gap for universal sets is open (Kleitman–Spencer; Seroussi–Bshouty; Naor–Schulman–Srinivasan) is
**recalled from memory and not verified**. Neither I nor the refuters confirmed it from downloaded papers.

Data on $\mathcal F_t(2t)$:

| $t$ | 1 | 2 | 3 | 4 | 5 |
|---|---|---|---|---|---|
| $\mathrm{CAN}(t,2t)$ | 2 | 5 | 12 | 24 | $49..70$ |
| $h/\tau^*$ | 1 | 1.25 | 1.5 | 1.5 | $[1.53,\,2.19]$ |

* $t\le4$: exact (`code/run_ca_half.txt`). $\mathrm{CAN}(4,8)=24$ agrees with Roux and the optimal $24\times12$ array.
* $t=5$:
  * CA(48;5,10) is UNSAT (`run_ca510_48.txt`).
  * The upper bound 70 is refuter 1's simulated-annealing array, `refute1/ca510_N70.txt`. I re-verified it with
    my own checker, `code/verify_ca.py` → `run_verify_ca70.txt`: all 252 5-sets covered.
  * v1's greedy bound of 78 is superseded.
  * Published covering-array tables (Colbourn) were not consulted and probably give a smaller upper bound.

These sizes cannot settle the asymptotics.

**Other candidates.** All of these are $O(\log)$; the heuristic remarks are as in v1. Kneser graphs have gap
$\le\log m$. Shift graphs are as above. The Borsuk-graph remark is heuristic. Concatenation powers need a blockwise
covering-array lower bound.

**Question** (not a conjecture): is $\chi\le O(\chi_f\log\mathrm{bd})$ for all graphs? A "yes" would lower C3's
ceiling to $O(\log m)$. It would not bear on constant factors.

---

## 6. Exact commands

```
# Lean (Lean 4 + Mathlib; no sorry, no native_decide)
cd lean
# needs lean/lake of leanprover/lean4:v4.38.0-rc2 on PATH (e.g. via elan)
lake env lean ../supplement/exact-spec-wildcard-barrier/lean/Wildcard.lean     # -> lean/lean_output.txt
lake env lean ../supplement/exact-spec-wildcard-barrier/lean/WeightClass.lean  # -> lean/weightclass_output.txt
#   robust_lower, robust_upper, gap, gap_tests, yes_side, cap, half_cover_gadget, two_points_classify:
#     [propext, Classical.choice, Quot.sound];  half_cover_test: [propext]
#   WeightClass.interval, meets_class, small_class: [propext, Classical.choice, Quot.sound]

cd ../supplement/exact-spec-wildcard-barrier/code
python3 wildcard_check.py 1 30 2 full ; HASH=1 python3 wildcard_check.py 5 12 3 full     # all-points W1 checks
python3 wildcard_check.py 2 150 2 cand; python3 wildcard_check.py 3 60 3 cand; HASH=1 python3 wildcard_check.py 4 60 3 cand
python3 lp_check.py 11 200 2; python3 lp_check.py 12 100 3; python3 lp_check.py 13 100 3 h
python3 weight_class.py 0 0 0     > run_weight_a.txt      # Prop R(a), exhaustive N<=7
python3 weight_class.py 1 400 2   > run_weight_b_N2.txt   # R.1 bound, R2 (bad => mu>0; no bad => mu<=1/2)
python3 weight_class.py 2 120 3   > run_weight_b_N3.txt
python3 ig_families.py shift 12 ; python3 ig_families.py ca 4
python3 ca_bound.py 5 10 48                               # UNSAT
python3 verify_ca.py ../refute1/ca510_N70.txt 5           # run_verify_ca70.txt: CA(70;5,10) valid
# refuters' independent checks: refute1/w1_check.py, w2_no.py, p41_counter.py, ca_anneal.py;
#   refute2/indep_check.py, targeted.py;  refute3/r3_check.py, r3_max_w2.py
```

---

## 7. Literature and credit

* **Round 2 (own project):**
  * sso-gap §6, P4 ($K\le\tau^*\le h\le3K/2$ for N1): the bounds of W1/W2 refine it.
  * P5, the universal filler, $\max(h(P),\tau_A)\le h\le h(P)+\tau_A$: W1 is its exact $\sigma$-dependent form.
  * The "interval obstruction" and the explicit request for a Hamming-local, automaton-recognisable gap CSP
    (= HL).
  * §7: $\Theta(\log m)$ gaps ($\mathcal F_2,\mathcal F_3$).
* **Covering arrays:** Choi–Kim–Oh arXiv:1111.0587 (Roux bound; $24\times12$ array). Kleitman–Spencer, Katona,
  Seroussi–Bshouty and Naor–Schulman–Srinivasan are from memory.
* **Biclique covers / $\chi$:** Mubayi–Vishwanathan arXiv:0903.3048; the Alon–Saks–Seymour line (Huang–Sudakov
  arXiv:1002.4687, Balodis et al. arXiv:2102.08348). These are about $\chi$, not $\chi/\chi_f$.
* **PCP side, from memory:** Babai–Fortnow–Lund 1991; Feige–Kilian and Lund–Yannakakis (gap templates);
  Polishchuk–Spielman and Ben-Sasson–Sudan (routing and tensor tests). I found no literature on PCPs with
  subcube-confined queries (`lit/search*.txt`, refute3/`lit_r3.txt`, with the fetched abstracts removed). Semantic Scholar was rate-limited.
* **Novelty, as far as I know:**
  * the $\bot$ letter and shared blocks;
  * the exact $\mu$ identity;
  * the transfer constants;
  * R2's $5/4$ cap with its P algorithm (idea due to refuter 2);
  * Prop. R / R.1's span reduction.
  
  All are elementary.

---

## 8. Hostile self-review (revised)

1. **The goal was not reached.** No multiplicative NEXP-hardness at all. §4.4 is an unverified sketch.
2. **v1 overclaimed; these claims are corrected or withdrawn here.**
   * "Machine-checked" for W1 as a whole: now "proved, abstract core machine-checked".
   * "A gap of $3/2$ always available" and "the integrality gap is off the critical path": withdrawn.
   * "Design capped at $3/2$": in effect $5/4$, by R2.
   * W3.1 claimed for all $\delta$: now $\delta\le1/2$ only.
   * Prop. 4.1: false, withdrawn.
   * "Reduces to one precise PCP question": that question is round 2's, now with constants.
   * CAN(5,10) $\le78$: now $\le70$.
3. **Conditionality.** W3.1 transfers from an open hypothesis. I give no evidence that GapWILDCARD$_\delta$ is
   NEXP-hard for any $\delta\gg1/A$. Moreover:
   * R.1 shows that any proof must produce constant-size spans carrying half of the deletion mass;
   * the cut lemma shows that such local tests are weak against splice cheats.

   Together these are evidence that the constant-$\delta$ hypothesis is hard, possibly false. **I do not have a
   barrier theorem ruling it out.** In particular, I did not determine whether GapWILDCARD$_\delta$ for
   $\delta\in(1/4,1/2]$, or on spans of dimension $\le1$ (succinct 2-CSPs with $\bot$), is in a smaller class.
4. **Paper-only parts.**
   * Domination and the correspondence between instance and model: three lines, and tested by all-points solvers
     that do not assume them.
   * Lemma P, and the product-NFA tests in R2(i).
   * The CSP step of R.1.
   * The SSO transfer, via Theorems B/C and T1 from earlier rounds.
5. **Small data.** $N\le3$ for W1 and R2; $t\le5$ for covering arrays. The asymptotic statements rest on proofs.
6. **G2's "open" status is recalled, not verified.** G1 adds no quantitative progress over round 2.
7. **Scope.** All of this concerns the SUBCUBE route and its robust encoding. Closure-based SSO reductions
   (sso-hard Thm 1) are untouched. They might avoid the universal filler, and with it the $5/4$ cap. This is the
   one structural reason to look there next.
