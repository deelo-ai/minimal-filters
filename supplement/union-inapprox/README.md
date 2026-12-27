# Union specifications: NEXP-hard to approximate within 2^(n^(1−ε))

> **Supports:** theory paper Lemma 9.1 and Thm 9.2.
>
> **Read the paper first;** this is the working report behind it, written during the research rounds
> (see [`docs/PROCESS.md`](../../docs/PROCESS.md)). The `refute*/` subfolders hold the checking agents' reports.
>
> **Internal labels used below:** Theorem N = Thm 9.2; Hypothesis H as in §9.1; `approx` = [`../union-inapprox-base/`](../union-inapprox-base/).
>
> **Quick check** (from the repository root): `(cd supplement/union-inapprox/code && python3 -B check_params.py)`
>
> `pfdm.tex` is the project's earlier report, which is not included; its labels map to the theory paper as in [`../INDEX.md`](../INDEX.md#labels-of-the-earlier-report-pfdmtex).

*Original title of the working report:* Track approx-deps: auditing the dependencies of B\*, and pushing the exponent from 1/2 to 1 − ε

All files are under `supplement/union-inapprox`:

* `code/` holds my code, written from scratch. I did not open the code in `supplement/union-inapprox-base` or the
  repository's code.
* `out/` holds the run logs.
* `lit/` held the arXiv sources I read (third-party, not kept; cited by arXiv identifier).

I did not edit anything in the repository.

## 0. Results at a glance

| # | Statement | Status |
|---|---|---|
| D1 | [O2, Thm 3.3] = pfdm.tex `thm:box`: $m(F[\mathcal P])=\alpha+\tau\beta$ | **Re-derived** line by line (§1). No gap found. **Checked by my own code**: 171 random box presentations, 26 of them with fooling set < m (§1.3). |
| D2 | [O2, Lemma 7.4(b)–(d)] (powers) | **Re-derived** (§2). **Checked** exhaustively on 80 random tables (3.0 M subsets for (b)). |
| D3 | The NEXP PCP, Fact 2.1 of supplement/union-inapprox-base | **Exact citation found and read**: Gur–O'Connor–Spooner, arXiv:2411.07972, Thm 1 and Thm 7.1(ii) (§3). The citations given by supplement/union-inapprox-base are partly wrong or unverified (§3.2). |
| D4 | Parallel repetition | **Exact statement read**: Holenstein, arXiv:cs/0607139, Theorem 4. Its hypotheses hold for the patched clause–variable game (§4). |
| **N** | **New. Assuming Theorem A and Lemma 4.1 of supplement/union-inapprox-base: for every fixed ε>0, GapPFDM with ratio $2^{n^{1-\varepsilon}}$ is NEXP-hard, already over 3 observations, and over 2 observations by `thm:B` (with a large constant number of colours).** Ratio $2^n$ is trivial. So, for each fixed ε, hardness holds at $2^{n^{1-\varepsilon}}$; ratios $2^{n/\mathrm{polylog}\,n}$ and $2^{\varepsilon n}$ are open. | **Proved, conditional** on the same external inputs as B\* (Theorem A of supplement/union-inapprox-base, Lemma 4.1 there, `thm:B`). I did not re-derive Theorem A or Lemma 4.1. Checked on 180 random instances with my code, and on more than 500 further instances by three referees' independent implementations (§5–6). |
| P' | Proposition P of supplement/union-inapprox-base (the "$\sqrt n$ barrier") | **Correct, and already scoped to $F[\cdot]$ in its own statement.** What fails is only the headline phrase "1/2 is the limit of the method": $G[\mathcal P,k]$ drops the $F[\cdot]$ gadget and avoids the barrier (§5.6). |

**The main point.** The exponent 1/2 came from paying $\Theta(\ell^2)$ for rigidity (memory vertices and
depth-indexed NFA copies), which buys an *exact* count. An exponential ratio needs no exact count. Two
things suffice:

* a lower bound $m\ge\tau$ that needs no rigidity at all;
* a crude upper bound in YES instances, $m\le\tau^{\,}\cdot 2^{O(p)}$.

Dropping all rigid machinery gives a filter of size $k\cdot\mathrm{poly}(p)$, where B\* had
$k^2\cdot\mathrm{poly}(p)$. The gap is still $2^{\Omega(k)}$.

**Credit, stated precisely.** The new filter $G[\mathcal P,k]$ is essentially the automaton
$N'_\kappa$ of supplement/union-inapprox-base Lemma 5.1 (cheap power, $t=0$), used **directly as the filter**: the
acceptance of each $N'_\kappa$ is wired to an answer sink of colour $a_\kappa$, rather than being fed
into the outer gadget $F[\cdot]$. The only structural changes are an exact-length $W$ chain in place of
the void bit-loop $\mathrm{vacc}$, and the last run step going straight to the sink. The contribution
of this track is the observation that the outer gadget is unnecessary for exponential ratios, together
with the proofs that this is safe (Lemmas 5.3–5.5). It is not a new gadget, and it is not new PCP
technology. Round 1 (Theorem A + B\*) already made the jump from ratio 3/2 to $2^{n^c}$. This round
moves the exponent from $1/2-\varepsilon$ to $1-\varepsilon$.

### 0.1 Revision log (after three independent refutation attempts)

Three referees built independent implementations (folders `refute1/`, `refute2/`, `refute3/`). None
found a mathematical break. Changes made in response:

1. **Parameter slip in §5.6 (real, fixed).** The old text allowed $D=1$ (when $\varepsilon>0.8$). Then
   $k=p$ and the displayed chain $B/A\ge2^{2k-2p}\ge2^k$ is false. The theorem was not affected, but the
   proof was wrong as written. Now $D\ge2$ is required, and the crude bound $A\le2^{k+2p}$ ("for large
   $p$") is replaced by a bound valid for all $p$, checked in exact integer arithmetic (`code/check_params.py`).
2. **Conditionality made explicit.** Theorem N is stated as conditional on supplement/union-inapprox-base Theorem A and
   Lemma 4.1.
3. **Overclaims removed.** "Answers open question 1 essentially completely" is withdrawn. The two
   observations **and** two colours case of open question 1 is still open, since $G$ uses an
   astronomically large constant number of colours. "Threshold $2^{n^{1-o(1)}}$" is replaced by the
   precise statement "hard at $2^{n^{1-\varepsilon}}$ for every fixed ε; trivial at $2^n$".
4. **Attribution.** $G$ is credited as the supplement/union-inapprox-base Lemma 5.1 automaton used directly (above).
   $\tau_f(\mathcal P^{\otimes k})=\tau_f^k$ and the non-multiplicativity of $\tau$ are credited to [O2]
   (§2.1).
5. **PCP citation reordered.** The classical scaled-up PCP theorem is cited first, and GOS24 is given as a
   modern statement whose text I checked. The non-adaptivity caveat is removed by the standard
   $2^q$-query remark (§3).
6. **Prop P** is reworded (§5.6). The size table in §6 is labelled as a formula count.

---

## 1. D1: the exact identity $m(F[\mathcal P])=\alpha+\tau(\mathcal P)\beta$

### 1.1 Statement

The statement is [O2, Thm 3.3] = pfdm.tex `thm:box`, for the filter of `con:FP` (A1)–(A7):

* $\alpha=2^{\ell+1}+1+r$;
* $\beta=2^L-1$.

### 1.2 Re-derivation

I re-derived the reached-set lemma (`lem:FP-table`, (R1)–(R6)) and both directions.

*Points I checked explicitly.*

1. *The re-check step.* $u\#\varrho q\,!$ leads back to $\{w_0\}\cup\{\mu^k_{\pi,0},\zeta^k_{\pi,0}:\pi\in\hat\Delta_k(I_k,u\#)\}$.
   The reasons:
   * only $w_j$ and the frozen copies $\zeta$ carry $!$;
   * $\zeta$ moves on bits keep $\pi$ (T7).
2. *The last position bit.* Only the $\mu^k_{\pi,L-1}$ have bit moves at depth $L-1$. So exactly
   $\{h_k:k\in A(u,x)\}$ is reached. This is non-empty by totality.
3. *Lower bound, the address trie.*
   * Different lengths are separated by the colours $d_j$.
   * Equal lengths are separated by $\sigma_i$ at a position where the strings differ. This needs
     $i\le|p|$, which holds.
   * $|Q_O|=r+2$ needs $0\sigma_1\in L_I$, i.e. $\ell\ge1$. This holds.
4. *Lower bound, the per-$q$ classes.*
   * Each class $\{u:\delta'(u\#q)=g\}$ is shareable, via the strings $u\#q!x$. These lie in $L_I$
     because $q!\in\mathsf{Re}$ when $|q|\le L-1$.
   * Distinct $q$ of equal length give disjoint classes, via $\sigma_i$.
   * The colours $e_{|q|}$ separate the lengths.
   * Hence the count is $\tau\cdot(2^L-1)$.
5. *Upper bound.* $F'_g$ is defined on every row S1–S6, including $u\#\varrho$ with $\varrho$ ending
   in $!$, which has colour $e_0$. In the case $L=1$, $[c,\varepsilon]\xrightarrow{b}\hat h$ is used.

*Result.* **I found no gap.** Two remarks:

* The proof of "≥" uses only determinism and $(\star)$.
* The identity holds for *every* box presentation. Nothing beyond totality is assumed about the NFAs:
  they may have cycles, several initial states, and $\#$-moves anywhere.

### 1.3 Computational check

*Code.*

* `code/boxfilter.py` builds $F[\mathcal P]$ from the text of `con:FP`.
* `code/check_box.py` does two things.
  1. It compares the reached-set output of $F[\mathcal P]$ with the table of `lem:FP-table` on
     **every** string up to length $\min(\ell+2L+2,7)$ over the full observation alphabet. This covers
     strings with a re-check $!$ and probes.
  2. It decides $m\le\alpha+\tau\beta$ (must be SAT) and $m\le\alpha+\tau\beta-1$ (must be UNSAT) with my
     own exact SAT encoding.

*The SAT encoding* (`code/flib.py: sat_min_le`). It has variables for:

* the transitions of an $N$-state deterministic filter;
* one colour per state, which is WLOG since shrinking a colour set preserves simulation;
* pairs $P(d,i)$ = "information state $d$ can be in state $i$". This is an over-approximation of the
  product reachability, which is sound and complete.

Symmetry breaking pins a greedily found set of pairwise incompatible information states to distinct
states. This is sound by relabelling.

*Generator modes.* Presentations come from four modes:

* random NFAs with cycles, several initial and final states, and $\#$ anywhere;
* random answer tables realised by trie NFAs;
* tables mixed with a random NFA;
* slot presentations of random hypergraphs with 2- and 3-edges, $\ell\le3$.

The slot mode produces instances with $\tau>\omega_2$. There the fooling-set pinning is smaller than
$m$, so the UNSAT call does real work.

| command (cwd `code/`) | result |
|---|---|
| `python3 check_box.py 4 30` | `ALL OK {'OK': 30, 'tau2': 21, 'clique<m': 5, 'tau1': 6, 'tau4': 1, 'tau3': 2}` (`out/box_seed4.txt`) |
| `python3 check_box.py 5 60` | `ALL OK {'OK': 60, 'tau2': 36, 'tau1': 16, 'tau3': 7, 'clique<m': 12, 'tau4': 1}` (`out/box_seed5.txt`) |
| `python3 check_box.py 6 60` | `ALL OK {'OK': 60, 'tau2': 35, 'clique<m': 9, 'tau3': 6, 'tau1': 19}` |
| earlier smoke runs, seeds 1–3 | 21 instances OK |

On every instance the table check passed and $m=\alpha+\tau\beta$ held exactly. The table check covered
between 148 and 1 333 strings per instance.

*Independent re-check by a referee.* `refute2/fp.py` is an independent implementation of `con:FP`, from
pfdm.tex lines 3465–3500. `python3 fp.py 7 25` gave ALL OK on 25 instances, each SAT at $\alpha+\tau\beta$
and UNSAT at $\alpha+\tau\beta-1$. On those 25 the greedy clique already reached $m$, so they stress the
upper bound more than the shareability lower bound. The 26 clique<$m$ instances above are the ones that
stress it.

*Limits.* This is an independent re-check of the repository's theorem, not a new result. Instances are
small ($\ell\le3$, $L\le2$), and the string-table check is length-bounded at 7.

---

## 2. D2: [O2, Lemma 7.4] (powers)

### 2.1 Statement and re-derivation

The table of the power is $A^{\otimes k}(u,\mathbf jx)=A(u_j,x)$ for $j<k$, and $[r]$ for $j\ge k$.

**(b) $S\subseteq U^k$ is shareable iff every projection $\pi_j(S)$ is shareable.** A position $\mathbf jx$
with $j<k$ constrains only coordinate $j$, so
$\bigcap_{u\in S}A(u_j,x)=\bigcap_{v\in\pi_j(S)}A(v,x)$. Void positions never fail.

**(c) $\tau\le\tau(\mathcal P^{\otimes k})\le\tau^k$.**

* *Upper bound.* Products of shareable classes are shareable by (b).
* *Lower bound.* The first projections of the classes are shareable and cover $U$.

**(d) $\tau(\mathcal P^{\otimes k})\ge\tau_f(\mathcal P^{\otimes k})\ge\tau_f(\mathcal P)^k$.**

1. Take an optimal dual $w\ge0$, i.e. $w(T)\le1$ for every shareable $T$, with $\sum w=\tau_f$.
2. Put $w^{\otimes k}(u)=\prod_jw(u_j)$.
3. A shareable $S$ satisfies $S\subseteq\prod_j\pi_j(S)$, so
   $w^{\otimes k}(S)\le\prod_jw(\pi_j S)\le1$.
4. Therefore $w^{\otimes k}$ is dual-feasible, with value $\tau_f^k$.

I found no gap. The upper direction $\tau_f(\mathcal P^{\otimes k})\le\tau_f(\mathcal P)^k$ is
[O2, Remark 7.7, step (1)] (product covers). Combined with (d), this gives
$\tau_f(\mathcal P^{\otimes k})=\tau_f(\mathcal P)^k$ exactly. This is the textbook multiplicativity of
the fractional cover number. **It is not a finding of this track.**

That $\tau$ is not multiplicative is also already in [O2] (§7, after Remark 7.7). There, $G=C_5+3K_1$ in
its graph presentation gives $\tau(P_5^{\otimes2})=\chi(C_5\vee C_5)=8<9=\tau^2$, verified there by SAT.

### 2.2 Computational check

`code/check_power.py` works on abstract tables, both random dense and slot type.

* (b) is checked over **all** subsets of $U^k$.
* (c) is checked by exact $\tau$ via backtracking.
* (d) is checked by an LP for $\tau_f$ (scipy/HiGHS).

| command | result |
|---|---|
| `python3 check_power.py 1 40` | `ALL OK {'trials': 40, 'subsets': 1510200, 'strict_c_upper': 2, 'strict_d': 0}` |
| `python3 check_power.py 2 40` | `ALL OK {'trials': 40, 'subsets': 1313640, 'strict_c_upper': 1, 'strict_d': 0}` |

*What the data show.*

* $\tau(\mathcal P^{\otimes k})<\tau^k$ occurs, for example $\tau=2,\ \tau(\mathcal P^{\otimes2})=3$. This
  confirms that $\tau$ is not multiplicative.
* $\tau_f(\mathcal P^{\otimes k})=\tau_f(\mathcal P)^k$ held in every trial.

---

## 3. D3: the exact PCP theorem

### 3.1 What is needed

Fact 2.1 of supplement/union-inapprox-base needs a verifier for a fixed NEXP-complete $L$ with these properties:

* it runs in time $\mathrm{poly}(|w|)$;
* it uses $\mathrm{poly}(|w|)$ random bits;
* it makes $O(1)$ non-adaptive queries to a binary proof of exponential length;
* it has perfect completeness and soundness $\le1/2$.

### 3.2 Primary (classical) source, and the modern statement I checked

**Primary.** The needed statement, $\mathsf{NEXP}=\mathsf{PCP}[\mathrm{poly}(n),O(1)]$ with perfect
completeness and a polynomial-time verifier, is the classical scaled-up PCP theorem. It combines:

* efficient (polylog-time) verification of exponential-size proofs, from Babai–Fortnow–Levin–Szegedy
  1991, and in sharper form BGHSV05 (§3.3);
* the constant-query composition of Arora–Safra and Arora–Lund–Motwani–Sudan–Szegedy.

It is commonly stated in textbooks, e.g. as $\mathsf{PCP}(\mathrm{poly}(n),1)=\mathsf{NEXP}$ in
Arora–Barak. **I could not open these originals or textbooks here** (publisher hosts are blocked), so
this is cited from standard knowledge, not from my own reading.

**Modern statement whose text I checked.** I read the following arXiv source myself
(`lit/src_2411.07972/main.tex`, arXiv source, not kept). Its proof composes many recent components, so it is a heavier
dependency than the classical theorem. I use it only as a checked, explicit statement of the classical
fact.

**T. Gur, J. O'Connor, N. Spooner, "A Zero-Knowledge PCP Theorem", arXiv:2411.07972 (2024).**

* **Theorem 1** (`ithm:NEXP`): "There exist PCPs for NEXP of exponential length with a non-adaptive
  verifier that reads O(1) bits of the proof, which are perfect zero-knowledge against any efficient
  adversary."
* **Theorem 7.1(ii)**: $\mathsf{NEXP}\subseteq\mathsf{PZKPCP}[\mathrm{poly}(n),1]$.

Their Definition of a PCP (Section 2.2) requires:

* a **PPT verifier**;
* **completeness probability exactly 1**;
* **soundness ≤ 1/2**.

The class $\mathsf{PZKPCP}[r,q]$ counts randomness $O(r)$ and queries $O(q)$ over the Boolean
alphabet (their `def:PZK-PCP-class`, lines 768–777). So this is exactly Fact 2.1; the zero-knowledge
property is a bonus. Their completeness is "probability 1 over $\pi\leftarrow$ honest prover", so every
proof in the support of the honest prover is accepted with probability 1. In particular a fixed perfect
proof exists, which is what Theorem A uses.

*Non-adaptivity is automatic.* Theorem 1 states non-adaptivity, but it is not needed. A verifier making
$q=O(1)$ adaptive queries becomes non-adaptive by querying all $\le2^q-1$ positions of its query tree.
Each position is computable in polynomial time from the randomness and the hypothetical earlier answers.
The query count is still $O(1)$, and completeness and soundness are unchanged.

*Converting to circuits.* A PPT non-adaptive verifier gives, in time $\mathrm{poly}(|w|)$:

* circuits $Q_1,\dots,Q_q$ computing the query positions from the randomness;
* a circuit $D$ computing the decision.

This is the standard Cook–Levin unrolling of a poly-time machine. It is exactly the presentation that
Lemma 2.2 of supplement/union-inapprox-base uses.

### 3.3 The classical citations

**Ben-Sasson, Goldreich, Harsha, Sudan, Vadhan, "Short PCPs verifiable in polylogarithmic time", CCC
2005, pp. 120–134.**

* Bhangale–Harsha–Paradise–Tal (arXiv:2005.03123, environment `thm:bghsv2`, Section 2) restate
  **[BGHSV05, Theorem 2.6]**: for $L\in\mathsf{NTIME}(T)$ and every $\epsilon\in(0,1)$ there is a PCP
  verifier over $\{0,1\}$ with:
  * soundness error $\epsilon$;
  * query complexity $O(1/\epsilon)$;
  * randomness $\log T+\log^{O(\epsilon)}T$.
* Their definition of a PCP has perfect completeness and non-adaptive verifiers.
* That restatement **omits the running time**. The $\mathrm{poly}(n,\log T)$ verifier time is the
  subject of BGHSV05, and BHPT Thm `thm:outerBGHSV` item 5 attributes the time bound to it. But I could
  not open BGHSV05 itself, because the tifr.res.in, ECCC and ACM hosts are blocked.
* So "BGHSV05 Thm 2.6 with verifier time poly(n, log T)" is **very likely right but not verified by me
  line by line**.

**The other citations in supplement/union-inapprox-base.**

* supplement/union-inapprox-base Fact 2.1 says Ben-Sasson–Viola 2014 "give a projection version directly". I could not
  verify this. Jahanjou–Miles–Viola (arXiv:1311.3171, line 1709 of the source) cite **BV14 Thm 2.2**
  only for a *succinct Cook–Levin* statement: the $i$-th clause of a 3CNF of size $\tilde O(2^n)$,
  computable with locality 1. That is not a gap PCP with $O(1)$ queries.
* Two referees recall independently that Ben-Sasson–Viola, "Short PCPs with projection queries"
  (ICALP 2014), has $\mathrm{poly}(n)$ projection queries for $\mathsf{NTIME}(2^n)$, not $O(1)$. That would
  explain why it is not the right citation. I could not re-fetch it to confirm, since an arXiv title
  search for "projection queries" returned nothing.
* **Recommendation:** drop BV14 as the source of Fact 2.1. Cite the classical scaled-up PCP theorem
  (BFLS91 + ALMSS / BGHSV05 Thm 2.6) as primary, and GOS24 Thm 1 / Thm 7.1(ii) as a checked modern
  statement.
* The old "ALMSS scales up" remark is true in spirit, but it needs the efficient-verifier work
  (BFLS91 / BGHSV05). Padding alone gives an exponential-time verifier.

---

## 4. D4: parallel repetition

**Holenstein, "Parallel repetition: simplifications and the no-signaling case", arXiv:cs/0607139.**
I read its source: Theorem 4, `thm:pr_local`, which is Theorem 1 in the ToC 2009 version by
reputation; I did not check the ToC numbering. Its statement is:

> For any game $\mathcal G$ with value $v$ and any integer $n$:
> $v(\mathcal G^n)\le\bigl(1-\frac{(1-v)^3}{6000}\bigr)^{n/\log(|\mathcal A||\mathcal B|)}$.

Here a game is:

* an arbitrary distribution $P_{XY}$ on finite question sets;
* a deterministic predicate $Q(x,y,a,b)$.

The repeated game is the product distribution with the AND of the predicates.

**Application to Lemma 2.2 of supplement/union-inapprox-base (the patched clause–variable game).**

1. *Deterministic predicate.* Without the patch, an edge $(R,j)$ and an edge $(R,j')$ with
   $Q_j(R)=Q_{j'}(R)$ give the same question pair but different predicates $x_j=y$ and $x_{j'}=y$. So
   the predicate would depend on hidden randomness. The patch restricts A's answers to
   $\mathrm{Acc}(R)$, which forces $x_j=x_{j'}$ whenever $Q_j(R)=Q_{j'}(R)$. Then
   $V(R,b,x,y)=[x\in\mathrm{Acc}(R)\wedge x_j=y\text{ for any }j\text{ with }Q_j(R)=b]$ is well defined.
   I re-derived this and the value bound $\mathrm{val}\le1-\frac1{2q}$, as in supplement/union-inapprox-base Lemma 2.2.
2. *Question distribution.* It is the push-forward of the uniform distribution on edges; Holenstein
   allows any distribution.
3. *Edges of the repetition.* The $k$-fold repetition is again the uniform image of edge $k$-tuples.
   So "value as a fraction of edges won", which Lemma 3.5 there uses, equals the game value.
4. *Answer sets.* $|\mathcal A||\mathcal B|=2^{q}\cdot2$ is a constant.

So Corollary 2.4 of supplement/union-inapprox-base is justified with an exact reference.

**A simplification.** For the new result (§5) any $b>2$ in Theorem A suffices, not $b=8$. This only
changes constants.

---

## 5. New: hardness at ratio $2^{n^{1-\varepsilon}}$

### 5.1 Why the exponent was 1/2, and why that is avoidable

In $F[\mathcal P^{[k,t]}]$ the gap is $2^{\Theta(k)}$, but the size is $\Theta(k^2)\mathrm{poly}(p)$. Two
parts are quadratic in $k$:

* the $\ell'^2=(k\ell)^2$ memory vertices $m_{i,b,j}$;
* the depth-indexed NFA copies $\nu_{\pi,j}$, with $j\le k\ell$ and $\pi$ ranging over $\Theta(k\ell)$
  states.

Both serve **rigidity**: they make $\alpha$ and $\beta$ exact. An exponential ratio does not need
exactness:

* the lower bound $m\ge\tau$ uses only the strings $u\#x$ and $u\#$, and no probes, tries or
  re-check symbol;
* in YES instances a coarse upper bound $\tau\cdot2^{O(p)}$ is enough, because $\tau$ jumps from $2^k$
  to $8^k$.

What remains to check is that a filter **without** depth indexing does not create unwanted constraints on
malformed strings. Lemma 5.3 does this.

### 5.2 Construction G (the lean power filter $G[\mathcal P,k]$)

This is the automaton $N'_\kappa$ of supplement/union-inapprox-base Lemma 5.1 (with $t=0$), used directly as the filter.
For each $\kappa$, acceptance is routed into an answer sink $h_\kappa$. The void component ends in an
exact-length chain $W$ instead of the loop $\mathrm{vacc}$, so that every component is layered after $\#$
(Lemma 5.3).

*Input.*

* a box presentation $\mathcal P=(\ell,L,N_1..N_r)$ with $N_\kappa=(Q_\kappa,I_\kappa,\Delta_\kappa,\mathit{Fin}_\kappa)$;
* $k\ge1$; put $\lambda=\mathrm{bitlength}(k-1)$, and let $\mathrm{code}(j)\in\{0,1\}^\lambda$ be $j$ in
  binary.

*Observations and colours.* The observations are $\{0,1,\#\}$. The colours are $e,a_1,\dots,a_r$. Every
vertex has colour $e$, except the answer sinks $h_\kappa$, which have colour $a_\kappa$.

*Vertices and transitions of each answer $\kappa$* (index $\kappa$ omitted; $b$ ranges over bits):

* **Skip chain.** $s_0,\dots,s_{(k-1)\ell}$, with $s_0$ initial and $s_i\xrightarrow b s_{i+1}$.
* **Blocks.** $\mathrm{blk}(j,i,q)$ for $j<k$, $1\le i\le\ell$, $q\in Q$:
  * $s_{j\ell}\xrightarrow b\mathrm{blk}(j,1,q)$ for $q\in\Delta(I,b)$;
  * $\mathrm{blk}(j,i,q)\xrightarrow b\mathrm{blk}(j,i+1,q')$ for $q'\in\Delta(q,b)$.
* **After-states.** $\mathrm{aft}(j,q)$ for $j<k-1$:
  * $\mathrm{blk}(j,\ell,q)\xrightarrow b\mathrm{aft}(j,q)$;
  * $\mathrm{aft}(j,q)\xrightarrow b\mathrm{aft}(j,q)$, a self-loop.
* **Hash.** From $\mathrm{blk}(j,\ell,q)$, and from $\mathrm{aft}(j,q)$ if $j<k-1$: on $\#$ to
  $\mathrm{chk}(j,0,p)$ for $p\in\Delta(q,\#)$. If $\lambda=0$ the move goes to $\mathrm{run}(0,p)$
  instead.
* **Check chain.** $\mathrm{chk}(j,d,p)$ for $d<\lambda$. It reads exactly the bit $\mathrm{code}(j)_d$,
  and then goes to $\mathrm{run}(0,p)$.
* **Run chain** (shared by all $j$). $\mathrm{run}(i,q)$ for $0\le i\le L-1$:
  * $\mathrm{run}(i,q)\xrightarrow b\mathrm{run}(i+1,q')$ for $q'\in\Delta(q,b)$, when $i<L-1$;
  * $\mathrm{run}(L-1,q)\xrightarrow bh_\kappa$ iff $\Delta(q,b)\cap\mathit{Fin}\ne\emptyset$.

*Void component* (one shared copy, only if $k<2^\lambda$). Its vertices are an initial vertex
$\mathrm{vskip}$, a layered comparator, and a chain $W_0..W_{L-1}$:

* $\mathrm{vskip}$ has a bit self-loop, and $\mathrm{vskip}\xrightarrow{\#}E_0$.
* The comparator has states $E_d$ ("equal to $\mathrm{code}(k)$ so far") and $G_d$ ("already greater").
  * $E_d$ reading bit $b$: if $b>\mathrm{code}(k)_d$, go to $G_{d+1}$; if equal, go to $E_{d+1}$; if
    smaller, there is no move.
  * $G_d$ goes to $G_{d+1}$ on both bits.
  * Layer $\lambda$ is identified with $W_0$.
* The chain: $W_i\xrightarrow bW_{i+1}$, and $W_{L-1}\xrightarrow bh_\kappa$ for every $\kappa$.

*Size.*
$$|V(G)|=r\bigl[(k-1)\ell+1+k\ell|Q|+(k-1)|Q|+k\lambda|Q|+L|Q|\bigr]+r+O(\lambda+L)$$
$$|\text{transitions}|=O\bigl(r\,k(\ell+\lambda+1)(|Q|+|\Delta|)+rL|\Delta|\bigr).$$
This is **linear in $k$** up to the $\lambda=O(\log k)$ factor. $G$ is computable in time
$\mathrm{poly}(k,|\mathcal P|)$ and is vertex-single-output. It has $r+1$ initial vertices, which union
semantics allows, and is cyclic, through aft and vskip. $F[\mathcal P]$ is cyclic too, through $!$.

### 5.3 Reached sets

For a bit string $w$ and $j<k$, call block $j$ **active** in $w$ if:

* $|w|=(j+1)\ell$; or
* $j<k-1$ and $|w|>(j+1)\ell$.

Write $\mathrm{chunk}_j(w)=w[j\ell,(j+1)\ell)$.

**Lemma 5.3.** Let $w\in\{0,1\}^*$, $y\in\{0,1\}^*$ and $z\in\{0,1,\#\}^*$.

**(a)** $V_G(w)$ consists of vertices of colour $e$.

**(b)** If $|y|<\lambda+L$, then $V_G(w\#y)$ consists of vertices of colour $e$.

**(c)** If $|y|=\lambda+L$, write $y=\mathbf jx$. Then $V_G(w\#y)=\{h_\kappa:\kappa\in A^*(w,y)\}$, where:

* $A^*(w,y)=[r]$ if $j\ge k$;
* $A^*(w,y)=A(\mathrm{chunk}_j(w),x)$ if $j<k$ and block $j$ is active in $w$;
* $A^*(w,y)=\emptyset$ otherwise.

**(d)** Every string with two $\#$, and every $w\#y$ with $|y|>\lambda+L$, crashes.

In particular, for $|u|=k\ell$ every block is active. So
$$C(G,u\#\mathbf jx)=\{a_\kappa:\kappa\in A^{\otimes k}(u,\mathbf jx)\}\qquad(\dagger)$$
which is non-empty by totality.

*Proof.*

1. *Before $\#$.* The vertices with a $\#$-move are $\mathrm{blk}(j,\ell,\cdot)$ (all $j$),
   $\mathrm{aft}(j,\cdot)$ ($j<k-1$) and $\mathrm{vskip}$. After $\#$ every component is layered:
   * check chains have depth $\lambda$;
   * the run chain has depth $L$;
   * the comparator and the $W$ chain have depth $\lambda+L$;
   * none of them has a $\#$-move;
   * the sinks have no moves at all.

   This gives (b) and (d), and it shows that $h$'s are reached only after exactly $\lambda+L$ bits
   following $\#$.
2. *Reaching $\mathrm{blk}(j,\ell,q)$.* The skip chain is depth-exact and enters block $j$ only from
   $s_{j\ell}$. So a run that reaches $\mathrm{blk}(j,\ell,q)$ has read exactly $(j+1)\ell$ bits, the
   last $\ell$ of them being $\mathrm{chunk}_j(w)$, and $q\in\hat\Delta(I,\mathrm{chunk}_j(w))$. The
   after-states keep $q$ and absorb any positive number of further bits, but only for $j<k-1$.
3. *Reading $\#$ at position $|w|$.* A run of the main component can do this through block $j$ iff
   block $j$ is active.
4. *After $\#$.* The check chain forces $\mathbf j=\mathrm{code}(j)$. The run chain reads $x$ along
   $\Delta$, and the last bit enters $h_\kappa$ iff $\hat\Delta(I,\mathrm{chunk}_j(w)\#x)\cap\mathit{Fin}\ne\emptyset$,
   i.e. iff $\kappa\in A(\mathrm{chunk}_j(w),x)$. Here $\#$-moves of $N$ are applied exactly once,
   between chunk and $x$.
5. *Void component.* It accepts $w\#\mathbf jx$ iff $j\ge k$, for every $w$, into all $h_\kappa$.
6. *Combining.* Points 2–5 give (c). $\square$

### 5.4 Lower bound

**Lemma 5.4.** For every box presentation and every $k\ge1$:
$$m(G[\mathcal P,k])\ \ge\ \tau(\mathcal P^{\otimes k})\ \ge\ \tau_f(\mathcal P)^k.$$

*Proof.*

1. Let $F'$ be a deterministic simulator with transition function $\delta'$.
2. For $u\in U^k$ we have $u\#\in L_I(G)$, because $u\#\mathbf jx\in L_I(G)$ by $(\dagger)$ and $L_I$
   is prefix-closed. So $\delta'(u\#)$ is defined.
3. Put $S_g=\{u:\delta'(u\#)=g\}$.
4. Fix a position $y$. All $u\#y$ with $u\in S_g$ lie in $L_I(G)$ and reach the common state
   $\delta'(g,y)$, by $(\star)$.
5. That state has a non-empty colour set contained in every $C(G,u\#y)=\{a_\kappa:\kappa\in A^{\otimes k}(u,y)\}$.
6. So $\bigcap_{u\in S_g}A^{\otimes k}(u,y)\ne\emptyset$, i.e. $S_g$ is shareable in $\mathcal P^{\otimes k}$.
7. The $S_g$ partition $U^k$, so there are at least $\tau(\mathcal P^{\otimes k})$ of them.
8. The second inequality is Lemma 7.4(d), §2. $\square$

### 5.5 Upper bound from a colouring

**Lemma 5.5.** Suppose $U=\{0,1\}^\ell$ is partitioned into $c$ shareable classes by
$g:U\to\{0,\dots,c-1\}$. Then a deterministic filter $F'_g$ with at most
$$\mathrm{Yb}(\ell,L,k,r,c)=\sum_{i=0}^{k\ell}c^{\lfloor i/\ell\rfloor}2^{i\bmod\ell}\;+\;c^{k-1}\;+\;c^k\,(2^{\lambda+L}-1)\;+\;r$$
states simulates $G[\mathcal P,k]$.

*States of $F'_g$.* All have colour $e$, except the sinks $\hat h_\kappa$, which have colour $a_\kappa$.

* **R** $(\gamma_0..\gamma_{m-1};p)$ for prefixes $w$ with $|w|\le k\ell$. It records the classes of the
  $m=\lfloor|w|/\ell\rfloor$ complete chunks and the current partial chunk $p$.
* **O** $(\gamma_0..\gamma_{k-2})$ for $|w|>k\ell$, with a bit self-loop.
* **P** $(\gamma;y)$ for $\gamma\in[c]^k$ and $|y|<\lambda+L$.

*Transitions.*

* On $\#$, R or O goes to $P(\gamma;\varepsilon)$, where $\gamma$ is the recorded vector padded with
  0s.
* $P(\gamma;y)$ reads bits. On the last bit it goes to $\hat h_{T_\gamma(\mathbf jx)}$, where:
  * $T_\gamma(\mathbf jx)\in\bigcap_{v:g(v)=\gamma_j}A(v,x)$ for $j<k$; this exists because the class
    is shareable;
  * $T_\gamma(\mathbf jx)$ is arbitrary for $j\ge k$.

*Proof of simulation.* $F'_g$ is defined on all of $\{0,1\}^*\cup\{0,1\}^*\#\{0,1\}^{\le\lambda+L}$,
which contains $L_I(G)$ by Lemma 5.3(d). On strings without a full position both filters output only
$e$, by Lemma 5.3(a)(b).

Now take $w\#\mathbf jx\in L_I(G)$, so $A^*(w,\mathbf jx)\ne\emptyset$.

* If $j\ge k$, every answer is allowed.
* If $j<k$, block $j$ is active in $w$.
  * If $|w|\le k\ell$, chunk $j$ is complete, so its class was recorded by R.
  * If $|w|>k\ell$, then $j\le k-2$, because $j=k-1$ is active only when $|w|=k\ell$, so its class was
    recorded by O.

  In both cases $\gamma_j=g(\mathrm{chunk}_j(w))$, and
  $T_\gamma(\mathbf jx)\in A(\mathrm{chunk}_j(w),x)=A^*(w,\mathbf jx)$.

*Count.* Count the reachable R, O, P and sink states. $\square$

### 5.6 The theorem

**Theorem N (conditional on supplement/union-inapprox-base Theorem A and Lemma 4.1).** Assume supplement/union-inapprox-base Theorem A
(NEXP-hardness of $\chi\le2$ versus $\chi_f\ge b$ for NP-circuit hypergraphs of constant rank) and its
Lemma 4.1 (slot presentation as a box presentation, with witnesses). Then for every fixed
$\varepsilon\in(0,1)$, $\mathrm{GapPFDM}_\rho$ with $\rho(n)=2^{n^{1-\varepsilon}}$ is NEXP-hard. This
holds:

* on vertex-single-output filters with 3 observations and $r+1=O(1)$ colours;
* by `thm:B`, also with **2 observations**.

Consequently:

* no polynomial-time algorithm approximates $m(F)$ within $2^{n^{1-\varepsilon}}$, unconditionally;
* a polynomial-space one exists iff NEXP = PSPACE;
* the gap problem lies in neither promise-NP nor promise-coNP.

Since $1\le m(F)\le2^{|V|}\le2^n$, outputting $2^{|V|}$ is a polynomial-time $2^{n}$-approximation. So
hardness holds at $2^{n^{1-\varepsilon}}$ for every fixed ε, and ratio $2^n$ is trivial. (Informally
"threshold $2^{n^{1-o(1)}}$". Hardness is proved for each fixed ε, not for every $o(1)$ function.)
The same holds with $|V|$ in place of $n$. The number of colours is a huge constant. Two observations
together with two colours remain open.

*Proof.*

*Source.* By Theorem A of supplement/union-inapprox-base (any constant $b>2$; take $b=8$) and its Lemma 4.1, it is
NEXP-hard to distinguish, for box presentations $\mathcal P$ computed in polynomial time:

* $\tau(\mathcal P)\le2$;
* $\tau_f(\mathcal P)\ge8$.

Here the rank $r$ is a constant. Let $p=|\mathcal P|$; padding with dummy gates makes $p$ larger than
any constant. Then $\ell,L,|Q_\kappa|,|\Delta_\kappa|\le p$.

*Parameters.* Fix an integer $D\ge2$ with $\varepsilon(D+4)>4$, e.g.
$D=\max(2,\lfloor4/\varepsilon\rfloor-3)$. Put $k=p^D$ and output $(G[\mathcal P,k],A,B)$ with
$A=\mathrm{Yb}(\ell,L,k,r,2)$ and $B=8^k$. Both numbers have $O(k)$ bits. (The earlier version allowed
$D=1$, where $k=p$ and the old chain $B/A\ge2^{2k-2p}\ge2^k$ fails. $D\ge2$ fixes it.)

*YES.* A 2-class partition exists (pad with an empty class if $\tau=1$). By Lemma 5.5, $m\le A$.

*NO.* By Lemma 5.4, $m\ge\tau_f(\mathcal P)^k\ge8^k=B$.

*Ratio.* Bound the four terms of Yb with $c=2$ and $\ell,L\le p$, $r\le2^p$:

* In the first sum, $\lfloor i/\ell\rfloor+(i\bmod\ell)\le k+\ell-1$ for $i\le k\ell$, so the sum is at
  most $(k\ell+1)2^{k+\ell-1}\le\tfrac12(kp+1)2^{k+p}$.
* The second term is $2^{k-1}$.
* For the third term, $2^\lambda\le2k$, so it is at most $2^k\cdot2k\cdot2^L\le2k\cdot2^{k+p}$.
* The fourth term is $r\le2^p$.

Hence, for every $p\ge1$, $A\le(3kp+3)\,2^{k+p}+2^p\le(3kp+4)\,2^{k+p}$. Therefore
$$B/A\ \ge\ 2^{3k-k-p-\log_2(3kp+4)}=2^{2k-p-\log_2(3kp+4)}\ \ge\ 2^k\quad\text{iff}\quad k\ge p+\log_2(3kp+4).$$
With $k=p^D$ and $D\ge2$, this holds for all $p\ge4$: at $p=4$, $16\ge4+\log_2196\approx11.6$, and the
gap $p^D-p-\log_2(3p^{D+1}+4)$ grows with $p$. `code/check_params.py` confirms
$A\le(3kp+3)2^{k+p}+2^p$ and $B\ge2^kA$ in exact integer arithmetic, in the worst case $\ell=L=p$,
$r=2^p$, for $D=2$ ($4\le p<40$), $D=3$ ($4\le p<14$) and $D=4$ ($4\le p<8$): 50 rows, 0 failures
(`out/params.txt`). It also exhibits the $D=1$ slip: at $k=p$ the old intermediate bound $2^{2k-2p}=1$.
(In that case the true $B/A$ is still large, but the written proof was wrong.)

*Size.*

* From §5.2, $|V|+|\text{transitions}|\le C_r\,k\log k\cdot p^2$.
* Names cost $O(\log(kp))$ bits each, so $n\le C\,k\,p^2\log^2(kp)\le C\,p^{D+3}$ for large $p$.
* Then $n^{1-\varepsilon}\le C\,p^{(D+3)(1-\varepsilon)}\le p^{D}=k$, because
  $(D+3)(1-\varepsilon)=D+3-\varepsilon(D+3)<D-1+\varepsilon$, and so the power of $p$ is at most
  $D-1+\varepsilon<D$.
* Hence $B\ge2^{n^{1-\varepsilon}}A$.

*Two observations.* Apply `thm:B` with $\gamma_0=e,\gamma_1=a_1$. It gives
$m(\mathrm{Bin}(G))=4m(G)+1$, thresholds $4A+1$ and $4B+1$ with ratio $\ge B/(2A)\ge2^{k-1}$, and size
$O(|Y||V|+|T|)=O(n)$. The same exponent computation applies.

*Consequences.* These follow from [O2, Lemma 1.4] / pfdm.tex `thm:approx` (1)–(3), exactly as there.
$\square$

**Relation to Proposition P.** Proposition P of supplement/union-inapprox-base is correct: on $F[\mathcal P']$ inputs the gap
problem with $\rho\ge2^{\sqrt n}$ is in P. It is a property of the family $F[\cdot]$, whose minimum always
lies in $[\alpha+\beta,\,2^\ell(\alpha+\beta))$ with $\ell^2<n$.

supplement/union-inapprox-base states Prop P explicitly for filters of the form $F[\mathcal P]$. Its §6 already says that
closing the gap "requires a filter gadget that beats Proposition P". So the proposition itself is not
refuted. What fails is only the headline phrase "1/2 is the limit of the method" (supplement/union-inapprox-base title and
summary). $G[\cdot]$ has no such window: its minimum ranges up to $2^{\Theta(k)}$ while $n$ is
$k\cdot\mathrm{poly}(p)$. **The 1/2 barrier is specific to $F[\cdot]$, as Prop P states. Theorem N
avoids it by dropping that gadget.** The exactness bought by the $\ell^2$ rigid tries is needed for the
3/2 theorem in pfdm.tex, but not for exponential ratios.

### 5.7 How far can this go?

The ratio is $2^{\Theta(k)}$ and $n=\Theta(k)\cdot\mathrm{poly}(p)$. Because $k\le\mathrm{poly}(p)$ in
any polynomial-time reduction, the method yields every exponent $1-\varepsilon$ but **not**
$2^{n/\mathrm{polylog}\,n}$ or $2^{\varepsilon n}$.

Doing better would need the per-copy cost $r\ell|Q|$ to become $\mathrm{polylog}$. That means the $k$
block copies would have to share the source automaton while still remembering $j$. I do not see how to
do that, and I have no proof that it is impossible.

**Open:** is $\mathrm{GapPFDM}_{2^{\varepsilon n}}$, or $2^{n/\mathrm{polylog}\,n}$, NEXP-hard? Is there
an algorithm achieving ratio $2^{o(n)}$ in polynomial time? Polynomial space achieves only
$2^{|V|}/\mathrm{poly}$.

---

## 6. Computational evidence for §5

The code is `code/leanpow.py`, which contains Construction G, the simulator $F'_g$ and the bound Yb, and
`code/check_leanpow.py`. Random presentations come from the four generator modes of §1.3, with
$k\in\{1,..,5\}$, $\ell\le2$ and $L\le2$; $k=3,5$ exercise the void component. Per instance it checks:

* **(T)** $(\dagger)$ on all well-shaped $u\#\mathbf jx$;
* **(Y)** $F'_g$, built from an optimal $\tau(\mathcal P)$-partition, output-simulates $G$ on **all of
  $L_I(G)$**, by exhaustive product exploration over the determinization of $G$. This is the check of
  the malformed-string argument of Lemma 5.3 and Lemma 5.5;
* $|F'_g|\le\mathrm{Yb}$;
* **(L)** (with `exact`) exact $m(G)$ by SAT, and $\tau(\mathcal P^{\otimes k})\le m(G)\le|F'_g|$.

| command (cwd `code/`) | result |
|---|---|
| `python3 check_leanpow.py 11 40 exact 3` | `ALL OK {'exact': 38, 'ok': 40, 'timeout': 2}` (2 exact searches hit the 30 s SAT budget; (T)/(Y) passed on all 40) |
| `python3 check_leanpow.py 12 60 noexact 5` | `ALL OK {'ok': 60}` |
| `python3 check_leanpow.py 13 80 noexact 5` | `ALL OK {'ok': 80}` |
| `python3 gap_scaling.py exact 4` | exact minima, below |
| `python3 check_bin.py` | `thm:B` on $G$: $m(\mathrm{Bin}\,G)=4m(G)+1$ in all 4 cases (21, 53, 109, 33) |
| `python3 gap_scaling.py size` | size versus $k$, below |

**Exact minima** (`out/gap_exact.txt`). YES is one 2-edge, $\ell=L=1$, $\tau=\tau_f=2$. NO is a triangle
plus an isolated address, $\ell=L=2$, $\tau=\tau_f=3$.

| instance | k | $\lvert V(G)\rvert$ | $\tau(\mathcal P^{\otimes k})$ | $m(G)$ | $\lvert F'_g\rvert$ |
|---|---|---|---|---|---|
| YES | 1 | 36 | 2 | 5 | 8 |
| YES | 2 | 102 | 4 | 13 | 23 |
| YES | 3 | 205 | 8 | 27 | 77 |
| YES | 4 | 266 | 16 | 47 | 153 |
| NO | 1 | 260 | 3 | 8 | 18 |
| NO | 2 | 584 | 9 | 27 | 89 |

**Independent implementations by the three referees** (no shared code with `code/`; the logs are in the
named folders):

| folder / command | what it checks | result |
|---|---|---|
| `refute1`: `python3 r1.py 1 60 sim`, `python3 r1.py 3 80 sim` | own $G$, own $F'_g$, product exploration over all of $L_I(G)$, $\lvert F'_g\rvert\le$Yb; trie NFAs with junk $\#$-moves and junk cycles, random cyclic NFAs, $k\le5$ | `ALL OK {'sim-ok': 60}`, `ALL OK {'sim-ok': 80}` |
| `refute1`: `python3 r1.py {21..24} 12 slot` | slot tables, $\tau\in\{2,3\}$, $k\le2$: SAT UNSAT at $\tau(\mathcal P^{\otimes k})-1$ | `ALL OK {'exact-ok': 12}` ×4 |
| `refute2`: `python3 drive.py 2 60 5 noexact`; `drive3.py 21 120 5`; `drive3.py 22 120 4` | $(\dagger)$; Lemma 5.3(c) on random malformed $w\#y$; simulation on all of $L_I(G)$; Yb | ALL OK (60, 120, 120) |
| `refute2`: `drive_exact.py 5 40 4`, `drive_exact.py 6 40 3` | exact $m(G)$ by SAT; $\tau(\mathcal P^{\otimes k})\le m\le\lvert F'_g\rvert\le$Yb | `ALL OK {'exact': 40}` ×2 |
| `refute2`: `python3 drive_mut1.py 2 20 4 noexact`; `python3 drive_mut2.py 2 30 5 noexact` (mutants, re-run by me) | after-states on the last block; comparator without its "greater" branch | first fails `FAIL 5.3c` on instance 0; second fails `FAIL dagger` (k=5) — the checker has teeth. Note that `drive_mut2` with $k\le4$ passes: for $k\in\{3,4\}$ no code exceeds code($k$) at a differing bit, so the greater branch is never used. |
| `refute3`: `python3 r3b.py 6 40 5 noexact`, seeds 5, 7, 21–24 | own $G$ and $F'_g$, cover-style exact SAT encoding (states may be split) | `STATS {'ok': 40}`; 21 exact minima, all within bounds |

Examples from `refute2/out_exact*.txt`: $\tau=2,k=3$ gives $m=27$, the same as `out/gap_exact.txt`;
$\tau=3,k=2$ gives $\tau_k=9$ and $m\in[25,28]$. A further run, `refute2/out_noexact3.txt` ($k\le6$),
timed out with no verdict. I count it as no evidence. In `refute3`, exact minima were feasible only at
$k=1$.

**Parameter arithmetic.** `python3 check_params.py` (cwd `code/`) gives `D>=2 rows 50 fail 0 ... OK`
(`out/params.txt`); see §5.6.

**Size scaling** (`out/size_scaling.txt`). This is a **formula-based count, not measured instances**.
It illustrates the exponent and proves nothing asymptotic. It uses $p=16$, with
$\ell=L=|Q|=p$, $|\Delta|=2p$, $r=4$. The guaranteed $\log_2$-gap of $G$ is $3k-\log_2\mathrm{Yb}$;
that of $F[\mathcal P^{[k,t]}]$ is $2k-1$.

| k | $\lvert V(G)\rvert$ | gap/$\lvert V(G)\rvert$ | $\lvert V(F[\mathcal Q])\rvert$ | gap/$\sqrt{\lvert V(F)\rvert}$ |
|---|---|---|---|---|
| 32 | 48 008 | 0.0009 | 8.0e7 | 0.0070 |
| 64 | 99 208 | 0.0011 | 3.3e8 | 0.0070 |
| 128 | 205 704 | 0.0011 | 1.3e9 | 0.0070 |
| 256 | 426 888 | 0.0011 | 5.5e9 | 0.0069 |

Gap/size is constant for $G$, so the ratio is $2^{\Theta(n)}$ at fixed $p$. Gap/$\sqrt{\text{size}}$ is
constant for $F[\cdot]$. This is the $1$ versus $1/2$ exponent difference.

---

## 7. Totals

* Box identity (D1): 171 instances, all exact (`box_seed6`: `ALL OK {'OK': 60, 'tau2': 35, 'clique<m': 9, 'tau3': 6, 'tau1': 19}`).
* Powers (D2): 80 tables, 2 823 840 subsets (`power_seed2`: `ALL OK {'trials': 40, 'subsets': 1313640, 'strict_c_upper': 1, 'strict_d': 0}`).
* Lean power (N): 180 instances with (T)+(Y) (`leanpow_s13`: `ALL OK {'ok': 80}`), 38 with exact m(G); 4 Bin checks.
* Referees' independent implementations (§6): more than 500 further instances, including 80 exact
  minima of $m(G)$ and 25 independent $F[\mathcal P]$ identities. Two mutants are correctly rejected.
* Parameter arithmetic (§5.6): 50 exact-integer rows, 0 failures.
* No failure anywhere, except the deliberate mutants. One real error was found by a referee, in the
  written proof's parameter choice ($D=1$). It is fixed (§0.1, §5.6).

---

## 8. Hostile self-review

1. **Is Lemma 5.3 really complete?** The worry is a malformed string in $L_I(G)$ that forces an output
   $F'_g$ cannot give.
   * The proof enumerates the $\#$-carrying vertices, and the layering after $\#$.
   * Check (Y) explores **every** information state of $G$ paired with $F'_g$. That covers all of
     $L_I(G)$, not a sample, on 180 instances, including cyclic NFAs with $\#$-moves anywhere and
     $k$ up to 5 with the void component.
   * I consider this solid.
2. **Theorem A and Lemma 4.1 of supplement/union-inapprox-base are inherited, not re-derived by me.** I did re-derive:
   * the PCP input (§3);
   * repetition (§4);
   * the patch (Lemma 2.2);
   * Lemma 7.4.

   I did not re-derive Lemmas 3.2–3.6 (the approx track machine-checked 3.3–3.6 in Lean) or Lemma 4.1
   (computational checks only, in supplement/union-inapprox-base). Theorem N is exactly as strong as Theorem A plus
   Lemma 4.1.
3. **PCP citation.** GOS24 is a 2024 arXiv paper; I read the statements and the definitions, not the
   whole proof. BGHSV05 Thm 2.6 is checked only through a restatement that omits running time. The
   primary citation is the classical scaled-up PCP theorem, which I could not open here. The fact is
   standard, so I regard this as a bibliographic risk only.
4. **Rank and colours.** $r$ is a constant, but an astronomically large one ($2^{qk_0+1}+2$). So the
   colour count of $G$ is a huge constant. Two colours plus two observations remain open, as in
   supplement/union-inapprox-base.
5. **Size bound.** The size bound is a hand count, confirmed by the formula table and by $|V(G)|$ in
   the runs. Polynomial factors in $p$ are irrelevant to the exponent, since $D$ is chosen after them.
6. **Exact SAT encoding.** It is independent of the repository. The symmetry breaking is a fooling set
   pinned to distinct states, which is sound. On the instances with clique < m, the UNSAT calls
   genuinely required search.
7. **The improvement is a simplification, not new technology.** $G$ is the supplement/union-inapprox-base Lemma 5.1
   automaton used directly as the filter. The contribution is noticing that the outer gadget $F[\cdot]$
   is unnecessary, and proving that this is safe on malformed strings (Lemma 5.3/5.5). The
   repository's exact identity is designed for the 3/2 result, where exactness matters, and B\* reused
   it.

   I checked whether anything in the lower bound secretly needs rigidity. It does not: Lemma 5.4 uses
   only $(\dagger)$ and $(\star)$.
8. **Literature.**
   * arXiv searches: `abs:PCP AND abs:NEXP`; `ti:"Local reductions"`; `ti:"projection queries"`;
     `ti:"rectangular PCP"`; `abs:"succinct PCP"`.
   * Semantic Scholar: HTTP 429 on every attempt, with back-off.
   * I found no prior exponential-ratio inapproximability for union-semantics filter minimisation.
   * NFA→DFA-type minimisation hardness (Gramlich–Schnitger, Pitt–Warmuth,
     Chalermsook–Laekhanukit–Nanongkai) concerns explicit samples or NFAs, at NP level.
   * Theorem N is new as far as I can tell. The underlying idea (OR-product powering of a succinct
     fractional-colouring gap) is folklore-flavoured.
9. **The written proof had a real slip** (§5.6, $D=1$), found by a referee and now fixed. The fix
   changes nothing in the construction. A remaining informality: "for large $p$" in the size step hides
   constants $C_r$ that depend on the astronomically large rank $r$. This is harmless for NEXP-hardness,
   because $p$ can be padded, but it makes any concrete instance enormous.
10. **Why no Lean.** The new mathematics (Lemmas 5.3–5.5) is about reached sets of a specific automaton
    family over arbitrary NFAs. A faithful formalisation would need a filter/NFA library that does not
    exist in the repository's Lean setup. The abstract counting core (Lemma 5.4) is a few lines and
    gains little from formalisation. The exhaustive per-instance product exploration, implemented four
    times independently, is the evidence I offer instead.

## 9. Significance

* **For the theory.** Conditional on supplement/union-inapprox-base Theorem A and Lemma 4.1, the exponent of B\* improves
  from $1/2-\varepsilon$ to $1-\varepsilon$: hard at $2^{n^{1-\varepsilon}}$ for each fixed ε, while
  $2^n$ is trivial. Over two observations, B\*₂'s $1/3-\varepsilon$ also becomes $1-\varepsilon$.
  This is an improvement of round 1's exponent; round 1 made the big jump from 3/2 to $2^{n^c}$.
  Still open:
  * ratios $2^{n/\mathrm{polylog}\,n}$ and $2^{\varepsilon n}$;
  * two observations with two colours, or any colour bound below the astronomical constant.
* **For the dependency audit.**
  * D1 and D2, the repository's identity and power lemma, survive an independent re-derivation and
    171 + 80 independent computational checks.
  * The PCP input now has a precise, read citation.
  * The parallel-repetition step has an exact theorem whose hypotheses I checked.
  * The corrections needed in supplement/union-inapprox-base are bibliographic: the BV14 attribution, and preferring the
    classical PCP citation. There is also a wording correction: "1/2 is the limit of the method" should
    be "1/2 is the limit of $F[\cdot]$", as its own Prop P already says.
