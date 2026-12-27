# Union specifications: NEXP-hard to approximate within 2^(n^(1/2−ε)) (the base result)

> **Supports:** theory paper §9.1: Hypothesis H and the base lemmas used by Thm 9.2.
>
> **Read the paper first;** this is the working report behind it, written during the research rounds
> (see [`docs/PROCESS.md`](../../docs/PROCESS.md)). The `refute*/` subfolders hold the checking agents' reports.
>
> **Internal labels used below:** [O2] = [`earlier-notes/open2_approx.md`](earlier-notes/open2_approx.md); [O1] = the alphabet reduction, Thm 6.2; `approx-deps` = [`../union-inapprox/`](../union-inapprox/).

*Original title of the working report:* Approximating the minimum deterministic filter: NEXP-hard within $2^{n^{1/2-\varepsilon}}$, and $1/2$ is the limit of the method

Track **approx**, deepened version. This file replaces an earlier draft, `approx_2exp.md`
(not kept in this folder; superseded, see docs/PROCESS.md). It is self-contained except for:

* two standard external theorems: Fact 2.1, a PCP for NEXP with a polynomial-time verifier, and
  Fact 2.3, parallel repetition;
* the transfer machinery of the earlier report's notes, kept here as `earlier-notes/open2_approx.md`, cited as **[O2]**, together with
  the exact binary-alphabet reduction, cited as **[O1]** (its Theorem B is the theorem on the construction Bin in the theory paper, `papers/theory.pdf`; Lean: `supplement/lean-binary-alphabet/`).

From the repository I use exactly the statements restated in §4.2. I re-read their proofs. I did not
re-derive them, but I re-checked them at filter level with my own code (§8).

---

## 0. Results at a glance

Notation:

* $m(F)=\min(F)$ is the least number of states of a deterministic filter that output-simulates the
  filter $F$.
* $n=|F|$ is the encoding length.
* $\mathrm{GapPFDM}_\rho$ is the promise problem on triples $(F,A,B)$ with $B\ge\rho(|F|)A$: YES if
  $m(F)\le A$, NO if $m(F)\ge B$.
* $\chi$ and $\chi_f$ are the chromatic and fractional chromatic numbers of a hypergraph. A colouring
  is proper if no edge is monochromatic.

| # | Statement | Status |
|---|---|---|
| **A** | For every $b$, distinguishing $\chi\le2$ from $\chi_f\ge b$ is NEXP-hard for NP-circuit-presented hypergraphs of constant rank $r(b)$ | proved, modulo Facts 2.1 and 2.3. Includes the parallel-repetition patch the refuters asked for (Lemma 2.2). The combinatorial core (Lemmas 3.3–3.5, Cor. 3.6, weak duality) is **machine-checked in Lean 4** |
| **B\*** | For **every** $\varepsilon>0$, $\mathrm{GapPFDM}_{\rho}$ with $\rho(n)=2^{n^{1/2-\varepsilon}}$ is NEXP-hard. The hard instances are vertex-single-output. Consequences: (1) no polynomial-time algorithm achieves ratio $2^{n^{1/2-\varepsilon}}$ (unconditional); (2) a polynomial-space one exists iff NEXP = PSPACE; (3) the gap problem is in neither promise-NP nor promise-coNP | proved, modulo A and [O2] |
| **B\*₂** | The same holds for filters with **two observations**, with ratio $2^{n^{1/3-\varepsilon}}$ | proved, modulo B\* and [O1] |
| **C** | Every constant ratio $\rho$ is NEXP-hard | proved, modulo A and [O2] |
| **P** (barrier) | Restricted to filters of the form $F[\mathcal P]$, which the repository's reductions and all of the above use, $\mathrm{GapPFDM}_\rho$ with $\rho(n)\ge2^{\sqrt n}$ is in **P**. So the exponent $1/2$ in B\* is the best possible for this method | proved, elementary |

Compared with the first version, the main change is the exponent. The first version had
$2^{n^{c}}$ for an *unspecified* tiny $c=1/(2d)$, where $d$ was the polynomial degree of the whole
chain from the PCP onwards. Now the exponent is $1/2-\varepsilon$. It does not depend on the PCP and
is tight for the gadget, by Proposition P.

The new ingredient is a cheap power operation (Lemma 5.1) whose filter grows only quadratically in
the number of repetitions $k$. The repository's $(\mathcal P^{\otimes k})^{(t)}$ grows like $k^4$.
Taking $k$ a large polynomial in the source size makes all polynomial overheads negligible.

On the other side, the trivial algorithm "output $2^{|V|}-1$" has ratio $<2^{|V|}\le2^n$. So the
true approximability threshold of $m(F)$ lies between $2^{n^{1/2-o(1)}}$ and $2^{n}$. The ratio
$2^{|V|^{1/2-\varepsilon}}$ is also hard, since $|V|\le n$. Closing the gap requires a filter gadget
that beats Proposition P; see §6.

---

## 1. Definitions

**Definition 1.1 (succinct projection games).** A *succinct game* $\mathcal G$ is given by:

* integers $n_E,n_A,n_B\ge1$;
* finite answer sets $\Sigma_A,\Sigma_B$ with $|\Sigma_A|=M$ and $|\Sigma_B|=m$, both constants;
* Boolean circuits computing, for an *edge* $e\in\mathcal E=\{0,1\}^{n_E}$:
  * its A-question $a(e)\in\{0,1\}^{n_A}$;
  * its B-question $b(e)\in\{0,1\}^{n_B}$;
  * a projection $\pi_e:\Sigma_A\to\Sigma_B$;
* a circuit computing, for an A-question $a$, the set $\mathrm{Acc}(a)\subseteq\Sigma_A$ of
  admissible answers.

Edges are drawn uniformly. The value is
$$\mathrm{val}(\mathcal G)=\max_{f_A,f_B}\Pr_e\bigl[f_A(a(e))\in\mathrm{Acc}(a(e))\wedge\pi_e(f_A(a(e)))=f_B(b(e))\bigr].$$
Multi-edges are allowed: several $e$ may share $(a(e),b(e))$ and have different $\pi_e$.

**Definition 1.2 (NP-circuit-presented hypergraphs).** Such a hypergraph is
$\mathcal H=(n,r,p,C_2,\dots,C_r)$, where $C_s$ is a circuit on $sn+p$ inputs. $H(\mathcal H)$ has
vertex set $\{0,1\}^n$. Its edges are the sets $\{u_1,\dots,u_s\}$ with $2\le s\le r$ and
$u_1,\dots,u_s$ pairwise distinct, such that $C_s(u_1\cdots u_s,w)=1$ for some witness
$w\in\{0,1\}^p$. [O2, Def. 5.1] is the special case in which no circuit reads $w$.

**Weak duality.** For every probability distribution $w$ on the vertices,
$$\chi_f(H)\ \ge\ 1/\max_{I\text{ independent}}w(I).\qquad(\ast)$$
This is machine-checked as `weak_duality`.

---

## 2. Succinct Label Cover with perfect completeness

**Fact 2.1 (PCP for NEXP, polynomial-time verifier).**

*Statement.* Fix $L\in\mathsf{NEXP}$. There are a constant $q$ (w.l.o.g. a power of 2) and a
polynomial-time map from $w$ to polynomial-size circuits
$$Q_1,\dots,Q_q:\{0,1\}^\rho\to\{0,1\}^{\rho'}\qquad\text{and}\qquad D:\{0,1\}^\rho\times\{0,1\}^q\to\{0,1\}$$
with the following property. Write $\pi|_R=(\pi(Q_1(R)),\dots,\pi(Q_q(R)))$.

* If $w\in L$, some proof $\pi$ satisfies $D(R,\pi|_R)=1$ for every $R$.
* If $w\notin L$, then for every $\pi$, at most half of the $R$ satisfy $D(R,\pi|_R)=1$.

*Sources.* This is $\mathsf{NTIME}(T)\subseteq\mathsf{PCP}_{1,1/2}[O(\log T),O(1)]$ with verifier
time $\mathrm{poly}(n,\log T)$. It is the main theorem of Ben-Sasson, Goldreich, Harsha, Sudan and
Vadhan, "Short PCPs verifiable in polylogarithmic time" (CCC 2005); I did not check the theorem
number there, because the publisher site was not reachable. The ALMSS proof also scales to it.
Ben-Sasson and Viola, "Short PCPs with projection queries" (ICALP 2014), give a projection version
directly.

*From verifier to circuits.* Convert the verifier to circuits in the standard way. Make it
non-adaptive by querying the whole decision tree. Pad $q$ to a power of 2 with dummy queries
$Q_j:=Q_1$.

**Lemma 2.2 (clause–variable game with consistency patch).**

*Construction.* Let $\mathcal G_w$ be the following game:

* edges $(R,j)\in\{0,1\}^\rho\times[q]$;
* $a(R,j)=R$ and $b(R,j)=Q_j(R)$;
* $\Sigma_A=\{0,1\}^q$ and $\Sigma_B=\{0,1\}$;
* projection $\pi_{(R,j)}(v)=v_j$;
* admissible answers
$$\mathrm{Acc}(R)=\{v:\ D(R,v)=1\ \text{and}\ v_j=v_{j'}\text{ whenever }Q_j(R)=Q_{j'}(R)\}.$$

*Claims.*

1. $w\in L$ implies $\mathrm{val}=1$.
2. $w\notin L$ implies $\mathrm{val}\le1-\frac1{2q}$.
3. On admissible answers, the acceptance predicate depends only on the question pair $(R,b)$ and
   the answers $(x,y)$.

*Proof.*

1. Let $\pi$ be the proof from Fact 2.1. Then $\pi|_R$ satisfies the consistency condition, so
   $f_A(R)=\pi|_R$, $f_B=\pi$ wins every edge.
2. Fix $f_A,f_B$ and put $\pi:=f_B$. At least half of the $R$ have $D(R,\pi|_R)=0$; take such an
   $R$. If $f_A(R)\notin\mathrm{Acc}(R)$, all $q$ edges at $R$ are lost. Otherwise
   $f_A(R)\ne\pi|_R$, so some coordinate satisfies $f_A(R)_j\ne\pi(Q_j(R))$, and edge $(R,j)$ is
   lost. So the loss is at least $\frac12\cdot\frac1q$. The patch only shrinks $\mathrm{Acc}$, which
   can only lower the value.
3. For admissible $x$, the acceptance condition $x_j=y$ is the same for every $j$ with
   $Q_j(R)=b$.

So $\mathcal G_w$ is an ordinary two-prover one-round game. Its question distribution is the image
of the uniform distribution on edges, and its predicate $V(R,b,x,y)$ is deterministic. $\square$

*Why the patch.* Without it, the same question pair can carry different projections, so the
predicate depends on the verifier's hidden coin $j$. This was the refuters' gap. The patch is
checked by `v3/check_cv_patch.py` (§8).

**Fact 2.3 (parallel repetition).** Raz (SICOMP 1998); Holenstein (ToC 2009). If a game has value
$\le1-\eta$ and answer sets of total size $\le s$, its $k$-fold repetition has value
$\le(1-\eta^3/6000)^{k/\log_2s}\to0$. Value 1 is preserved.

**Corollary 2.4 (succinct Label Cover).**

*Statement.* For every $\delta>0$ there are constants $q,k$ with the following property. The game
$\mathcal G=\mathcal G_w^{\otimes k}$ is a succinct game computable in polynomial time, with
$M=|\Sigma_A|=2^{qk}$ and $m=|\Sigma_B|=2^k$. Moreover $w\in L$ implies $\mathrm{val}=1$, and
$w\notin L$ implies $\mathrm{val}\le\delta$.

*Structure of the repeated game.*

* Edges are $k$-tuples of edges, so they are uniform again.
* The admissible sets are $\mathrm{Acc}=\prod_t\mathrm{Acc}(a_t)$.
* The projections are coordinatewise.

*Fixing the language.* Apply this to a single NEXP-complete $L$, so that $q$ is a fixed constant.

*Edge sampling and value 1.* $q$ and $|\Sigma_B|=2$ are powers of 2, so edges are uniform over
$\{0,1\}^{n_E}$. Hence "value 1" means "every edge is won". $\square$

---

## 3. From games to hypergraphs

Fix a succinct game $\mathcal G$. Identify $\Sigma_B$ with $[m]$, and put $r:=2M+2$.

**Construction 3.1 ($H_{\mathcal G}$).**

*Vertices and blocks.* The vertex set is $V=\{0,1\}^{n_B}\times\{0,1\}^m$. The block of a
B-question $b$ is $Q_b=\{b\}\times\{0,1\}^m$.

*Observations.* For an A-question $a$, let $N(a)=\bigcup\{Q_{b(e)}:a(e)=a\}$. An observation at $a$
is a pair $(e,z)$ with $a(e)=a$.

* It *lies in* a set $X$ if $(b(e),z)\in X$.
* Its *value* at a label $x\in\Sigma_A$ is $z[\pi_e(x)]$.

*Edges.* A set $E$ with $2\le|E|\le r$ is an edge iff there is an $a$ with $E\subseteq N(a)$ such
that every $x\in\mathrm{Acc}(a)$ has two observations at $a$, lying in $E$, with different values
at $x$.

**Lemma 3.2 (succinctness).** $H_{\mathcal G}=H(\mathcal H_{\mathcal G})$ for an
NP-circuit-presented $\mathcal H_{\mathcal G}$ with $n=n_B+m$ and rank $r$, computable in polynomial
time.

*Proof.* The witness consists of:

* $a$;
* an edge $e_t$ for each slot $t$, certifying that $u_t=(b_t,z_t)$ lies in $N(a)$;
* for each $x\in\Sigma_A$, two slot indices and two edges naming the disagreeing observations.

The circuit evaluates a constant number of copies of the circuits of $\mathcal G$. $\square$

**Lemma 3.3 (independence criterion; Lean: `indep_of_criterion`, `criterion_of_indep`).** A set $I$
is independent iff every $a$ with $|I\cap N(a)|\ge2$ has an $x\in\mathrm{Acc}(a)$ at which all
observations at $a$ lying in $I$ agree.

*Proof.*

($\Leftarrow$) Suppose $E\subseteq I$ is an edge via $a$. Then $|I\cap N(a)|\ge2$. The label $x$
given by the criterion is admissible, and every observation in $E$ agrees at $x$. This contradicts
the edge condition at $x$.

($\Rightarrow$) Suppose $a$ violates the criterion: $|I\cap N(a)|\ge2$, and every admissible $x$ has
two disagreeing observations lying in $I$.

* Collect the at most $2M$ vertices in which these observations lie.
* Add two further vertices of $I\cap N(a)$.

This gives a set $W\subseteq I\cap N(a)$ with $2\le|W|\le2M+2=r$, and $W$ is an edge via $a$. This
covers $\mathrm{Acc}(a)=\emptyset$, and multi-edges whose two observations lie in the same vertex.
$\square$

**Lemma 3.4 (completeness; Lean: `dictator_indep`, `chi_le_two`).** If some $f_A,f_B$ win every
edge, then colouring $(b,z)$ with $z[f_B(b)]$ is proper. Hence $\mathrm{val}=1$ implies
$\chi\le2$.

*Proof.* Fix a colour class $I_\beta$ and an $a$ with $|I_\beta\cap N(a)|\ge2$. Put $x=f_A(a)$; it
is admissible. Every observation $(e,z)$ lying in $I_\beta$ has value
$z[\pi_e(x)]=z[f_B(b(e))]=\beta$. Apply Lemma 3.3. $\square$

**Lemma 3.5 (soundness; Lean: `soundness`).**

*Statement.* Let $w(b,z)=\Pr_e[b(e)=b]\,2^{-m}$, let $0<\varepsilon\le1$ with
$\varepsilon2^m\ge4$, and let $K$ be the largest integer with $2^K\le2/\varepsilon$. If some
independent $I$ has $w(I)\ge\varepsilon$, then $\mathrm{val}(\mathcal G)\ge\varepsilon/(2K)$.

*Proof.*

*Blocks.* Write $I_b=\{z:(b,z)\in I\}$. Call $b$ good if $|I_b|\ge\frac\varepsilon2 2^m$; then
$|I_b|\ge2$. By averaging, at least an $\varepsilon/2$ fraction of edges $e$ have a good $b(e)$.

*Agreeing coordinates.* Let $S(b)$ be the set of coordinates on which $I_b$ is constant. The
subcube bound $|I_b|\,2^{|S(b)|}\le2^m$ (Lean: `subcube_card`) gives
$2^{|S(b)|}\le2/\varepsilon$ for good $b$, so $|S(b)|\le K$.

*Strategy for A.* For an $a$ with $|I\cap N(a)|\ge2$, let $f_A(a)=x_a$ be the label from Lemma
3.3. Take a good edge $e$, i.e. one with $b(e)$ good. Then $Q_{b(e)}\subseteq N(a(e))$, so
$x_{a(e)}$ is defined. All $z\in I_{b(e)}$ agree at $\pi_e(x_{a(e)})$, so
$\pi_e(f_A(a(e)))\in S(b(e))$.

*Strategy for B.* Let $f_B(b)$ be a most frequent value of $\pi_e(f_A(a(e)))$ over the good edges
at $b$.

*Count.* These values lie in $S(b)$, so the plurality value covers at least a $1/K$ fraction of the
good edges at $b$. Summing over $b$, at least $\frac\varepsilon2|\mathcal E|/K$ edges are won.
$\square$

**Corollary 3.6 (Lean: `no_heavy_indep`).** If $\varepsilon2^m\ge4$ and
$\mathrm{val}<\varepsilon/(2K)$, then every independent set has $w(I)<\varepsilon$. By $(\ast)$,
$\chi(H_{\mathcal G})\ge\chi_f(H_{\mathcal G})>1/\varepsilon$.

**Theorem A.** For every rational $b\ge1$ there is a constant $r$ such that, given an
NP-circuit-presented hypergraph of rank $\le r$, deciding $\chi\le2$ versus $\chi_f\ge b$ (in
fact, versus "no independent set of $w$-weight $\ge1/b$") is NEXP-hard.

*Proof.* Put $\varepsilon=1/b$ and $\delta=\varepsilon/(4\log_2(2/\varepsilon))$. Take $q,k$ from
Corollary 2.4 with $k$ also so large that $2^{2^k}\ge4/\varepsilon$. The reduction is
$w\mapsto\mathcal H_{\mathcal G_w^{\otimes k}}$, of rank $r=2^{qk+1}+2$.

* YES: Lemma 3.4.
* NO: $\mathrm{val}\le\delta<\varepsilon/(2K)$, because $K\le\log_2(2/\varepsilon)$; apply
  Corollary 3.6. $\square$

**Remark (credit).** The NP analogue, for explicitly given hypergraphs, is known in much stronger
forms:

* 4-uniform hypergraphs: Guruswami–Håstad–Sudan (SICOMP 2002), Holmerin (2002), Khot–Saket
  (arXiv:1308.3247, 1312.2915);
* 3-uniform hypergraphs: Dinur–Regev–Smyth for $\chi$.

The large-rank dictator gadget above is a routine Label-Cover-to-colouring encoding, close to the
GHS/DRS "colourings of the label set". Scaling a PCP-based NP-hardness up to NEXP for succinct
inputs is folklore. **I claim no new technique in Theorem A.** It is a careful, partly
machine-checked write-up of a standard route, supplying exactly the hypothesis of [O2, Thm 7.5].

---

## 4. Transfer to filters

### 4.1 Witnesses in the tableau presentation

**Lemma 4.1 ([O2, Lemma 5.2] with witnesses).** From $\mathcal H=(n,r,p,C_2,\dots,C_r)$ one computes
in polynomial time a slot presentation $\mathcal P_{\mathcal H}$ with $\ell=n$, $r$ answers and
$H(\mathcal P_{\mathcal H})=H(\mathcal H)$. Hence $\tau=\chi$ and $\tau_f=\chi_f$.

*Proof.* As in [O2, Lemma 5.2], with $w$ as extra position bits. A position is
$x=\varsigma\,u_1\cdots u_r\,w\,g$.

*Validity.* $x$ is valid iff $\varsigma$ codes some $s\in[2,r]$, and $g$ is a correct accepting
tableau of $C_s\wedge\mathrm{Distinct}_s$ on input $(u_1..u_s,w)$. This is still a conjunction of
atoms, each reading at most 3 bits.

*Automata.* $N_k$ is the union of local automata. It accepts $v\#x$ iff $x$ is invalid, or $k\le s$
and $v\ne u_k$. So $A(v,x)=[r]$ on void positions, and $A(v,x)=[s]\setminus\{i:u_i=v\}$ otherwise.

*Witness irrelevance.* Which witness carries an edge is irrelevant to the edge set.

*Check.* Checked exhaustively ($r=2$) and on samples ($r=3$) in `v2/check_witness.py`, including
$\tau=\chi$ by brute force. $\square$

### 4.2 What is used from [O2] and [O1]

* **[O2, Thm 3.3] (exact identity).** For every box presentation
  $\mathcal P=(\ell,L,N_1..N_r)$:
  $$m(F[\mathcal P])=\alpha+\tau(\mathcal P)\beta,\qquad\alpha=2^{\ell+1}+1+r,\quad\beta=2^L-1.$$
  $F[\mathcal P]$ is vertex-single-output.
* **[O2, Lemma 3.6] (size).** $|V(F[\mathcal P])|=(\ell+1)+\ell(\ell+1)+L+L(L-1)+2+r+(\ell+1+2L)\sum_k|Q_k|$.
  The number of transitions is $O(\ell^2+L^2+r+(\ell+L)\sum_k(|Q_k|+|\Delta_k|))$.
* **[O2, Lemma 7.4(b)–(d)] (powers).** Take $A^{\otimes k}(u,\mathbf jx)=A(u_j,x)$ for $j<k$ and $[r]$
  for $j\ge k$. Then:
  * $S$ is shareable iff all its projections are shareable;
  * $\tau(\mathcal P^{\otimes k})\le\tau(\mathcal P)^k$;
  * $\tau(\mathcal P^{\otimes k})\ge\tau_f(\mathcal P)^k$.

  These depend only on the answer table, not on the automata.
* **[O2, Lemma 1.4] (consequences).** The consequences of NEXP-hardness of a gap problem: the time
  hierarchy; NEXP $\ne$ NP; NEXP $\subseteq$ coNP $\Rightarrow$ NP = coNP; binary search with
  PFDM-DEC $\in$ NEXP.
* **[O1, Thm B] (alphabet reduction).** $\mathrm{Bin}(G)$ has alphabet $\{a,b\}$ and
  $2(|Y|+1)|V|+2$ vertices. It satisfies $m(\mathrm{Bin}(G))=(|Y|+1)m(G)+1$ and preserves single
  output. Its transitions number $O(|Y||V|+|\tau|)$, by Construction 2.1 there: each transition of
  $G$ gives two transitions.

---

## 5. The cheap power and the exponent $1/2-\varepsilon$

**Lemma 5.1 (cheap power).**

*Construction.* Let $\mathcal P=(\ell,L,N_1..N_r)$ be a box presentation, let $k\ge1$ and $t\ge0$,
and put $\lambda=\mathrm{bitlength}(k-1)$. For each NFA $N=(Q,I,\Delta,\mathit{Fin})$ build $N'$
with the following states:

* a skip chain $s_0,\dots,s_{(k-1)\ell}$ on bits;
* block states $\mathrm{blk}(j,i,q)$ for $j<k$, $1\le i\le\ell$, $q\in Q$. These are entered from
  $s_{j\ell}$ along $\Delta(I,\cdot)$ and simulate $N$ on $u_j$;
* after-states $\mathrm{aft}(j,q)$ for $j<k-1$, entered by a bit from $\mathrm{blk}(j,\ell,q)$, with
  a bit self-loop;
* on $\#$, from $\mathrm{blk}(j,\ell,q)$ (and from $\mathrm{aft}(j,q)$ when $j<k-1$), a move to
  $\mathrm{chk}(j,0,p)$ for $p\in\Delta(q,\#)$;
* check states $\mathrm{chk}(j,d,p)$: a deterministic chain that accepts exactly the $\lambda$ bits
  of $\mathrm{code}(j)$ and then moves to $\mathrm{run}(0,p)$;
* run states $\mathrm{run}(i,q)$ for $0\le i\le L$, **shared by all $j$**, simulating $N$ on $x$;
* a padding chain $\mathrm{pad}(1..t)$, entered from $\mathrm{run}(L,q)$ with $q\in\mathit{Fin}$,
  that reads exactly $t$ bits. The final states are $\mathrm{pad}(t)$, or $\mathrm{run}(L,\mathit{Fin})$
  if $t=0$;
* if $k<2^\lambda$, a separate component for void positions: $\mathrm{vskip}$ loops on bits; on
  $\#$ a comparator checks $\mathbf j\ge\mathrm{code}(k)$ over $\lambda$ bits; then a final
  bit-loop $\mathrm{vacc}$.

*Claims.* Let $\mathcal P^{[k,t]}=(k\ell,\lambda+L+t,N'_1..N'_r)$.

(a) For $|u|=k\ell$, $|\mathbf j|=\lambda$, $|x|=L$, $|y|=t$:
$$u\#\mathbf jxy\in L(N')\iff(j<k\wedge u_j\#x\in L(N))\vee j\ge k.$$
So $A^{[k,t]}(u,\mathbf jxy)=A^{\otimes k}(u,\mathbf jx)$. Hence $\mathcal P^{[k,t]}$ is a box
presentation with the shareable sets of $\mathcal P^{\otimes k}$, and the same $\tau$ and $\tau_f$.

(b) $|Q'|\le(k-1)\ell+1+k\ell|Q|+(k-1)|Q|+k\lambda|Q|+(L+1)|Q|+t+\lambda+2$ and
$|\Delta'|=O(k(\ell+\lambda+1)(|Q|+|\Delta|)+L|\Delta|+t)$.

*Proof of (a).*

($\Leftarrow$) Take an accepting run of $N$ on $u_j\#x$. The corresponding run of $N'$ goes:

1. along the skip chain to $s_{j\ell}$;
2. through the block, reading $u_j$;
3. if $j<k-1$, through $\mathrm{aft}$ over the remaining $(k-1-j)\ell\ge1$ bits;
4. on $\#$, into the check chain on $\mathrm{code}(j)$;
5. through the run states, reading $x$, ending in a final state of $N$;
6. through the padding, reading $y$.

For $j\ge k$, use the void component.

($\Rightarrow$) Consider an accepting run.

* *Void component.* It accepts only if the $\lambda$ bits after $\#$ code a number $\ge k$.
* *Main component, block stage.* The skip chain has no $\#$-move and ends at index $(k-1)\ell$. So
  the run enters a block at some $s_{j\ell}$ with $j\le k-1$, and reads exactly the $\ell$ bits of
  $u_j$ there. It ends in some $q\in\hat\Delta(I,u_j)$.
* *Main component, $\#$ stage.* The only $\#$ in the string is at position $k\ell$. If $j=k-1$, the
  $\#$ is read directly from $\mathrm{blk}(k-1,\ell,q)$. If $j<k-1$, the run waits in
  $\mathrm{aft}(j,q)$, which keeps $q$.
* *Main component, after $\#$.* The check chain forces $\mathbf j=\mathrm{code}(j)$, so $j<k$. The
  run states read $x$ along $\Delta$. Acceptance needs a final $N$-state after $x$, and then exactly
  $t$ further bits.

Hence $u_j\#x\in L(N)$. The answer sets are non-empty because $\mathcal P$ is total.

*Proof of (b).* Count the states listed in the construction. $\square$

The padding sits after $x$ and costs only $t$ states. This is in contrast to [O2, Lemma 3.5], which
multiplies the automaton by $t$. Sharing the run states saves another factor $k$.

**Corollary 5.2 (size).** Let $p:=|\mathcal P|\ge2$, $k\ge2$ and $t=k\ell+\lceil\log_2r\rceil+2$.
Then $F[\mathcal P^{[k,t]}]$ has size, counting vertices plus transitions,
$O(k^2(1+\log k)p^3)$. Moreover $\beta\ge\alpha$ for $\mathcal P^{[k,t]}$.

*Proof.* We have $\ell'=k\ell\le kp$ and $L'=\lambda+L+t=O(kp)$. By Lemma 5.1(b),
$\sum_\kappa(|Q'_\kappa|+|\Delta'_\kappa|)=O(k(1+\lambda)p^2)$, where the $r\cdot t$ term is
$O(kp^2)$. Now apply [O2, Lemma 3.6]. For the last claim,
$2^{L'}-1\ge2^t-1\ge4r2^{k\ell}-1\ge2^{k\ell+1}+1+r$. $\square$

**Theorem B\*.** For every $\varepsilon\in(0,\frac12)$, $\mathrm{GapPFDM}_\rho$ with
$\rho(n)=2^{n^{1/2-\varepsilon}}$ is NEXP-hard, on vertex-single-output filters. Consequences (1)–(3)
of §0 follow, with ratio $2^{n^{1/2-\varepsilon}}$, by [O2, Lemma 1.4]. These are the generic
corollaries of any NEXP-hardness.

*Proof.*

*Source and parameters.* By Theorem A with $b=8$ and Lemma 4.1, it is NEXP-hard to distinguish
$\tau(\mathcal P)\le2$ from $\tau_f(\mathcal P)\ge8$ for box presentations $\mathcal P$ computed in
polynomial time. Dummy gates make $p=|\mathcal P|$ larger than any constant $p_0$. Fix an integer
$D$ with $\varepsilon(2D+5)\ge7/2$. Put $k:=p^D$, $t$ as in Corollary 5.2, and
$\mathcal Q:=\mathcal P^{[k,t]}$. Output $(F[\mathcal Q],A,B)$ with $A=\alpha+2^k\beta$ and
$B=\alpha+8^k\beta$; both have polynomially many bits.

*YES instances.* $\tau(\mathcal Q)\le2^k$, so $m\le A$.

*NO instances.* $\tau(\mathcal Q)\ge\tau_f(\mathcal P)^k\ge8^k$, so $m\ge B$.

*Ratio.* Since $\alpha\le\beta$, $B/A\ge8^k/(2\cdot2^k)=2^{2k-1}\ge2^{k}$.

*Size.* By Corollary 5.2, together with the $O(\log)$ cost of writing names,
$n=|F[\mathcal Q]|\le Cp^{2D+5}$ for large $p$. Here $\log k=D\log p\le p$, and $C$ does not depend
on $p$. Then
$$n^{1/2-\varepsilon}\le C^{1/2}p^{(2D+5)(1/2-\varepsilon)}=C^{1/2}p^{D+5/2-\varepsilon(2D+5)}\le C^{1/2}p^{D-1}\le p^D=k$$
for $p\ge C^{1/2}$. So $B\ge2^{n^{1/2-\varepsilon}}A$. The map runs in polynomial time. $\square$

**Theorem B\*₂ (two observations).** For every $\varepsilon>0$, $\mathrm{GapPFDM}_{2^{n^{1/3-\varepsilon}}}$
is NEXP-hard on single-output filters over a 2-letter alphabet.

*Proof.* Apply [O1, Thm B] to the instances of B\*. Put $M'=|Y|+1$.

* *Thresholds.* $m(\mathrm{Bin})=M'm+1$, so the new thresholds $M'A+1$ and $M'B+1$ have ratio
  $\ge B/(2A)\ge2^{k-1}$.
* *Size.* $|Y(F[\mathcal Q])|\le\ell'+L'+r+4=O(kp)$, so the size is
  $O(|Y|\cdot|V|+|\tau|)=O(k^3(1+\log k)p^4)$.
* *Exponent.* Repeat the computation of B\* with $n\le Cp^{3D+6}$ and $\varepsilon(3D+6)\ge5$.
  $\square$

**Corollary C.** For every constant $\rho$: Theorem A with $b=\lceil2\rho\rceil+1$, Lemma 4.1 and
[O2, Cor. 5.4(1)].

---

## 6. The limit of the method, and what is open

**Proposition P (the $\sqrt n$ barrier of $F[\cdot]$).** Let $\rho(n)\ge2^{\sqrt n}$. Restricted to
instances $(F[\mathcal P],A,B)$, with $\mathcal P$ given, $\mathrm{GapPFDM}_\rho$ is decidable in
polynomial time. The same holds for padded and powered presentations, since these are again of the
form $F[\mathcal P']$.

*Proof.*

*Bounds on $m$.* By [O2, Thm 3.3] and $1\le\tau\le2^\ell$, we have
$\alpha+\beta\le m(F[\mathcal P])\le\alpha+2^\ell\beta<2^\ell(\alpha+\beta)$. Also
$n\ge|V|>\ell^2$, because of the $\ell(\ell+1)$ memory vertices. So $2^\ell<2^{\sqrt n}\le\rho$.

*Algorithm.* Answer NO iff $A<\alpha+\beta$.

* If $A<\alpha+\beta$, the instance cannot be YES.
* If $A\ge\alpha+\beta$, then $B\ge\rho A>2^\ell(\alpha+\beta)>m$, so the instance cannot be NO.

$\square$

So every reduction through $F[\mathcal P]$ is limited to ratios $2^{O(\sqrt n)}$, unconditionally:
otherwise P = NEXP, contradicting the time hierarchy. Theorem B\* attains exponent $1/2-\varepsilon$
for every $\varepsilon$.

*Where the square root comes from.* The cost is the rigidity gadget:

* $\Theta(\ell^2)$ memory vertices $m_{i,b,j}$;
* $\ell$ copies of each NFA.

The gap can be at most $2^\ell$.

*Open.*

* Is ratio $2^{n^{1-\varepsilon}}$, or $2^{\varepsilon n}$, NEXP-hard? This needs a filter in which
  $2^{\Omega(n)}$ table classes are forced with $O(n)$ rigidity cost, and near-linear-size PCPs.
* Binary alphabet: is the gap $1/3$ versus $1/2$ real?
* Two observations *and* two colours at once.
* SSO filters.
* *Upper side.* Polynomial space achieves $2^{|V|}/\mathrm{poly}$ [O2, Prop. 7.2]; nothing better is
  known.

*Deterministic input.* Here nothing beyond ratio $|V|$ can be hard, since $m(F)\le|V|$. The known
bound is $|V|^{1-\epsilon}$ (Saberifar et al., JCSS 2017, via Zuckerman), assuming P $\ne$ NP.

---

## 7. Hostile self-review

1. **Fact 2.1** is cited, not proved. Perfect completeness, $O(1)$ non-adaptive queries and a
   polynomial-time verifier for $\mathsf{NTIME}(2^{\mathrm{poly}})$ are standard (BGHSV'05;
   Ben-Sasson–Viola'14). The theorem number is not checked.
2. **Parallel repetition.** The hidden-randomness gap is closed by the consistency patch (Lemma 2.2,
   item 3). The question distribution is then non-uniform over pairs $(R,b)$, which Raz and
   Holenstein allow. The repeated game is still the uniform image of edge tuples.
3. **Rank.** I use $r=2M+2$, matching the Lean statement. The constant is astronomically large
   ($2^{qk+1}+2$), but it is a constant.
4. **Lemma 5.1 correctness.** The proof uses that only well-shaped strings matter
   ([O2, Def. 2.1]). The loops in $\mathrm{aft}$ and $\mathrm{vskip}$ are harmless, because $F[\cdot]$
   feeds its NFAs addresses of exactly $\ell'$ bits (depth-indexed copies).

   Within the run, what is checked exhaustively (`v2/check_power.py`, 831 cases, 716 240 strings) is
   the answer table $A^{[k,t]}=$ the intended table, on random NFAs with cycles, several initial and
   final states, and $\#$-transitions anywhere. What is checked at filter level, with
   $m(F[\mathcal Q])=\alpha+\tau\beta$ by SAT (both $\le$ and $>$), is:
   * cheap powers of random presentations;
   * cheap powers of slot presentations;
   * $t\in\{0,1\}$.
5. **Size bound.** Corollary 5.2 is $O(\cdot)$ with $p$-dependence $p^3$. The proof of B\* only
   needs *some* fixed polynomial in $p$ times $k^{2+o(1)}$. `v3/check_size.py` confirms:
   * the state bound of Lemma 5.1(b);
   * the exact vertex formula of [O2, Lemma 3.6];
   * $\beta\ge\alpha$;
   * a guaranteed log-gap $\Theta(\sqrt{\text{size}})$ as $k$ grows: $g/\sqrt{\text{size}}$
     increases and levels off at $\approx0.016$–$0.02$.
6. **Encoding length.** $n$ counts bits, and names cost $O(\log)$. This is absorbed because $D$ is
   chosen with slack: the computation above shows $n\le Cp^{2D+5}$ with $\log$ factors included.
7. **Consequences (1)–(3)** are the generic corollaries of NEXP-hardness. They concern **value
   estimation**. For search, the minimal filters here have $2^{n^{\Omega(1)}}$ states, so no
   polynomial-time algorithm can even write one ([O2, Remark 1.5]).
8. **Dependence on [O2]/[O1].** Thm 3.3, Lemma 7.4 and [O1] Thm B are the repository's. My filter
   minimizer (`v2/boxlib.py`, SAT over the determinized filter) is independent of the repository
   code and agrees on every tested instance.
9. **Small-instance evidence cannot reach the asymptotic regime.** Lemma 3.5 is exercised only for
   $\varepsilon\ge1/4$. Its general correctness rests on the proof, which is now machine-checked in
   Lean for all finite games.
10. **Proposition P** is about this family of instances only. It is not a lower bound on what other
    reductions could achieve.

---

## 8. Evidence (all code written from scratch, in this folder)

**Lean 4 + Mathlib** (`lean/LCHyp.lean`; audit file `lean/AuditFull.lean`).

*Command.* From `lean` (Lean toolchain v4.38.0-rc2), run
`lake env lean ../supplement/union-inapprox-base/lean/AuditFull.lean`. It takes about 4 minutes and gives 0 errors and
no `sorry`. Every theorem depends only on `[propext, Classical.choice, Quot.sound]`; the filtered
output is in `lean/rerun_filtered.txt`.

*Theorems.*

* `indep_of_criterion`, `criterion_of_indep` (Lemma 3.3, with $r\ge2|\Sigma_A|+2$);
* `dictator_indep`, `chi_le_two` (3.4);
* `subcube_card`;
* `soundness` (3.5, plurality form: $\frac\varepsilon2|E|\le K\cdot\mathrm{won}$);
* `no_heavy_indep` (3.6);
* `weak_duality` ($\ast$).

*Non-vacuity.* A non-vacuity example is included.

*Scope.* Games are arbitrary finite types: multi-edges, empty $\mathrm{Acc}$. They are not limited
to small instances.

**Python** (python-sat, numpy):

| command | checks | result |
|---|---|---|
| `python3 check_lc_hypergraph.py 1 60` / `2 60` | Lemmas 3.3–3.6 on 120 random games (enumeration, SAT, RC2) | ALL CHECKS PASSED (`run_seed1.txt`, `run_seed2.txt`) |
| refuters' `refute1/`, `refute2/`, `refute3/` | independent re-checks of 3.3–3.5 | no counterexample |
| `cd v3; python3 check_cv_patch.py 1 400` / `2 400` | Lemma 2.2 patch: $\mathrm{val}'=1\iff s=1$, $\mathrm{val}'\le\mathrm{val}$, $\mathrm{val}'\le1-(1-s)/q$, predicate depends only on $(R,b,x,y)$; exact over all strategies | `ALL OK {'trials': 400, 's1': 260, 'collide': 2012, 'strict': 43}`, `ALL OK {'trials': 400, 's1': 235, 'collide': 2074, 'strict': 62}` |
| `cd v2; python3 check_power.py 1 40` / `2 40` | Lemma 5.1(a), exhaustive tables | `ALL OK {'cases': 423, 'strings': 336924}`, `ALL OK {'cases': 408, 'strings': 379316}` |
| `cd v2; python3 check_witness.py ...` | Lemma 4.1 with witnesses ($r=2$ exhaustive, including $\tau=\chi$; $r=3$ sampled) | ALL OK (`wit_r2.txt`, `wit_r3.txt`) |
| `cd v2; python3 check_filter.py rand ...` / `pow ...` | $m(F[\mathcal P])=\alpha+\tau\beta$ by SAT at $m$ and UNSAT at $m-1$; random and cheap-power presentations | all trials OK (`filt_rand7.txt`, `filt_pow3.txt`) |
| `cd v2; python3 check_slot.py`, `check_pow_slot.py NAME t` | same, on slot presentations where $\tau$ exceeds the clique bound, and their cheap powers | ALL OK (`slot.txt`, `pow_slot.txt`, $m$ up to 98) |
| `cd v3; python3 check_size.py` | Lemma 5.1(b), the exact formula of [O2, Lemma 3.6], $\beta\ge\alpha$, $\ell'^2<|V|$, and gap versus $\sqrt{\text{size}}$ for $k\le16$ | `ALL OK` (`size.txt`) |

`v2/size_table.txt` adds $k=32$: size $1.5\cdot10^7$, $g/\sqrt{\text{size}}=0.0162$.

---

## 9. Prior work and searches

*arXiv API.* The earlier rounds searched: succinct AND chromatic / inapproximability / NEXP; succinct
"label cover"; "NEXP-hard to approximate"; "covering CSP". This round searched (`v3/arxiv_search.txt`):
`ti:DFA AND abs:approximation`, `abs:"combinatorial filters"`, `abs:"minimal DFA" AND NFA AND hard`,
`abs:succinct AND abs:inapproximability`.

*Semantic Scholar and dblp* were not usable: HTTP 429 and a bot wall.

*Related work found or known.*

* Pitt–Warmuth (JACM 1993) and Chalermsook–Laekhanukit–Nanongkai (arXiv:1408.0828): the minimum
  DFA consistent with *explicit* samples is NP-hard to approximate within polynomial factors.
* Gramlich–Schnitger (JCSS 2007): NFA minimization.
* Saberifar et al. (JCSS 2017): filter reduction with deterministic input.
* The combinatorial-filter papers 2002.07153, 1703.00812, 2011.03471, 2107.07111, 2209.04567 and
  2309.06664: exact algorithms and complexity, with no NEXP-level inapproximability.

None of these gives exponential-ratio hardness for nondeterministic (union-semantics) inputs, or a
NEXP-level gap. I found no statement of Theorem A for succinct hypergraphs, but I expect it to be
folklore.

---

## 10. Honest significance

*For automata and complexity theory.*

* This answers the paper's first open question ("ratio $\ge3/2$, or $2^{n^c}$?") with an explicit
  exponent: hard at $2^{n^{1/2-\varepsilon}}$, trivial at $2^{n}$.
* It shows that $1/2$ is exactly the limit of the $F[\mathcal P]$ technique (Proposition P), so
  further progress needs a new gadget, not more PCP machinery.
* The tools are standard: a scaled-up PCP, parallel repetition, a dictator gadget, and the
  repository's exact transfer. The genuinely new technical content is:
  * the cheap power, which makes the exponent PCP-independent;
  * the barrier;
  * a machine-checked combinatorial core.

*For robotics.*

* No polynomial-time method can certify the size of a minimal deterministic estimator to within
  $2^{n^{1/2-\varepsilon}}$ on all nondeterministic sensor models. Even polynomial space would need
  NEXP = PSPACE.
* The hard instances are artificial: NFA tableaux with probe and re-check symbols, and huge constant
  rank. So this is a worst-case guarantee and says nothing about typical robot models.
* For deterministic models, the problem is in NP and the ratio is at most $|V|$.

It supports using exact exponential solvers on small models, and structure-specific algorithms (SSO,
deterministic input) at scale. It does not, by itself, give a practical algorithm.
