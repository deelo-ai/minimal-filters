> **About this file.** These are notes that accompanied the earlier report of this project (`pfdm.tex`, not
> included in this repository). They are kept because `../README.md` cites them as **[O2]** (Lemmas 3.6, 4.3,
> 4.4, 5.2, Corollary 5.4, Proposition 7.2) and nothing else in the repository re-derives those statements.
> References below to `paper/pfdm.tex` are to that earlier report; `open1_binary.md` Theorem B is the theorem on
> the construction Bin in the theory paper (`papers/theory.pdf`).
> The script `code/verify/open2_check.py` named below is now `supplement/lib/open2_check.py`; the labels of
> `pfdm.tex` are mapped to the theory paper in `supplement/INDEX.md` ("Labels of the earlier report").

# Open Problem 2: approximating the minimum deterministic simulator

**Question** (open problem 2 of `paper/pfdm.tex`, §8). Let $m(F)$ be the least number of states of a
deterministic filter that output-simulates a given filter $F$. Is $m(F)$ hard to approximate within a
constant factor, or within $2^{\mathrm{poly}}$? The paper's reduction (Theorem `thm:red`) separates YES
from NO instances by a single state, so it says nothing about approximation (paper, remark at the
end of §4.5). The open problem suggests encoding a chromatic number, and notes the obstacle: in the
existing reductions the rigid part of the filter dominates the budget.

**Answer.** Approximating $m(F)$ within any constant factor below $3/2$ is NEXP-hard, and the hardness
is *transferable*. We give an exact, approximation-preserving encoding of the chromatic number of
succinctly presented hypergraphs into $m(\cdot)$, in which the colour-dependent part of the minimum is
exponentially larger than the rigid part (Theorem 2 with padding, Lemma 3.5). Precisely:

> **Theorem 1 (constant-factor inapproximability; Theorem 4.7).** For every constant $\rho<3/2$:
> 1. **unconditionally**, no deterministic polynomial-time algorithm approximates $m(F)$ within
>    the factor $\rho$; there is even a $\delta>0$ such that no deterministic algorithm with running
>    time $2^{O(n^\delta)}$ does;
> 2. a polynomial-**space** algorithm approximating $m(F)$ within $\rho$ exists **iff**
>    $\mathsf{NEXP}=\mathsf{PSPACE}$;
> 3. the gap problem "$m(F)\le a$ or $m(F)\ge b$" with $b\ge\rho a$ is NEXP-hard, and it is neither in
>    promise-NP nor in promise-coNP.
>
> The hard instances are single-output filters, and the ratio can be pushed to
> $3/2-2^{-n^{\delta'}}$ for some $\delta'>0$ ($n$ = input length).

> **Theorem 2 (exact encoding; Theorem 3.3).** For every *box presentation*
> $\mathcal P=(\ell,L,N_1,\dots,N_r)$ (Definition 2.1; $N_k$ are NFAs) there is a filter
> $F[\mathcal P]$, computable in polynomial time, with
> $$m(F[\mathcal P])\;=\;\bigl(2^{\ell+1}+1+r\bigr)\;+\;\tau(\mathcal P)\cdot\bigl(2^{L}-1\bigr),$$
> where $\tau(\mathcal P)$ is a covering number of $\mathcal P$. For *slot presentations* of a
> hypergraph $H$, $\tau=\chi(H)$ (Lemma 4.3).

> **Theorem 3 (transfer; Theorem 5.3).** Every circuit-presented hypergraph $\mathcal H$ (vertices
> $\{0,1\}^n$, edges of size at most $r$, given by circuits) is mapped in polynomial time to a
> filter $F$ with $m(F)=\alpha+\chi(H(\mathcal H))\,\beta$, where $\alpha,\beta$ are explicit and
> $\beta/\alpha$ can be made as large as desired. So every NEXP-hardness result for approximating the
> chromatic number of succinct graphs or hypergraphs within a constant $\rho$ transfers to $m(\cdot)$
> with every ratio below $\rho$ (Corollary 5.4).

> **Theorem 4 (deterministic input; Corollary 6.2).** For every $\varepsilon>0$, unless
> $\mathsf P=\mathsf{NP}$, no polynomial-time algorithm approximates $m(F)$ within $|V|^{1-\varepsilon}$,
> already for **deterministic** input filters $F=(V,\dots)$. (Via $m(D_G)=\chi(G)+3$ and Zuckerman's
> theorem; the underlying reduction is classical, see Remark 6.3.)

> **Theorem 5 (conditional exponential gap; Theorem 7.5).** If it is NEXP-hard to distinguish
> circuit-presented hypergraphs with $\chi\le a$ from those with fractional chromatic number
> $\chi_f\ge b$ (constants: an integer $a\ge1$ and a rational $b>a$; bounded edge size), then there is
> $c>0$ such that the gap
> problem with ratio $2^{n^c}$ is NEXP-hard; in particular no polynomial-time algorithm approximates
> $m(F)$ within $2^{n^{c'}}$ for any $c'<c$.

> **Upper bounds and limits (§7).** Polynomial time achieves the ratio $2^{|V|}-1$ and polynomial
> space the ratio $\max\bigl(1,(2^{|V|}-1)/(p(n)+1)\bigr)$ for every polynomial $p$ (Propositions 7.1,
> 7.2). The fooling-set
> bound of $F[\mathcal P]$ equals $\alpha+\omega_2(\mathcal P)\beta$ exactly (Proposition 7.3), so on the
> NO instances of Theorem 1 it is too small by a factor approaching $3/2$, and in general by an
> unbounded factor. The
> threshold $\tau=1$ is decidable in PSPACE (Proposition 7.6). So box encodings of sources of the
> form "$\tau\le K$ versus $\tau\ge K+1$" give ratios below $3/2$ only, unless
> $\mathsf{NEXP}=\mathsf{PSPACE}$. Larger ratios need sources with a genuine gap. Powers of
> presentations amplify a gap exponentially only if the NO instances have fractional parameter
> $\tau_f>a$: if $\tau_f\le a$ on the NO instances, the $k$-th power certifies a ratio of at most
> $1+k\ell\ln2$ over the YES bound $a^k$ (Lemma 7.4, Remark 7.7).

All five theorems, and every lemma below, are proved in full in this document (Theorem 5 as the
conditional statement it is). Used without proof are only: results of the paper (Fact `fact:py`,
which is Papadimitriou–Yannakakis, Lemma `lem:source`, Theorem `thm:nexp`, Proposition
`prop:pspace-upper`, Lemmas `lem:det`, `lem:incomp` and Corollary `cor:clique`); the deterministic
and nondeterministic time hierarchy theorems; LP duality; Zuckerman's theorem (for Theorem 4 only);
Lovász's greedy set-cover bound (for the Claim in Remark 7.7 only); and, for Remark 4.8 only,
Theorem B of `proofs/open1_binary.md`. What is *not* proved is listed in
§9: the hypothesis of Theorem 5 is not proved, and no ratio of $3/2$ or more is claimed
unconditionally.

All constructions were implemented from this text and checked with the lab's exact solvers
(script `code/verify/open2_check.py`, §8).

---

## 0. Conventions

We use the definitions of the paper (§2) verbatim: filters $F=(V,V_0,Y,\tau,C,c)$ with union
semantics, $V_F(s)$, $L_I(F)$, $C(F,s)$, output simulation, $\Det(F)$, and, for a deterministic $F'$,
the partial map $\delta'$ with property

$$(\star)\qquad \delta'(s)=\delta'(t)\ \text{and}\ sw,tw\ \text{defined}\ \Longrightarrow\ \delta'(sw)=\delta'(tw).$$

We use the paper's incompatibility lemma (`lem:incomp`), its fooling-set corollary (`cor:clique`),
and the fact that for a deterministic $F'$ simulating $F$ and every $s\in L_I(F)$,
$\emptyset\ne c'(\delta'(s))\subseteq C(F,s)$. $n=|F|$ denotes the length of the standard encoding of
$F$, so $|V|\le n$. The transition function $\tau$ of a filter never appears explicitly below;
from §2 on, $\tau(\mathcal P)$ always denotes the covering number of a presentation.

$m(F)$ is the minimum number of states of a deterministic filter that output-simulates $F$. A
deterministic filter has exactly one initial state, so $m(F)\ge1$; by `lem:det`,
$m(F)\le\max(1,|\Det(F)|)\le 2^{|V|}-1$ when $V\ne\emptyset$.

Bits are $0,1$; $\{0,1\}^{\le j}$ is the set of bit strings of length at most $j$ (it has
$2^{j+1}-1$ elements); $p_i$ is the $i$-th bit of $p$; $[r]=\{1,\dots,r\}$. For an NFA
$N=(Q,I,\Delta,\mathit{Fin})$ (no $\varepsilon$-moves), $\hat\Delta(X,w)$ is the set of states reachable
from $X$ by reading $w$.

---

## 1. What "approximation" means here

$m(F)$ can be exponential in $n$, and on the hard instances below it is $2^{n^{\Omega(1)}}$. So an
algorithm cannot write down a minimizer in polynomial time; the natural polynomial-time notion is
**value approximation**, which is the weakest notion, so hardness results for it are the strongest.

**Definition 1.1 (approximation algorithms).** Let $\rho:\mathbb N\to[1,\infty)$.
* A *$\rho$-approximation algorithm* (for $m$) outputs on input $F$ a positive integer $A(F)$, in
  binary, with $m(F)\le A(F)\le\rho(n)\,m(F)$.
* A *search $\rho$-approximation algorithm* outputs a deterministic filter $F'$ that
  output-simulates $F$ and has at most $\rho(n)\,m(F)$ states. In a space-bounded model the output is
  written on a write-only tape, in an encoding that lists the states explicitly.

*Remark (conventions).* Definition 1.1 uses over-estimates, $m\le A\le\rho m$. Under-estimates,
$A\le m\le\rho A$, give an equivalent notion whenever $\rho(n)$ is rational and computable in
polynomial time. From an under-estimate $A$ output $\lfloor\rho A\rfloor$: since $m$ is an integer and
$m\le\rho A$, we get $m\le\lfloor\rho A\rfloor\le\rho A\le\rho m$. From an over-estimate $A$ output
$\lceil A/\rho\rceil$: since $A/\rho\le m$ and $m$ is an integer, $\lceil A/\rho\rceil\le m$, and
$\rho\lceil A/\rho\rceil\ge A\ge m$. All results below are stated for over-estimates.

**Definition 1.2 (gap problem).** For $\rho:\mathbb N\to[1,\infty)$ (a constant, or a function of
$n=|F|$), $\mathrm{GapPFDM}_\rho$ is the promise problem whose instances are triples $(F,a,b)$ of a
filter and two positive integers in binary with $b\ge\rho(|F|)\,a$; the YES instances are those with
$m(F)\le a$, the NO instances those with $m(F)\ge b$. An algorithm *decides* it if it accepts all YES
and rejects all NO instances. It is *NEXP-hard* if every $L\in\mathsf{NEXP}$ has a polynomial-time
$f$ with $x\in L\Rightarrow f(x)\in\mathrm{YES}$ and $x\notin L\Rightarrow f(x)\in\mathrm{NO}$.

**Lemma 1.3.** If $A$ is a $\rho'$-approximation algorithm with $\rho'(n)<\rho(n)$ for all $n$, then
"accept $(F,a,b)$ iff $A(F)<b$" decides $\mathrm{GapPFDM}_\rho$, with the time and space of $A$ plus a
polynomial.

*Proof.* Let $n=|F|$. YES: $A(F)\le\rho'(n)m(F)\le\rho'(n)a<\rho(n)a\le b$. NO: $A(F)\ge m(F)\ge b$.
The comparison of two binary numbers is polynomial. $\square$

**Lemma 1.4 (consequences of NEXP-hardness).** Suppose $\mathrm{GapPFDM}_\rho$ is NEXP-hard, and let
$\rho'(n)<\rho(n)$ for all $n$.
1. No deterministic polynomial-time $\rho'$-approximation algorithm exists.
2. There is $\delta>0$ such that no deterministic $\rho'$-approximation algorithm runs in time
   $2^{O(n^\delta)}$.
3. A polynomial-space $\rho'$-approximation algorithm exists iff $\mathsf{NEXP}=\mathsf{PSPACE}$; and if
   $\mathsf{NEXP}=\mathsf{PSPACE}$ then $m(F)$ is even computable exactly in polynomial space.
4. $\mathrm{GapPFDM}_\rho$ is neither in promise-NP nor in promise-coNP (this part does not use
   $\rho'$).

*Proof.* (1) By Lemma 1.3 the gap problem would be decidable in polynomial time; composing with the
reduction from a NEXP-complete language (e.g. Succinct 3-Colouring, Fact `fact:py`) would give
$\mathsf{NEXP}\subseteq\mathsf P$, hence $\mathsf{EXP}\subseteq\mathsf P$, contradicting the
deterministic time hierarchy theorem.

(2) By the time hierarchy theorem there is $L^*\in\mathrm{DTIME}(2^n)\setminus\mathrm{DTIME}(2^{n/2})$;
$L^*\in\mathsf{NEXP}$. Let $f$ reduce $L^*$ to the gap problem in time $\le n^{c}$ ($n\ge2$), so
$|f(x)|\le n^c$. Put $\delta=1/(2c)$. If a $\rho'$-approximation algorithm ran in time
$O(2^{C'N^\delta})$ on inputs of length $N$, for a constant $C'$, then Lemma 1.3 would decide $L^*$ in
time $n^c+O(2^{C'n^{c\delta}})+\mathrm{poly}(n)=O(2^{C'\sqrt n}+n^{c'})$ for a constant $c'$, which is
$O(2^{n/2})$; a contradiction.

(3) "Only if": the gap problem is then in PSPACE, and the reduction gives
$\mathsf{NEXP}\subseteq\mathsf{PSPACE}$; $\mathsf{PSPACE}\subseteq\mathsf{NEXP}$ always. "If": the
decision problem "$m(F)\le k$" is in NEXP (paper, Theorem `thm:nexp`), hence in PSPACE; binary search
over $k\in[1,2^{|V|}]$ ($|V|+1$ bits) computes $m(F)$ exactly in polynomial space.

(4) As in the paper's proof of Theorem `thm:main`(b): membership in promise-NP gives
$\mathsf{NEXP}\subseteq\mathsf{NP}$, contradicting the nondeterministic time hierarchy theorem;
membership in promise-coNP gives $\mathsf{NEXP}\subseteq\mathsf{coNP}$, hence $\mathsf{NP}=\mathsf{coNP}$ and
$\mathsf{NEXP}\subseteq\mathsf{NP}$, again a contradiction. (Composing a promise decider with a
reduction from a language yields a decider for the language.) $\square$

**Remark 1.5 (search versus value).** (i) A search algorithm writes at least $m(F)$ states. On the
instances of §4, $m(F)\ge 2^{L}\ge 2^{n^{\Omega(1)}}$, so no polynomial-time search algorithm exists
there, whatever its ratio. (ii) A polynomial-space search $\rho$-approximation algorithm yields a
polynomial-space value $\rho$-approximation algorithm: run it and count the states it writes, with a
counter of $\log_2(\rho(n)\,2^{|V|})$ bits, which is polynomial whenever $\rho(n)\le2^{\mathrm{poly}(n)}$.
Hence all lower bounds below hold for search approximation as well.

---

## 2. Box presentations

**Definition 2.1.** A *box presentation* is a tuple $\mathcal P=(\ell,L,N_1,\dots,N_r)$ of integers
$\ell,L,r\ge1$ and NFAs $N_k=(Q_k,I_k,\Delta_k,\mathit{Fin}_k)$ over $\{0,1,\#\}$ without
$\varepsilon$-moves such that, for all *addresses* $u\in U:=\{0,1\}^\ell$ and *positions*
$x\in X:=\{0,1\}^L$, the *answer set*
$$A(u,x):=\{k\in[r]:\ u\#x\in L(N_k)\}$$
is non-empty (*totality*). Only strings of the form $u\#x$ matter; what the $N_k$ do on other strings
is irrelevant. The size of $\mathcal P$ is $\ell+L+r+\sum_k(|Q_k|+|\Delta_k|)$.

* $S\subseteq U$ is *shareable* if $\bigcap_{u\in S}A(u,x)\ne\emptyset$ for every $x\in X$ (the empty
  intersection is $[r]$).
* $\tau(\mathcal P)$ is the least number of shareable sets covering $U$.
* $\tau_f(\mathcal P)$ is the optimum of the linear program
  $\min\sum_S y_S$ subject to $y\ge0$ on shareable sets and $\sum_{S\ni u}y_S\ge1$ for all $u\in U$.
* $\omega_2(\mathcal P)$ is the largest size of a set $W\subseteq U$ no two distinct elements of which
  form a shareable pair, i.e. the clique number of the *conflict graph* on $U$ in which $u\sim v$ iff
  $A(u,x)\cap A(v,x)=\emptyset$ for some $x$.

Read $A(u,\cdot)$ as a "box" $\prod_xA(u,x)$ of admissible answer tables; a set is shareable iff
one table lies in all its boxes, and $\tau$ is the least number of tables that serve every address.

**Lemma 2.2.** (a) Subsets of shareable sets are shareable, and singletons are shareable. Hence
$\tau(\mathcal P)$ is the least size of a *partition* of $U$ into shareable sets, and
$1\le\tau\le2^\ell$. (b) $\omega_2\le\tau_f\le\tau$. (c) $\tau_f=\max\{\sum_uw_u:\ w\ge0,\
\sum_{u\in S}w_u\le1$ for every shareable $S\}$.

*Proof.* (a) Intersecting fewer sets gives a larger set; $\{u\}$ is shareable by totality; from a
cover, delete repeated elements. (b) An integral cover is a fractional one. If $W$ is as in the
definition, every shareable $S$ meets $W$ in at most one element; $w=\mathbf 1_W$ is then feasible
for the program in (c), and weak duality gives $|W|\le\tau_f$. (c) LP duality for a finite
feasible bounded program. $\square$

---

## 3. The filter $F[\mathcal P]$ and the exact identity

The construction keeps the rigid address trie of the paper's main reduction (§4) but replaces the
three fixed class tries by *answer-table tries* whose number is chosen by the minimizer. Two new
ingredients make the count exact: probes $\sigma_i$ on every node after $\#$ (rigidity of each table
trie), and a *re-check symbol* $!$ that returns from any node $u\#q$ to the configuration after
$u\#$. With $!$, the strings $u\#q$ and $v\#q$ must already be separated whenever $u,v$ cannot share
a table, for **every** $q$; so each table costs a whole trie of $2^L-1$ states.

**Construction 3.1.** Let $\mathcal P=(\ell,L,N_1,\dots,N_r)$ be a box presentation and
$s_{\max}=\max(\ell,L-1,1)$.
* *Observations:* $Y=\{0,1,\#,!\}\cup\{\sigma_1,\dots,\sigma_{s_{\max}}\}\cup\{\$_1,\dots,\$_r\}$.
* *Colours:* $C=\{d_0,\dots,d_\ell\}\cup\{e_0,\dots,e_{L-1}\}\cup\{\beta_0,\beta_1\}\cup\{a_1,\dots,a_r\}$.
* *Vertices*, each with exactly one colour:

| vertex | range | colour | role |
|---|---|---|---|
| $t_j$ | $0\le j\le\ell$ | $d_j$ | skeleton of the address trie |
| $m_{i,b,j}$ | $1\le i\le j\le\ell$, $b\in\{0,1\}$ | $d_j$ | memory "address bit $i$ is $b$" |
| $\nu^k_{\pi,j}$ | $k\in[r]$, $\pi\in Q_k$, $0\le j\le\ell$ | $d_j$ | copy of $N_k$ reading the address |
| $w_j$ | $0\le j\le L-1$ | $e_j$ | skeleton of the table trie |
| $n_{i,b,j}$ | $1\le i\le j\le L-1$, $b\in\{0,1\}$ | $e_j$ | memory "position bit $i$ is $b$" |
| $\mu^k_{\pi,j}$ | $k\in[r]$, $\pi\in Q_k$, $0\le j\le L-1$ | $e_j$ | *active* copy of $N_k$ reading the position |
| $\zeta^k_{\pi,j}$ | $k\in[r]$, $\pi\in Q_k$, $0\le j\le L-1$ | $e_j$ | *frozen* copy: remembers the state after $u\#$ |
| $o_0,o_1$ | | $\beta_0,\beta_1$ | bit sinks |
| $h_1,\dots,h_r$ | | $a_1,\dots,a_r$ | answer sinks |

* *Initial vertices:* $V_0=\{t_0\}\cup\{\nu^k_{\pi,0}:k\in[r],\ \pi\in I_k\}$.
* *Transitions* ($b,b'$ range over bits; there are no others):
  1. (T1) $t_j\xrightarrow{b}t_{j+1}$ and $t_j\xrightarrow{b}m_{j+1,b,j+1}$ for $j<\ell$;
     $t_0\xrightarrow{\$_k}h_k$; $t_\ell\xrightarrow{\#}w_0$.
  2. (T2) $m_{i,b,j}\xrightarrow{b'}m_{i,b,j+1}$ for $j<\ell$; $m_{i,b,j}\xrightarrow{\sigma_i}o_b$.
  3. (T3) $\nu^k_{\pi,j}\xrightarrow{b}\nu^k_{\pi',j+1}$ for $\pi'\in\Delta_k(\pi,b)$, $j<\ell$;
     $\nu^k_{\pi,\ell}\xrightarrow{\#}\mu^k_{\pi',0}$ and $\nu^k_{\pi,\ell}\xrightarrow{\#}\zeta^k_{\pi',0}$ for
     $\pi'\in\Delta_k(\pi,\#)$.
  4. (T4) $w_j\xrightarrow{b}w_{j+1}$ and $w_j\xrightarrow{b}n_{j+1,b,j+1}$ for $j<L-1$;
     $w_j\xrightarrow{!}w_0$.
  5. (T5) $n_{i,b,j}\xrightarrow{b'}n_{i,b,j+1}$ for $j<L-1$; $n_{i,b,j}\xrightarrow{\sigma_i}o_b$.
  6. (T6) $\mu^k_{\pi,j}\xrightarrow{b}\mu^k_{\pi',j+1}$ for $\pi'\in\Delta_k(\pi,b)$, $j<L-1$;
     $\mu^k_{\pi,L-1}\xrightarrow{b}h_k$ iff $\Delta_k(\pi,b)\cap\mathit{Fin}_k\ne\emptyset$.
  7. (T7) $\zeta^k_{\pi,j}\xrightarrow{b}\zeta^k_{\pi,j+1}$ for $j<L-1$;
     $\zeta^k_{\pi,j}\xrightarrow{!}\zeta^k_{\pi,0}$ and $\zeta^k_{\pi,j}\xrightarrow{!}\mu^k_{\pi,0}$.

Let $R:=(\{0,1\}^{\le L-1}\,!)^*$ ("re-check prefixes"; $\varepsilon\in R$).

**Lemma 3.2 (reached sets and output table).** Write $V(s)$ for $V_{F[\mathcal P]}(s)$. For
$u\in\{0,1\}^\ell$, $\varrho\in R$, $x\in\{0,1\}^L$, for $p\in\{0,1\}^{j}$ with $0\le j\le\ell$ in
(R1), (R2), and for $q\in\{0,1\}^{j}$ with $0\le j\le L-1$ in (R3), (R4):

* (R1) $V(p)=\{t_j\}\cup\{m_{i,p_i,j}:1\le i\le j\}\cup\{\nu^k_{\pi,j}:k\in[r],\ \pi\in\hat\Delta_k(I_k,p)\}$;
* (R2) $V(p\sigma_i)=\{o_{p_i}\}$ for $1\le i\le|p|$, and $V(\$_k)=\{h_k\}$;
* (R3) $V(u\#\varrho q)=\{w_j\}\cup\{n_{i,q_i,j}:1\le i\le j\}\cup\{\mu^k_{\pi,j}:\pi\in\hat\Delta_k(I_k,u\#q)\}\cup\{\zeta^k_{\pi,j}:\pi\in\hat\Delta_k(I_k,u\#)\}$;
* (R4) $V(u\#\varrho q\sigma_i)=\{o_{q_i}\}$ for $1\le i\le|q|$;
* (R5) $V(u\#\varrho x)=\{h_k:\ k\in A(u,x)\}$;
* (R6) every other string crashes.

Consequently $L_I(F[\mathcal P])$ is the disjoint union of the following sets, with the outputs shown:

| | strings | range | $C(F[\mathcal P],s)$ |
|---|---|---|---|
| S1 | $p$ | $\lvert p\rvert\le\ell$ | $\{d_{\lvert p\rvert}\}$ |
| S2 | $p\sigma_i$ | $1\le i\le\lvert p\rvert\le\ell$ | $\{\beta_{p_i}\}$ |
| S3 | $\$_k$ | $k\in[r]$ | $\{a_k\}$ |
| S4 | $u\#\varrho q$ | $\varrho\in R$, $\lvert q\rvert\le L-1$ | $\{e_{\lvert q\rvert}\}$ |
| S5 | $u\#\varrho q\sigma_i$ | $1\le i\le\lvert q\rvert\le L-1$ | $\{\beta_{q_i}\}$ |
| S6 | $u\#\varrho x$ | $\lvert x\rvert=L$ | $\{a_k:k\in A(u,x)\}$ |

*Proof.* (R1) by induction on $j$, from $V_0$: reading $b$ from $V(p)$ ($|p|<\ell$) gives
$t_{j+1},m_{j+1,b,j+1}$ (T1), $m_{i,p_i,j+1}$ (T2) and the $\nu$-successors (T3). (R2): only
$m_{i,\cdot,\cdot}$ has $\sigma_i$-transitions, and $m_{i,p_i,|p|}\in V(p)$ iff $i\le|p|$; only $t_0$
has $\$_k$-transitions.

(R3), by induction on the length of $\varrho q$. *Base* $\varrho=q=\varepsilon$: from $V(u)$ (R1 with
$j=\ell$), $\#$ is enabled only at $t_\ell$ (to $w_0$) and at the $\nu^k_{\pi,\ell}$ (to $\mu^k_{\pi',0}$
and $\zeta^k_{\pi',0}$ for $\pi'\in\Delta_k(\pi,\#)$, $\pi\in\hat\Delta_k(I_k,u)$); so $\pi'$ ranges over
$\hat\Delta_k(I_k,u\#)$. *Bit step* ($|q|=j<L-1$): $w_j\to w_{j+1},n_{j+1,b,j+1}$ (T4);
$n_{i,q_i,j}\to n_{i,q_i,j+1}$ (T5); $\mu$ moves by $\Delta_k$ (T6); $\zeta^k_{\pi,j}\to\zeta^k_{\pi,j+1}$
with the same $\pi$ (T7). This is (R3) for $qb$. *Step "!"*: $w_j\to w_0$; the $n$ and $\mu$
vertices have no $!$-transition; $\zeta^k_{\pi,j}\to\zeta^k_{\pi,0},\mu^k_{\pi,0}$. The result is
$\{w_0\}\cup\{\mu^k_{\pi,0},\zeta^k_{\pi,0}:\pi\in\hat\Delta_k(I_k,u\#)\}$, which is (R3) for the prefix
$\varrho q!\in R$ and the empty last segment. (R4): only $n_{i,\cdot,\cdot}$ have $\sigma_i$-transitions
after $\#$, and $n_{i,q_i,|q|}$ is present iff $i\le|q|$. (R5): write $x=qb$ with $|q|=L-1$. In
$V(u\#\varrho q)$ the vertices $w_{L-1}$, $n_{\cdot,\cdot,L-1}$, $\zeta^k_{\cdot,L-1}$ have no bit
transitions; $\mu^k_{\pi,L-1}\xrightarrow{b}h_k$ iff $\Delta_k(\pi,b)\cap\mathit{Fin}_k\neq\emptyset$. So
$h_k$ is reached iff $\hat\Delta_k(I_k,u\#x)\cap\mathit{Fin}_k\ne\emptyset$, i.e. iff $k\in A(u,x)$.

(R6). Outgoing labels: $t_j$: bits ($j<\ell$), $\$_k$ ($j=0$), $\#$ ($j=\ell$); $m_{i,b,j}$: bits
($j<\ell$), $\sigma_i$; $\nu^k_{\pi,j}$: bits ($j<\ell$), $\#$ ($j=\ell$); $w_j$: bits ($j<L-1$), $!$;
$n_{i,b,j}$: bits ($j<L-1$), $\sigma_i$; $\mu^k_{\pi,j}$: bits; $\zeta^k_{\pi,j}$: bits ($j<L-1$), $!$;
sinks: none. We show: for $s$ covered by (R1)–(R5) and $y\in Y$, either $sy$ is covered or no vertex
of $V(s)$ has a $y$-transition; (R6) follows by induction on length. Case (R1), $|p|=j$: bits are
covered iff $j<\ell$ (for $j=\ell$ no vertex of $V(p)$ has bit transitions); $\sigma_i$ is covered iff
$i\le j$ (otherwise $V(p)$ has no $m_{i,\cdot,\cdot}$); $\$_k$ iff $j=0$; $\#$ iff $j=\ell$; $!$ never
occurs. Case (R3), $|q|=j$: bits lead to (R3) ($j<L-1$) or (R5) ($j=L-1$); $\sigma_i$ is covered iff
$i\le j$; $!$ is covered; $\#,\$_k$ never occur. Cases (R2), (R4), (R5) consist of sinks.

The table: every vertex of the sets in (R1), (R3) has colour index $|p|$ resp. $|q|$, and these sets
contain $t_j$ resp. $w_j$, so they are non-empty; (R2), (R4) are singletons; (R5) is non-empty by
totality. The six families are pairwise disjoint as sets of strings (their last symbols or shapes
differ). $\square$

**Theorem 3.3 (exact identity).** For every box presentation $\mathcal P=(\ell,L,N_1,\dots,N_r)$,
$$m(F[\mathcal P])\;=\;\underbrace{(2^{\ell+1}-1)+2+r}_{=:\ \alpha(\mathcal P)\,=\,2^{\ell+1}+1+r}\;+\;\tau(\mathcal P)\cdot\underbrace{(2^L-1)}_{=:\ \beta(\mathcal P)} .$$

*Proof of "$\ge$".* Let $F'$ be deterministic and simulate $F:=F[\mathcal P]$, with state set $V'$.
Put
$$Q_T=\{\delta'(p):p\in\{0,1\}^{\le\ell}\},\quad Q_O=\{\delta'(0\sigma_1),\delta'(1\sigma_1)\}\cup\{\delta'(\$_k):k\in[r]\},\quad Q_q=\{\delta'(u\#q):u\in U\}$$
for $q\in\{0,1\}^{\le L-1}$. All these strings lie in $L_I(F)$ (S1–S4), so the states exist, and each
state $\delta'(s)$ has a non-empty colour set inside $C(F,s)$.

*Claim 1: $|Q_T|=2^{\ell+1}-1$, $|Q_O|=r+2$, and the sets $Q_T,Q_O,Q_q$ ($q\in\{0,1\}^{\le L-1}$) are
pairwise disjoint.* States of $Q_T$ have colour $d_{|p|}$, of $Q_q$ colour $e_{|q|}$, and the $r+2$
states of $Q_O$ have the distinct colours $\beta_0,\beta_1,a_1,\dots,a_r$; distinct colour sets give
distinct states. If $p\ne p'$ have equal length, pick $i$ with $p_i\ne p'_i$: $p\sigma_i,p'\sigma_i\in
L_I(F)$ have outputs $\{\beta_{p_i}\},\{\beta_{p'_i}\}$, so $\delta'(p)\ne\delta'(p')$ by `lem:incomp`.
Likewise, if $q\ne q'$ have equal length and $\delta'(u\#q)=\delta'(v\#q')$, then by $(\star)$
$\delta'(u\#q\sigma_i)=\delta'(v\#q'\sigma_i)$ for an $i$ with $q_i\ne q'_i$, whose colour set would lie in
$\{\beta_{q_i}\}\cap\{\beta_{q'_i}\}=\emptyset$ (S5). So $Q_q\cap Q_{q'}=\emptyset$.

*Claim 2: $|Q_q|\ge\tau(\mathcal P)$ for every $q$.* The sets $S_s:=\{u:\delta'(u\#q)=s\}$, $s\in
Q_q$, partition $U$. Each is shareable: let $x\in X$; for $u\in S_s$ the string $u\#q!x$ lies in
$L_I(F)$ with output $\{a_k:k\in A(u,x)\}$ (S6, with $\varrho=q!$). By $(\star)$ all these strings reach
the same state $s_x=\delta'(s,!x)$, and
$\emptyset\ne c'(s_x)\subseteq\bigcap_{u\in S_s}\{a_k:k\in A(u,x)\}$. Hence
$\bigcap_{u\in S_s}A(u,x)\ne\emptyset$. So $Q_q$ indexes a partition of $U$ into shareable sets.

Claims 1 and 2 give $|V'|\ge(2^{\ell+1}-1)+(r+2)+\tau(\mathcal P)(2^L-1)$. $\square$

*Proof of "$\le$"*: Lemma 3.4.

**Lemma 3.4 (the intended minimizer).** Let $U=S_1\sqcup\dots\sqcup S_\tau$ be a partition into
non-empty shareable sets, $g(u)$ the index of the set containing $u$, and choose
$T_c(x)\in\bigcap_{u\in S_c}A(u,x)$ for $c\in[\tau]$, $x\in X$. The filter $F'_g$ below is
deterministic, has $\alpha(\mathcal P)+\tau\beta(\mathcal P)$ states and output-simulates
$F[\mathcal P]$.

States and colours: $[p]$ for $p\in\{0,1\}^{\le\ell}$ (colour $d_{|p|}$); $[c,q]$ for $c\in[\tau]$,
$q\in\{0,1\}^{\le L-1}$ (colour $e_{|q|}$); $\hat o_0,\hat o_1$ ($\beta_0,\beta_1$); $\hat h_1,\dots,\hat h_r$
($a_1,\dots,a_r$). Initial state $[\varepsilon]$. Transitions:
$[p]\xrightarrow{b}[pb]$ ($|p|<\ell$); $[p]\xrightarrow{\sigma_i}\hat o_{p_i}$ ($i\le|p|$);
$[\varepsilon]\xrightarrow{\$_k}\hat h_k$; $[u]\xrightarrow{\#}[g(u),\varepsilon]$ ($|u|=\ell$);
$[c,q]\xrightarrow{b}[c,qb]$ ($|q|<L-1$); $[c,q]\xrightarrow{b}\hat h_{T_c(qb)}$ ($|q|=L-1$);
$[c,q]\xrightarrow{\sigma_i}\hat o_{q_i}$ ($i\le|q|$); $[c,q]\xrightarrow{!}[c,\varepsilon]$.

*Proof.* Every (state, symbol) pair has at most one transition. Counting:
$(2^{\ell+1}-1)+\tau(2^L-1)+2+r$. Rows of Lemma 3.2: S1 $\delta'(p)=[p]$; S2 $\hat o_{p_i}$; S3
$\hat h_k$. S4: $\delta'(u\#)=[g(u),\varepsilon]$, bits extend $q$, and $!$ returns to
$[g(u),\varepsilon]$; so $\delta'(u\#\varrho q)=[g(u),q]$, colour $e_{|q|}$. S5: $\hat o_{q_i}$. S6:
$\delta'(u\#\varrho x)=\hat h_{T_{g(u)}(x)}$, and $T_{g(u)}(x)\in A(u,x)$ because $u\in S_{g(u)}$. Strings
outside $L_I(F[\mathcal P])$ impose nothing. $\square$

This completes the proof of Theorem 3.3. Note that the proof of "$\ge$" uses nothing about $F'$ but
determinism and simulation (multi-output states, partial transitions and arbitrary merging are all
allowed), exactly like `lem:no` in the paper.

**Lemma 3.5 (padding).** For an NFA $N=(Q,I,\Delta,\mathit{Fin})$ and $t\ge1$ let $N^{(t)}$ have states
$Q\cup(Q\times\{0,\dots,t-1\})$, initial states $I$, final states $\mathit{Fin}$, all bit transitions of
$N$ inside $Q$, and instead of each transition $\pi\xrightarrow{\#}\pi'$ the transition
$\pi\xrightarrow{\#}(\pi',0)$, plus $(\pi',s)\xrightarrow{b}(\pi',s+1)$ for $s<t-1$ and
$(\pi',t-1)\xrightarrow{b}\pi'$ (both bits); $N^{(0)}=N$. Then for $|u|=\ell$, $|y|=t$, $|x|=L$:
$u\#yx\in L(N^{(t)})$ iff $u\#x\in L(N)$. Consequently $\mathcal P^{(t)}:=(\ell,L+t,N_1^{(t)},\dots,
N_r^{(t)})$ is a box presentation with $A^{(t)}(u,yx)=A(u,x)$; it has the same shareable sets, hence
the same $\tau,\tau_f,\omega_2$, and
$$m(F[\mathcal P^{(t)}])=\alpha(\mathcal P)+\tau(\mathcal P)\,(2^{L+t}-1).$$

*Proof.* Before $\#$ the run of $N^{(t)}$ is that of $N$ (chain states are entered only by $\#$). After
$\#$ the current set is $\{(\pi',0):\pi'\in\hat\Delta(I,u\#)\}$; the chain admits exactly $t$ arbitrary
bits and returns to $\hat\Delta(I,u\#)\subseteq Q$; then $x$ is read by the transitions of $N$. The rest
is Theorem 3.3. $\square$

**Lemma 3.6 (size).** $F[\mathcal P]$ has
$(\ell+1)+\ell(\ell+1)+L+L(L-1)+2+r+(\ell+1+2L)\sum_k|Q_k|$ vertices and
$O\bigl(\ell^2+L^2+r+(\ell+L)\sum_k(|Q_k|+|\Delta_k|)\bigr)$ transitions,
$4+\max(\ell,L-1,1)+r\le\ell+L+r+4$ observations and $\ell+L+r+3$ colours; it is computable in time polynomial in the size of
$\mathcal P$. $N^{(t)}$ has $(t+1)|Q|$ states and at most $|\Delta|+2t|Q|$ transitions.

*Proof.* Count the rows of the vertex table ($m_{i,b,j}$: $\sum_{j=1}^{\ell}2j=\ell(\ell+1)$;
$n_{i,b,j}$: $\sum_{j=1}^{L-1}2j=L(L-1)$). Each of (T1)–(T7) contributes, per vertex, a constant
number of transitions or one transition per NFA transition of the same label. $\square$

---

## 4. Constant-factor NEXP-hardness

### 4.1 Graphs: ratio $4/3$

For an $\ell$-reflexive NFA $\mathcal N$ (paper, §4.1) let $E_{\mathcal N}=\{(u,v):u\#v\notin
L(\mathcal N)\}$ and let $G_{\mathcal N}$ be the graph on $\{0,1\}^\ell$ with edges $\{u,v\}$, $u\ne v$,
$(u,v)\in E_{\mathcal N}$ or $(v,u)\in E_{\mathcal N}$. Let $N_{\ne}$ be the NFA with states
$\mathrm{pre}_j$ ($0\le j\le\ell$), $\mathrm{rem}_{i,b,j}$ ($1\le i\le j\le\ell$),
$\mathrm{post}_{i,b,j}$ ($0\le j\le\ell$), initial $\mathrm{pre}_0$, transitions
$\mathrm{pre}_j\xrightarrow{c}\mathrm{pre}_{j+1}$, $\mathrm{pre}_{j}\xrightarrow{c}\mathrm{rem}_{j+1,c,j+1}$,
$\mathrm{rem}_{i,b,j}\xrightarrow{c}\mathrm{rem}_{i,b,j+1}$, $\mathrm{rem}_{i,b,\ell}\xrightarrow{\#}
\mathrm{post}_{i,b,0}$, $\mathrm{post}_{i,b,j}\xrightarrow{c}\mathrm{post}_{i,b,j+1}$ unless $j+1=i$ and
$c=b$, and final states $\mathrm{post}_{i,b,\ell}$. It guesses a position $i$, remembers $u_i=b$, and
checks $x_i\ne b$; so $u\#x\in L(N_{\ne})$ iff $x\ne u$. Put $\mathcal G_{\mathcal N}:=
(\ell,\ell,\mathcal N,N_{\ne})$, so that
$$A(u,x)=\{1:\ u\#x\in L(\mathcal N)\}\cup\{2:\ x\ne u\},$$
which is total ($x=u$ gives $1$ by reflexivity, $x\ne u$ gives $2$).

**Lemma 4.1.** $S\subseteq\{0,1\}^\ell$ is shareable in $\mathcal G_{\mathcal N}$ iff $S$ is independent
in $G_{\mathcal N}$. Hence $\tau=\chi(G_{\mathcal N})$, $\tau_f=\chi_f(G_{\mathcal N})$,
$\omega_2=\omega(G_{\mathcal N})$.

*Proof.* If $S$ is not independent, pick distinct $u,v\in S$ forming an edge; after renaming,
$(v,u)\in E_{\mathcal N}$. At $x=u$: $A(u,u)=\{1\}$ and $A(v,u)=\{2\}$, so $\{u,v\}$ and hence $S$ is
not shareable. Conversely let $S$ be independent and $x\in X$. If $x\in S$, every
$u\in S$ has $(u,x)\notin E_{\mathcal N}$, so $1\in A(u,x)$; if $x\notin S$, every $u\in S$ has $x\ne u$,
so $2\in A(u,x)$. $\square$

**Corollary 4.2.** For $t\ge0$, $m(F[\mathcal G_{\mathcal N}^{(t)}])=2^{\ell+1}+3+\chi(G_{\mathcal N})
(2^{\ell+t}-1)$. Composed with Lemma `lem:source`: if $\Phi$ is a YES instance of Succinct
3-Colouring then $m\le a:=2^{\ell+1}+3+3\beta$, otherwise $m\ge b:=2^{\ell+1}+3+4\beta$, where
$\beta=2^{\ell+t}-1$. Since $b/a=4/3-\alpha/(3(\alpha+3\beta))$ with $\alpha=2^{\ell+1}+3$, the problem
$\mathrm{GapPFDM}_\rho$ is NEXP-hard for every $\rho<4/3$: since $\alpha/\beta\le2^{\ell+2}/2^{\ell+t-1}=2^{3-t}$
for $\ell\ge1$, a constant $t$ with $2^{3-t}/9<4/3-\rho$ gives $b/a>4/3-\alpha/(9\beta)>\rho$.

*Proof.* Theorem 3.3, Lemmas 3.5 and 4.1; `lem:source` states that $(\mathcal N,\ell)$ has a proper
3-colouring, i.e. $\chi(G_{\mathcal N})\le3$, iff $\Phi$ is a YES instance. $\square$

### 4.2 Hypergraphs: ratio $3/2$

**Definition/Lemma 4.3 (slot presentations).** A box presentation with $r\ge2$ is a *slot
presentation* if for each position $x$ either $A(u,x)=[r]$ for all $u$ ($x$ is *void*), or there are
$2\le s\le r$ and pairwise distinct $e_1(x),\dots,e_s(x)\in U$ with
$$A(u,x)=[s]\setminus\{i:\ e_i(x)=u\}\qquad(u\in U)$$
($x$ *carries* the edge $e(x)=\{e_1(x),\dots,e_s(x)\}$). Let $H(\mathcal P)=(U,\{e(x):x\text{ not void}\})$.
Then $S\subseteq U$ is shareable iff $S$ contains no edge of $H(\mathcal P)$; hence
$\tau=\chi(H(\mathcal P))$ (no monochromatic edge) and $\tau_f=\chi_f(H(\mathcal P))$.

*Proof.* Totality: $u$ equals at most one $e_i(x)$ and $s\ge2$. At a void $x$ the intersection is
$[r]$. At a non-void $x$ and $S\ne\emptyset$, $\bigcap_{u\in S}A(u,x)=[s]\setminus\{i:e_i(x)\in S\}$
(an address not in $e(x)$ contributes $[s]$), which is empty iff $e(x)\subseteq S$. Colour classes of
proper colourings are exactly the edge-free sets. $\square$

**Lemma 4.4 (local automata).** Fix $p,q\ge1$ and consider strings $a\#y$ with $a\in\{0,1\}^p$,
$y\in\{0,1\}^q$, positions numbered $1,\dots,p+1+q$. For a set $J$ of positions (not containing
$p+1$) and a predicate $P$ on $\{0,1\}^J$, a DFA with at most $(p+q+2)2^{|J|}$ states, computable in
time $\mathrm{poly}(p+q)2^{O(|J|)}$, accepts $a\#y$ iff $P$ holds of the bits at $J$.

*Proof.* States $(i,\text{bits read so far at positions in }J\cap[i])$; it reads $\#$ exactly at
position $p+1$ and accepts at $i=p+1+q$ iff $P$ holds. $\square$

**Lemma 4.5 (3-colouring $\to$ hypergraph 2-colouring).** Given an $\ell$-reflexive NFA
$\mathcal N$ ($\ell\ge1$), one can compute in time $\mathrm{poly}(\ell+|\mathcal N|)$ a slot presentation
$\mathcal P_{\mathcal N}$ with address length $\ell+2$, position length $2\ell+6$ and $r=4$, such that
$$\tau(\mathcal P_{\mathcal N})=2\ \text{ if }(\mathcal N,\ell)\text{ has a proper 3-colouring},\qquad
\tau(\mathcal P_{\mathcal N})\ge3\ \text{ otherwise}.$$

*Proof.* **The hypergraph.** Addresses are $a=\kappa v$ with $\kappa\in\{0,1\}^2$, $v\in\{0,1\}^\ell$.
Colour codes: $\mathrm{c}(1)=01$, $\mathrm{c}(2)=10$, $\mathrm{c}(3)=11$; write
$\langle v,i\rangle:=\mathrm{c}(i)v$, $z:=00\,0^\ell$, $z':=00\,1\,0^{\ell-1}$ ($z\neq z'$ as $\ell\ge1$).
$H_{\mathcal N}$ has the edges
* $Z=\{z,z'\}$;
* $\mathrm{ALO}_w=\{\langle w,1\rangle,\langle w,2\rangle,\langle w,3\rangle,z'\}$ for $w\in\{0,1\}^\ell$ ("at least one colour");
* $\mathrm{AMO}_{w,i,j}=\{\langle w,i\rangle,\langle w,j\rangle,z\}$ for $i\ne j$ ("at most one colour");
* $\mathrm{EDGE}_{w,w',i}=\{\langle w,i\rangle,\langle w',i\rangle,z\}$ for $(w,w')\in E_{\mathcal N}$, $i\in[3]$.

The remaining addresses ($\kappa=00$, other than $z,z'$) are isolated.

*Claim: $\chi(H_{\mathcal N})\ge2$, with equality iff $(\mathcal N,\ell)$ has a proper 3-colouring.*
$Z$ forces two colours. ($\Leftarrow$) Given proper $\chi$, let $S_1=\{z\}\cup\{\langle w,\chi(w)\rangle\}\cup
\{\text{isolated}\}$ and $S_2=U\setminus S_1=\{z'\}\cup\{\langle w,i\rangle:i\ne\chi(w)\}$. $S_1$
contains no edge: $Z,\mathrm{ALO}_w\ni z'\notin S_1$; $\mathrm{AMO}_{w,i,j}\subseteq S_1$ would need
$i=\chi(w)=j$; $\mathrm{EDGE}_{w,w',i}\subseteq S_1$ would need $\chi(w)=i=\chi(w')$ with
$(w,w')\in E_{\mathcal N}$. $S_2$ contains no edge: $Z,\mathrm{AMO},\mathrm{EDGE}\ni z\notin S_2$, and
$\langle w,\chi(w)\rangle\in\mathrm{ALO}_w\setminus S_2$. ($\Rightarrow$) Let $S_1\ni z$, $S_2$ be the
classes of a 2-colouring; $z'\in S_2$ by $Z$. For each $w$: $\mathrm{ALO}_w\not\subseteq S_2$ gives some
$\langle w,i\rangle\in S_1$, and the $\mathrm{AMO}$ edges allow at most one; call it $\chi(w)$. If
$(w,w')\in E_{\mathcal N}$ and $\chi(w)=\chi(w')=i$ then $\mathrm{EDGE}_{w,w',i}\subseteq S_1$. So $\chi$
is proper.

**The positions.** A position is $\mathrm{pos}=T\,w_1\,w_2\,\mathbf i\,\mathbf j$ with $T,\mathbf i,\mathbf j\in\{0,1\}^2$,
$w_1,w_2\in\{0,1\}^\ell$ (length $2\ell+6$); $\mathbf i,\mathbf j$ are read as colour codes. It carries:

| $T$ | $s$ | slots $(e_1,\dots,e_s)$ | valid iff |
|---|---|---|---|
| $00$ | 2 | $(z,\ z')$ | always |
| $01$ | 4 | $(01w_1,\ 10w_1,\ 11w_1,\ z')$ | always |
| $10$ | 3 | $(\mathbf i w_1,\ \mathbf j w_1,\ z)$ | $\mathbf i\ne00$, $\mathbf j\ne00$, $\mathbf i\ne\mathbf j$ |
| $11$ | 3 | $(\mathbf i w_1,\ \mathbf i w_2,\ z)$ | $\mathbf i\ne00$ and $w_1\#w_2\notin L(\mathcal N)$ |

Invalid positions are void. The slots of a valid position are pairwise distinct (different $\kappa$'s;
$\mathbf i\ne\mathbf j$; $w_1\ne w_2$ because $E_{\mathcal N}$ is irreflexive), so this is a slot presentation;
its edges are exactly those of $H_{\mathcal N}$ (each edge above is carried by the obvious position,
and each valid position carries one of them). With Lemma 4.3 and the Claim, $\tau=\chi(H_{\mathcal N})$
has the stated values.

**The NFAs.** For $k\in[4]$, $N_k$ is the disjoint union of:
* (V1) "$T=10$ and ($\mathbf i=00$ or $\mathbf j=00$ or $\mathbf i=\mathbf j$)"; (V2) "$T=11$ and $\mathbf i=00$";
* (V3) "$T=11$ and $w_1\#w_2\in L(\mathcal N)$": an NFA that skips $a\#$, checks $T=11$, runs
  $\mathcal N$ on $w_1$, applies $\mathcal N$'s $\#$-transitions together with the last bit of $w_1$, runs
  $\mathcal N$ on $w_2$, and accepts after the last four bits iff $\mathcal N$ accepted; it has
  $O(\ell+\ell\,|Q_{\mathcal N}|)$ states;
* (D$_{T,b}$), for each type $T$ with $s(T)\ge k$ and each address position $b\in[\ell+2]$:
  "type is $T$ and $a_b\ne(e_k(\mathrm{pos}))_b$", where $(e_k(\mathrm{pos}))_b$ is a constant or a
  fixed bit of $\mathrm{pos}$ (table above).

(V1), (V2), (D) are local predicates on at most 6 positions (Lemma 4.4). (V1)$\vee$(V2)$\vee$(V3)
holds iff $\mathrm{pos}$ is invalid; $\bigvee_{T,b}$(D$_{T,b}$) holds iff $s(T)\ge k$ and
$a\ne e_k(\mathrm{pos})$. Hence $a\#\mathrm{pos}\in L(N_k)$ iff [$\mathrm{pos}$ invalid] or
[$k\le s$ and $a\ne e_k$], i.e. iff $k\in A(a,\mathrm{pos})$ (for valid positions,
$k\in[s]\setminus\{i:e_i=a\}$ iff $k\le s$ and $e_k\ne a$). All automata have polynomial size.
$\square$

**Corollary 4.6.** Let $\Phi$ be an instance of Succinct 3-Colouring, $(\mathcal N,\ell)$ as in
`lem:source`, $t\ge0$, and $F_\Phi:=F[\mathcal P_{\mathcal N}^{(t)}]$. With $L=2\ell+6+t$,
$\alpha=2^{\ell+3}+5$ and $\beta=2^L-1$:
$$\Phi\ \text{YES}\Rightarrow m(F_\Phi)=a:=\alpha+2\beta,\qquad \Phi\ \text{NO}\Rightarrow m(F_\Phi)\ge b:=\alpha+3\beta,$$
$$\frac ba=\frac32-\frac{\alpha}{2(\alpha+2\beta)}>\frac32-2^{-\ell-3-t}.$$
Hence $\mathrm{GapPFDM}_\rho$ is NEXP-hard for every $\rho<3/2$: use $t=t_\rho:=\lceil\log_2(1/(3/2-\rho))\rceil$,
so that $b\ge\rho a$ for all $\ell\ge1$. With $t=\ell$ instead, $b/a>3/2-2^{-2\ell-3}$; since
$|F_\Phi|\le C\ell^d$ for constants $C,d$, this is $\ge3/2-2^{-|F_\Phi|^{\delta'}}$ for some $\delta'>0$.

*Proof.* Theorem 3.3 and Lemmas 3.5, 4.5 give $m(F_\Phi)=\alpha+\tau\beta$ with $\tau=2$ resp.
$\tau\ge3$; `lem:source` gives the correspondence with $\Phi$. The ratio:
$\frac32-\frac{\alpha+3\beta}{\alpha+2\beta}=\frac{\alpha}{2(\alpha+2\beta)}<\frac\alpha{4\beta}$, and for
$\ell\ge1$, $\alpha\le2^{\ell+4}$ and $\beta\ge2^{2\ell+5+t}$, so $\alpha/(4\beta)\le2^{-\ell-3-t}$. For
$t=t_\rho$: $2^{-\ell-3-t}\le2^{-4}(3/2-\rho)<3/2-\rho$. All maps are polynomial-time (Lemma
`lem:source`, Lemmas 4.5, 3.5, 3.6; $a,b$ have $O(\ell+t)$ bits). Sizes: $|\mathcal N|=O(\ell^2)$ by
`lem:source` (as $m\le\ell$ gates), the NFAs of Lemma 4.5 have $\mathrm{poly}(\ell)$ states, padding by
$t=\ell$ multiplies by $\ell+1$, and Lemma 3.6 is polynomial; so $|F_\Phi|\le C\ell^d$ for constants
$C\ge2$, $d\ge1$. With $\delta':=\min(1/d,\,1/\log_2C)$ we get
$|F_\Phi|^{\delta'}\le C^{\delta'}\ell^{d\delta'}\le2\ell<2\ell+3$, hence
$2^{-2\ell-3}<2^{-|F_\Phi|^{\delta'}}$, for all $\ell\ge1$. $\square$

**Theorem 4.7 (= Theorem 1).** For every constant $\rho<3/2$, statements 1–3 of Theorem 1 hold.

*Proof.* Statements 1 and 2: Corollary 4.6 gives NEXP-hardness of $\mathrm{GapPFDM}_{\rho^*}$ for
$\rho^*:=(\rho+3/2)/2<3/2$; apply Lemma 1.4(1)–(3) with the approximation ratio $\rho<\rho^*$.
Statement 3: Corollary 4.6 for $\rho$ itself, and Lemma 1.4(4). The last sentence of Theorem 1: every
vertex of $F[\mathcal P]$ has exactly one colour (Construction 3.1), and the ratio bound is the case
$t=\ell$ of Corollary 4.6. $\square$

**Remark 4.8 (binary observation alphabets).** By Theorem B of `proofs/open1_binary.md`,
$m(\mathrm{Bin}(G))=M\,m(G)+1$ with $M=|Y|+1$ for every filter $G$ with $V_0\ne\emptyset$, $Y\ne\emptyset$
and at least two colours; $\mathrm{Bin}(G)$ has the observations $\{a,b\}$, is single-output if $G$ is,
and is computable in polynomial time. The map $x\mapsto Mx+1$ is increasing and turns the gap $(a,b)$
into $(Ma+1,Mb+1)$, whose ratio is $\frac ba-\frac{b-a}{a(Ma+1)}\ge\frac ba-\frac1a$ when $b\le2a$. On
the instances of Corollary 4.6, $1/a<2^{-L}$. So, assuming that theorem, Theorem 1 holds verbatim
(with a smaller $\delta'$) for input filters with $|Y|=2$. This is the only place where a result of
another document of this repository is used.

---

## 5. The transfer theorem

**Definition 5.1.** A *circuit-presented hypergraph* is $\mathcal H=(n,r,E_2,\dots,E_r)$ with $n\ge1$,
$r\ge2$ and circuits $E_s$ (straight-line programs of AND/OR/NOT gates as in the paper, §4.1) with $sn$
inputs. $H(\mathcal H)$ has vertex set $\{0,1\}^n$ and edge set
$\{\{u_1,\dots,u_s\}:\ 2\le s\le r,\ u_1,\dots,u_s\text{ pairwise distinct},\ E_s(u_1\cdots u_s)=1\}$.
Graphs are the case $r=2$ (Succinct Colouring, as in Fact `fact:py` with loops ignored).

**Lemma 5.2 (tableau presentation).** From $\mathcal H$ one computes in polynomial time a slot
presentation $\mathcal P_{\mathcal H}$ with $\ell=n$, position length $L=\lambda+rn+G$ (defined in the
proof) and $r$ answers such that
$H(\mathcal P_{\mathcal H})=H(\mathcal H)$; hence $\tau(\mathcal P_{\mathcal H})=\chi(H(\mathcal H))$ and
$\tau_f(\mathcal P_{\mathcal H})=\chi_f(H(\mathcal H))$.

*Proof.* Let $E'_s:=E_s\wedge\mathrm{Distinct}_s$, where $\mathrm{Distinct}_s(u_1,\dots,u_s)=
\bigwedge_{i<i'}\bigvee_{b}\bigl((u_i)_b\oplus(u_{i'})_b\bigr)$ ($O(s^2n)$ gates), let $G$ be the
largest gate count, $\lambda=\lceil\log_2(r+1)\rceil$. A position is $x=\varsigma\,u_1\cdots u_r\,g$ with
$\varsigma\in\{0,1\}^\lambda$, $u_i\in\{0,1\}^n$, $g\in\{0,1\}^G$. It is *valid* if $\varsigma$ is the
binary code of some $s\in[2,r]$ and the first $|E'_s|$ bits of $g$ satisfy all *tableau atoms* of
$E'_s$ on input $u_1\cdots u_s$ ("gate $j$ has value $\mathrm{op}_j$ of its operands", each reading at
most 3 bits of $x$) and the output atom "$g_{|E'_s|}=1$". By induction over the gates (as for the
Good-atoms in the proof of `lem:source`), $x$ is valid iff $g$ starts with the gate-value vector of $E'_s$ and
$E'_s(u_1\cdots u_s)=1$. A valid $x$ carries $(u_1,\dots,u_s)$, which is pairwise distinct; invalid
positions are void. Every edge of $H(\mathcal H)$ is carried (by the position with its code, its
entries, zeros elsewhere and the correct tableau), and every valid position carries an edge; so
$H(\mathcal P_{\mathcal H})=H(\mathcal H)$. The NFA $N_k$ is the union of the local automata (Lemma 4.4)
for: "$\varsigma$ codes no $s\in[2,r]$"; for each $s$ and each atom $\theta$ of $E'_s$: "$\varsigma$
codes $s$ and $\theta$ fails"; for each $s\ge k$ and $b\in[n]$: "$\varsigma$ codes $s$ and
$v_b\ne(u_k)_b$" ($v$ the address). Each watches at most $\lambda+3$ positions, so it has
$O((n+L)\,r)$ states, and there are $O(rG+rn)$ of them. As in Lemma 4.5, $v\#x\in L(N_k)$ iff
[$x$ invalid] or [$k\le s$ and $v\ne u_k$] iff $k\in A(v,x)$. $\square$

Note that only the *circuit* checks distinctness; the automata only need existential checks (a failing
atom, a differing bit), which is what keeps them small.

**Theorem 5.3 (transfer).** For every circuit-presented hypergraph $\mathcal H$ and $t\ge0$, the filter
$F_{\mathcal H}^{(t)}:=F[\mathcal P_{\mathcal H}^{(t)}]$ is computable in time $\mathrm{poly}(|\mathcal H|+t)$
and satisfies
$$m\bigl(F_{\mathcal H}^{(t)}\bigr)=2^{n+1}+1+r+\chi\bigl(H(\mathcal H)\bigr)\,\bigl(2^{L+t}-1\bigr),\qquad L=\lambda+rn+G .$$

*Proof.* Lemmas 5.2, 3.5 and Theorem 3.3. $\square$

**Corollary 5.4 (approximation-preserving).** Let $r\ge2$ be a constant.
1. Let $\rho_0>1$ be a constant, and let $1\le K(\mathcal H)<K'(\mathcal H)$ be integers computable in
   polynomial time with $K'(\mathcal H)/K(\mathcal H)\ge\rho_0$ for every $\mathcal H$ (for example
   constants $K<K'$ with $\rho_0=K'/K$). If it is NEXP-hard to distinguish
   $\chi(H(\mathcal H))\le K(\mathcal H)$ from $\chi(H(\mathcal H))\ge K'(\mathcal H)$ for
   circuit-presented hypergraphs with edge size $\le r$, then $\mathrm{GapPFDM}_\rho$ is NEXP-hard for
   every constant $\rho<\rho_0$.
2. More generally, let $K(\mathcal H)<K'(\mathcal H)$ be positive integers computable in polynomial
   time. If distinguishing $\chi\le K(\mathcal H)$ from $\chi\ge K'(\mathcal H)$ is NEXP-hard, then so
   is $\mathrm{GapPFDM}$ restricted to instances $(F,a,b)$ with $b\ge\frac{K'}{2K}a$.

In particular any NEXP-hardness of approximating the chromatic number of succinct graphs or
hypergraphs within a constant factor $\rho_0$ transfers to $m(\cdot)$ with every factor $\rho<\rho_0$.

*Proof.* Map $\mathcal H$ to $(F^{(t)}_{\mathcal H},\ \alpha+K\beta,\ \alpha+K'\beta)$, where
$\alpha=2^{n+1}+1+r$ and $\beta=2^{L+t}-1$ (Theorem 5.3). Then
$\frac{\alpha+K'\beta}{\alpha+K\beta}\ge\frac{K'\beta}{\alpha+K\beta}=\frac{K'}{K}\cdot\frac{1}{1+\alpha/(K\beta)}\ge\frac{K'}{K}\bigl(1-\frac{\alpha}{\beta}\bigr)$.
Since $L\ge1$, $\beta\ge2^{t}$. (1) Take $t=n+t_0$ for a constant $t_0$ with
$(3+r)2^{-t_0}<1-\rho/\rho_0$; then $\alpha/\beta\le(2^{n+1}+1+r)2^{-n-t_0}\le(3+r)2^{-t_0}$, so the
ratio is at least $\rho_0(1-(3+r)2^{-t_0})>\rho$. Nothing here uses that $K,K'$ are constant; the
thresholds $\alpha+K\beta$, $\alpha+K'\beta$ have polynomially many bits because $K,K'$ are computable in
polynomial time. (2) Take $t=n+\lceil\log_2r\rceil+3$; then
$\beta\ge2^{n+3}r=2^{n+2}r+2^{n+2}r\ge2^{n+2}+4r\ge2\alpha$, so the ratio is at least $K'/(2K)$. In
both cases the map is polynomial-time (Theorem 5.3; $t$ is polynomial). $\square$

---

## 6. Deterministic input filters

For a graph $G=(V_G,E_G)$ with $E_G\ne\emptyset$ let $D_G$ have states $\mathit{root}$ (colour $R$),
$[u]$ for $u\in V_G$ (colour $\mathsf V$), $\mathit{IN}$, $\mathit{OUT}$ (colours $\mathsf{in}$,
$\mathsf{out}$), one observation $y_u$ per vertex, initial state $\mathit{root}$, and transitions
$\mathit{root}\xrightarrow{y_u}[u]$, $[u]\xrightarrow{y_u}\mathit{IN}$, $[u]\xrightarrow{y_x}\mathit{OUT}$
for $\{u,x\}\in E_G$. It is deterministic, with $|V_G|+3$ states.

**Proposition 6.1.** $m(D_G)=\chi(G)+3$, and the largest set of pairwise $D_G$-incompatible strings
has $\omega(G)+3$ elements.

*Proof.* $L_I(D_G)=\{\varepsilon\}\cup\{y_u\}\cup\{y_uy_u\}\cup\{y_uy_x:\{u,x\}\in E_G\}$ with outputs
$\{R\},\{\mathsf V\},\{\mathsf{in}\},\{\mathsf{out}\}$. Strings $y_u,y_v$ are incompatible iff
$\{u,v\}\in E_G$ (for $u\ne v$): a separating continuation must be a single symbol $y_x$ defined after
both, i.e. $x$ is equal or adjacent to $u$ and to $v$; the outputs are $\mathsf{in}$ for $x=u$ and
$\mathsf{out}$ for $x\sim u$, so they differ iff $x\in\{u,v\}$, which requires $u\sim v$. Strings with
different output colours are incompatible (take $w=\varepsilon$); two strings with output
$\mathsf{in}$, or two with output $\mathsf{out}$, have no non-empty defined continuation and are
compatible. So the incompatibility graph on $L_I(D_G)$ consists of four parts, $\{\varepsilon\}$, a copy
of $G$ on the strings $y_u$, the independent set of $\mathsf{in}$-strings and the independent set of
$\mathsf{out}$-strings (non-empty as $E_G\ne\emptyset$), with all edges between different parts. Its
clique number is $1+\omega(G)+1+1$. Lower bound for $m$: in a deterministic simulator $F'$, $u\mapsto\delta'(y_u)$ is
a proper colouring of $G$ (by `lem:incomp`), its values have colour $\mathsf V$, and
$\delta'(\varepsilon),\delta'(y_uy_u),\delta'(y_uy_x)$ are three further states with colours $R$,
$\mathsf{in}$, $\mathsf{out}$. Upper bound: for a proper colouring $\chi:V_G\to[K]$ take states
$\mathit{root},[1],\dots,[K],\mathit{IN},\mathit{OUT}$ with $\mathit{root}\xrightarrow{y_u}[\chi(u)]$ and
$[c]\xrightarrow{y_x}\mathit{IN}$ if $\chi(x)=c$, $\mathit{OUT}$ otherwise: $y_uy_u\mapsto\mathit{IN}$,
and $y_uy_x\mapsto\mathit{OUT}$ for $\{u,x\}\in E_G$ since $\chi(x)\ne\chi(u)$. $\square$

**Corollary 6.2 (= Theorem 4).** For every $\varepsilon>0$, unless $\mathsf P=\mathsf{NP}$, no
polynomial-time algorithm approximates $m(F)$ within $|V|^{1-\varepsilon}$ on deterministic input
filters $F=(V,\dots)$ (hence on all filters).

*Proof.* Zuckerman (Theory of Computing 3:103–128, 2007) proved that for every $\varepsilon>0$,
approximating the chromatic number of $N$-vertex graphs within $N^{1-\varepsilon}$ is NP-hard. Suppose
$A$ approximates $m$ within $|V|^{1-\varepsilon}$ on deterministic filters. Given $G$ with $N$ vertices
(if $E_G=\emptyset$, output $1$), output $B=A(D_G)-3$. Then
$\chi\le B\le(N+3)^{1-\varepsilon}(\chi+3)-3\le4(N+3)^{1-\varepsilon}\chi\le N^{1-\varepsilon/2}\chi$ for
$N\ge N_0(\varepsilon)$; smaller graphs are solved by brute force. This contradicts Zuckerman's theorem
for $\varepsilon/2$ unless $\mathsf P=\mathsf{NP}$. $\square$

**Remark 6.3 (credit).** $D_G$ is the classical colouring-to-minimization reduction: O'Kane and Shell
(T-ASE 2017) prove NP-hardness of deterministic filter minimization from 3-colouring, and C. Zhang
(Acta Inf. 2020) reduces $K$-colourability to a consistent DFA with $K+1$ states (see
`research/literature.md`, §3.C); inapproximability of minimum consistent DFAs is due to Pitt–Warmuth
(J. ACM 1993) and Chalermsook–Laekhanukit–Nanongkai (FOCS 2014). Saberifar, Mohades, Razzazi and
O'Kane (JCSS 2017) study the approximability of filter reduction; we could not access that paper and
make no claim that Corollary 6.2 is new. It is included because it complements Theorem 1: for
polynomial-time algorithms the conditional bound $|V|^{1-\varepsilon}$ is much larger than $3/2$,
while Theorem 1 is unconditional and is the only one of the two that constrains polynomial-**space**
algorithms.

---

## 7. Upper bounds, fooling sets, and the limits of amplification

**Proposition 7.1.** $A(F):=2^{|V|}-1$ (and $A(F)=1$ if $V=\emptyset$) is a polynomial-time
$(2^{|V|}-1)$-approximation algorithm. (By §0, $1\le m(F)\le2^{|V|}-1$.)

**Proposition 7.2.** (a) For every polynomial $p$, the function $F\mapsto\min(m(F),p(n)+1)$ is
computable in polynomial space. (b) Hence for every polynomial $p$ there is a polynomial-space
approximation algorithm with ratio $\max\bigl(1,(2^{|V|}-1)/(p(n)+1)\bigr)$.

*Proof.* (a) Decide "$m(F)\le k$" for $k=1,\dots,p(n)$ with the paper's Proposition
`prop:pspace-upper`. (b) If $m\le p(n)$ output $m$; otherwise output $2^{|V|}-1$, and then
$m\ge p(n)+1$. $\square$

Between the ratio $2^{|V|}/\mathrm{poly}$ achievable in polynomial space and the lower bound $3/2$
(Theorem 1, assuming $\mathsf{NEXP}\ne\mathsf{PSPACE}$) we know nothing; see §9.

**Proposition 7.3 (the fooling-set bound of $F[\mathcal P]$).** Let $\mathrm{fool}(F)$ be the largest
size of a set of pairwise $F$-incompatible strings (the paper's lower-bound method, Corollary
`cor:clique`, and the lab's `lower_bound_clique`). Then
$$\mathrm{fool}(F[\mathcal P])=\alpha(\mathcal P)+\omega_2(\mathcal P)\,\beta(\mathcal P),\qquad\text{while}\qquad m(F[\mathcal P])=\alpha(\mathcal P)+\tau(\mathcal P)\,\beta(\mathcal P).$$

*Proof.* ($\ge$) Let $W$ attain $\omega_2$. The set $\{0,1\}^{\le\ell}\cup\{0\sigma_1,1\sigma_1\}\cup
\{\$_k\}\cup\{u\#q:u\in W,q\in\{0,1\}^{\le L-1}\}$ is pairwise incompatible: different output colours
are separated by $\varepsilon$; equal-length address strings and equal-length $q\ne q'$ by a probe
$\sigma_i$; and $u\#q$, $v\#q$ with $u\ne v\in W$ by $!x$ for an $x$ with $A(u,x)\cap A(v,x)=\emptyset$
(S6). ($\le$) Let $K$ be pairwise incompatible. By Lemma 3.2 every output is one of $\{d_j\}$,
$\{\beta_b\}$, $\{e_j\}$ or a non-empty subset of $\{a_1,\dots,a_r\}$; members with different types are
counted separately. Strings with equal reached sets are compatible, so $K$ has at most
$2^{\ell+1}-1$ members of type $d$ (reached sets $V(p)$) and at most $2$ of type $\beta$ (reached sets
$\{o_0\},\{o_1\}$). Members whose outputs are subsets of $\{a_k\}$ reach sets of sinks; two of them are
incompatible only if their outputs are disjoint, so there are at most $r$. A member of type $e$ is
$u\#\varrho q$ with reached set determined by $(u,q)$ (R3); fix $q$. Every continuation of
$u\#\varrho q$ in $L_I$ ends in a row S4 or S5, whose outputs do not depend on $u$, or in a row S6
$u\#\varrho'x$ where $x$ is determined by $q$ and the continuation alone. So two members $u\#\varrho q$,
$v\#\varrho'q$ are incompatible only if $A(u,x)\cap A(v,x)=\emptyset$ for some $x$: their addresses are
pairwise non-shareable, and there are at most $\omega_2$ of them per $q$. Summing:
$|K|\le(2^{\ell+1}-1)+2+r+\omega_2(2^L-1)$. $\square$

Consequences. On the instances of Corollary 4.6, $\omega_2(\mathcal P_{\mathcal N})=2$ (the only
non-shareable pair is $\{z,z'\}$), so the fooling-set bound equals $\alpha+2\beta$: it is exact on YES
instances and too small by a factor $>3/2-2^{-\ell-3-t}$ on NO instances. On graph presentations
(Lemma 4.1) the ratio $m/\mathrm{fool}$ tends to $\chi(G)/\omega(G)$ as $t\to\infty$, which is unbounded
(triangle-free graphs of large chromatic number). For deterministic input it is
$(\chi(G)+3)/(\omega(G)+3)$ (Proposition 6.1), also unbounded; e.g. the Grötzsch graph gives $7$
versus $5$ (checked, §8). So the fooling-set bound is **not** an approximation algorithm with any
bounded ratio, even when it can be computed.

**Definition and Lemma 7.4 (powers).** For a box presentation $\mathcal P=(\ell,L,N_1,\dots,N_r)$ and
$k\ge1$ let $\lambda=\lceil\log_2k\rceil$ (bit length of $k-1$) and define $\mathcal P^{\otimes k}$ with
addresses $u=u_0\cdots u_{k-1}$ ($u_j\in\{0,1\}^\ell$), positions $\mathbf jx$ ($\mathbf j\in\{0,1\}^\lambda$
read as a number $j$, $x\in\{0,1\}^L$) and
$$A^{\otimes k}(u,\mathbf jx)=A(u_j,x)\ \text{ if }j<k,\qquad A^{\otimes k}(u,\mathbf jx)=[r]\ \text{ if }j\ge k.$$
(a) $\mathcal P^{\otimes k}$ is a box presentation computable in time $\mathrm{poly}(k,|\mathcal P|)$.
(b) $S\subseteq U^k$ is shareable iff its projection $\pi_j(S)$ is shareable in $\mathcal P$ for every
$j<k$. (c) $\tau(\mathcal P)\le\tau(\mathcal P^{\otimes k})\le\tau(\mathcal P)^k$. (d)
$\tau(\mathcal P^{\otimes k})\ge\tau_f(\mathcal P^{\otimes k})\ge\tau_f(\mathcal P)^k$.

*Proof.* (a) $N^{\otimes k}_{k'}$ is the union of the following automata. For each $j_0<k$, an NFA that
skips the blocks $u_0,\dots,u_{j_0-1}$, runs $N_{k'}$ on $u_{j_0}$, skips the remaining blocks while
keeping the $N_{k'}$-state, applies $\Delta_{k'}(\cdot,\#)$ on reading $\#$, checks with a
deterministic chain that $\mathbf j$ is the binary code of $j_0$, runs $N_{k'}$ on $x$, and accepts iff
$N_{k'}$ ends in a final state; it has $O((k\ell+\lambda+L)|Q_{k'}|)$ states. If $k<2^\lambda$, in
addition a DFA with $O(k\ell+\lambda+L)$ states that accepts iff $j\ge k$. On a string $u\#\mathbf jx$ of
the right shape the union accepts iff ($j<k$ and $u_j\#x\in L(N_{k'})$) or $j\ge k$, i.e. iff
$k'\in A^{\otimes k}(u,\mathbf jx)$. Totality is inherited from $\mathcal P$. (b) A position $\mathbf jx$
with $j<k$ constrains only the coordinate $j$:
$\bigcap_{u\in S}A(u_j,x)=\bigcap_{v\in\pi_j(S)}A(v,x)$; void positions never fail. (c) If
$S_1,\dots,S_\tau$ partition $U$ into shareable sets, the products $S_{c_0}\times\dots\times S_{c_{k-1}}$
partition $U^k$ into shareable sets, by (b). Conversely, the first projections of the classes of a
partition of $U^k$ into shareable sets are shareable (by (b)) and cover $U$. (d) The first inequality
is Lemma 2.2(b). Let $w$ be optimal in Lemma 2.2(c) for $\mathcal P$ and $w^{\otimes k}(u)=\prod_jw(u_j)$.
A shareable $S\subseteq U^k$ lies in $\prod_j\pi_j(S)$, and all $\pi_j(S)$ are shareable, so, as
$w\ge0$, $w^{\otimes k}(S)\le\prod_jw(\pi_j(S))\le1$. Thus $w^{\otimes k}$ is feasible for the program
of Lemma 2.2(c) for $\mathcal P^{\otimes k}$, with value $(\sum_vw(v))^k=\tau_f(\mathcal P)^k$. $\square$

**Theorem 7.5 (= Theorem 5; conditional).** Suppose that for some constants $r\ge2$, integer $a\ge1$
and rational $b>a$ the following promise problem is NEXP-hard: given a circuit-presented hypergraph
$\mathcal H$ with edge size at most $r$, decide whether $\chi(H(\mathcal H))\le a$ or
$\chi_f(H(\mathcal H))\ge b$. Then there is $c>0$ such that $\mathrm{GapPFDM}_\rho$ with
$\rho(n)=2^{n^c}$ is NEXP-hard. Consequently, for every $c'<c$, no polynomial-time algorithm
approximates $m(F)$ within $2^{n^{c'}}$, and a polynomial-space one exists only if
$\mathsf{NEXP}=\mathsf{PSPACE}$.

*Proof.* Let $\mathcal H$ have size $s$; adding dummy gates (which changes no edge) we may assume
$s\ge s_0$ for a constant $s_0$ fixed below. Let $\mathcal P=\mathcal P_{\mathcal H}$ (Lemma 5.2:
$\tau=\chi$, $\tau_f=\chi_f$), $k:=s$, and $\mathcal Q:=(\mathcal P^{\otimes k})^{(t)}$ with
$t:=kn+\lceil\log_2r\rceil+2$. Then
$\beta(\mathcal Q)\ge2^t\ge2^{kn+1}\cdot2r\ge2^{kn+1}+1+r=\alpha(\mathcal Q)$.
YES: $\tau(\mathcal Q)=\tau(\mathcal P^{\otimes k})\le a^k$ (Lemmas 3.5, 7.4(c)), so
$m(F[\mathcal Q])\le A:=\alpha+a^k\beta$. NO: $\tau(\mathcal Q)\ge\tau_f(\mathcal P)^k\ge b^k$ (Lemma
7.4(d)); as $\tau$ is an integer, $m(F[\mathcal Q])\ge B:=\alpha+\lceil b^k\rceil\beta$. The numbers $A,B$
have polynomially many bits and are computable in polynomial time. As $\alpha\le\beta\le a^k\beta$,
$B/A\ge b^k\beta/(2a^k\beta)=2^{k\log_2(b/a)-1}$. Every step is polynomial (Lemmas 5.2, 7.4(a), 3.5,
3.6; $k=s$, $t=O(s^2)$), so $|F[\mathcal Q]|\le Cs^d$ for constants $C\ge2$, $d\ge1$. Put
$c:=1/(2d)$. Then $|F[\mathcal Q]|^c\le C^cs^{1/2}\le s\log_2(b/a)-1$ for all $s\ge s_0$, with $s_0$
depending only on $C,d,b/a$. So $B\ge2^{|F[\mathcal Q]|^c}A$ on every produced instance, and composing
with the assumed reduction proves NEXP-hardness. The last sentence is Lemma 1.4(1),(3) with
$\rho'(n):=2^{n^{c'}}$ for $n\ge2$ and $\rho'(1):=1$, so that $\rho'(n)<\rho(n)=2^{n^c}$ for all $n$.
(Every filter encoding has length $n\ge2$, so the value at $n=1$ is irrelevant.) $\square$

*What is known about the hypothesis (non-succinct analogues).* The fractional analogue for
explicitly given hypergraphs is known in two weaker forms: for *almost* 2-colourable 3-uniform
hypergraphs, it is NP-hard to find an independent set of $\delta N$ vertices for every $\delta>0$
(Khot–Saket, arXiv:1308.3247, unconditional); for 2-colourable 3-uniform hypergraphs the same is
proved there only assuming the $d$-to-1 Games Conjecture. Having no independent set of $\delta N$
vertices implies $\chi_f\ge1/\delta$. The integral analogue, $\chi\le2$ versus $\chi\ge C$ for every
constant $C$ on 3-uniform hypergraphs, is NP-hard by Dinur–Regev–Smyth (Combinatorica 2005); a
succinct version of that integral result would already give every constant ratio through
Corollary 5.4(1), with no fractional hypothesis. A succinct version of either would follow if the
corresponding reduction, composed with a PCP theorem for NEXP whose constraints are computable in
polynomial time, were carried out with polynomial-size circuit descriptions. **We have not verified
this, and Theorem 7.5 is stated only conditionally.**

**Proposition 7.6 (the limit of exact sources).** (a) Whether $\tau(\mathcal P)=1$ is decidable in
space polynomial in $|\mathcal P|$. (b) Let $L$ be NEXP-hard and $f$ a polynomial-time map from strings
to box presentations with $\tau(f(x))\le1$ for $x\in L$ and $\tau(f(x))\ge2$ for $x\notin L$. Then
$\mathsf{NEXP}=\mathsf{PSPACE}$. (c) Consequently, unless $\mathsf{NEXP}=\mathsf{PSPACE}$, every
reduction through Theorem 3.3 of the form "$\tau\le K$ on YES, $\tau\ge K+1$ on NO", with a
*constant* threshold $K$, has $K\ge2$, and its gap ratio is $\frac{\alpha+(K+1)\beta}{\alpha+K\beta}<\frac{K+1}{K}\le\frac32$. Corollary 4.6 is of
this form with $K=2$. (For an instance-dependent threshold $K(x)$, (b) applies verbatim to the
instances with $K(x)=1$ whenever these form a NEXP-hard subfamily.)

*Proof.* (a) $\tau=1$ iff $U$ is shareable iff for every $x\in X$ some $k\in[r]$ has $u\#x\in L(N_k)$
for all $u\in U$. Enumerate $x$, $k$, $u$ with counters of $L$, $\lceil\log_2(r+1)\rceil$ and $\ell$
bits, and test NFA membership in polynomial time. (b) $x\in L$ iff $\tau(f(x))=1$, decidable in
polynomial space by (a); so $L\in\mathsf{PSPACE}$, hence $\mathsf{NEXP}\subseteq\mathsf{PSPACE}$, and
$\mathsf{PSPACE}\subseteq\mathsf{NEXP}$ always. (c) $K=1$ is excluded by (b); the inequality is
$K(\alpha+(K+1)\beta)<(K+1)(\alpha+K\beta)$, i.e. $0<\alpha$. $\square$

So ratios $\ge3/2$ need sources with a genuine gap, "$\tau\le K$ versus $\tau\ge K'$" with
$K'\ge\frac32K$.

**Remark 7.7 (what powers can and cannot do).** By Lemma 7.4, $\tau(\mathcal P^{\otimes k})$ lies
between $\tau_f(\mathcal P)^k$ and $\tau(\mathcal P)^k$. The upper end is what a YES instance
($\tau\le a$) is guaranteed: $\tau(\mathcal P^{\otimes k})\le a^k$. The following shows that powers
amplify a gap exponentially only if the NO instances have $\tau_f>a$, which is exactly the
hypothesis of Theorem 7.5.

*Claim.* If $\tau_f(\mathcal P)\le a$, then $\tau(\mathcal P^{\otimes k})\le a^k(1+k\ell\ln2)$, and hence
$m(F[(\mathcal P^{\otimes k})^{(t)}])\le(1+k\ell\ln2)\bigl(\alpha+a^k\beta\bigr)$ for every padding $t$.
So against the YES bound $\alpha+a^k\beta$, the $k$-th power certifies a ratio of at most
$1+k\ell\ln2$ on NO instances with $\tau_f\le a$: polynomial in the instance size, not exponential.

*Proof.* (1) *Product covers.* Let $y$ be an optimal solution of the primal program of Definition 2.1
for $\mathcal P$; we may assume $y$ is supported on non-empty shareable sets. For non-empty shareable
$S_0,\dots,S_{k-1}\subseteq U$, the product $S_0\times\dots\times S_{k-1}$ has projections $S_j$, so it is
shareable in $\mathcal P^{\otimes k}$ by Lemma 7.4(b); distinct tuples give distinct products. Put
$y'_{S_0\times\dots\times S_{k-1}}:=\prod_jy_{S_j}$ and $y'=0$ elsewhere. For $u=u_0\cdots u_{k-1}\in U^k$,
$\sum_{T\ni u}y'_T\ge\prod_j\sum_{S\ni u_j}y_S\ge1$, and $\sum_Ty'_T=(\sum_Sy_S)^k=\tau_f(\mathcal P)^k$. So
$\tau_f(\mathcal P^{\otimes k})\le\tau_f(\mathcal P)^k\le a^k$. (2) *Integrality gap.* The shareable sets of
$\mathcal P^{\otimes k}$ form a family of subsets of $U^k$ that covers $U^k$ (singletons are shareable,
Lemma 2.2(a)) and whose members have size at most $d:=|U^k|=2^{k\ell}$. By Lovász's greedy bound
(L. Lovász, Discrete Math. 13, 1975; also Chvátal 1979), the least number of members covering the
ground set is at most $(1+\ln d)$ times the fractional optimum. Hence
$\tau(\mathcal P^{\otimes k})\le(1+k\ell\ln2)\,\tau_f(\mathcal P^{\otimes k})\le(1+k\ell\ln2)\,a^k$. (3) Padding
does not change $\tau$ (Lemma 3.5), and Theorem 3.3 gives
$m=\alpha+\tau\beta\le\alpha+(1+k\ell\ln2)a^k\beta\le(1+k\ell\ln2)(\alpha+a^k\beta)$. $\square$
 Our sources (Corollaries 4.2 and 4.6) certify only $\chi\ge4$ resp.
$\chi\ge3$ on NO instances and give no control of $\chi_f$. Moreover $\tau$ itself is not
multiplicative. Let $P_5$ be the graph presentation (Lemma 4.1, $\ell=3$) of $G=C_5+3K_1$, the 5-cycle
plus three isolated vertices, so $\tau(P_5)=\chi(G)=3$. By Lemmas 7.4(b) and 4.1, the shareable sets of
$P_5^{\otimes2}$ are the sets of pairs whose two projections are independent in $G$, i.e. the
independent sets of the OR-product $G\vee G$, in which distinct pairs $(a,b),(c,d)$ are adjacent iff
$a\sim c$ or $b\sim d$. So $\tau(P_5^{\otimes2})=\chi(G\vee G)=\chi(C_5\vee C_5)=8<9$. Here
$\chi(G\vee G)\ge\chi(C_5\vee C_5)$ because $C_5\vee C_5$ is an induced subgraph. Conversely, let $\phi$
fix $C_5$ and map the isolated vertices to one vertex of $C_5$; then $(a,b)\mapsto c(\phi(a),\phi(b))$
is a proper colouring of $G\vee G$ for every proper colouring $c$ of $C_5\vee C_5$, because every edge
of $G\vee G$ has an adjacent coordinate pair, which lies in $C_5$ and is fixed by $\phi$. The value
$\chi(C_5\vee C_5)=8$ is computed exactly by the check script (SAT: 7 colours unsatisfiable,
8 satisfiable).

---

## 8. Computational validation

Script: `code/verify/open2_check.py` (parts `table box graph slot hyper circuit det product`;
`python3 code/verify/open2_check.py all` runs everything in about 35 seconds on one core). Everything
is exact.

| part | what is checked | result |
|---|---|---|
| `table` | Lemma 3.2 for 28 random box presentations ($\ell\le3$, $L\le3$, $r\le4$) whose NFAs mix path NFAs with random NFAs (cycles, several initial and final states, $\#$ anywhere): the output of **every** string of $L_I(F[\mathcal P])$ and the crash set, by a product of the subset construction with the predicted shape automaton | all agree |
| `box` | Theorem 3.3 on 54 random presentations ($\tau\in\{1,2,3,4\}$): exact SAT minimum $=\alpha+\tau\beta$ with $\tau$ by brute force; $F'_g$ of Lemma 3.4 is deterministic, of that size, and simulates; Proposition 7.3: exact maximum clique $=\alpha+\omega_2\beta$. Two structured instances with $\tau>\omega_2$ (slot presentations of $K_4^{(3)}$ and of "star + triple"): $m=18$ vs fooling bound $15$, $m=21$ vs $18$, both exact | all agree |
| `graph` | Corollary 4.2 / Lemma 4.1 on 16 (graph, padding) pairs with 2 and 4 vertices, $t\in\{0,1\}$, $\chi\in\{1,\dots,4\}$: answer sets, $\tau=\chi$, exact minimum $=2^{\ell+1}+3+\chi(2^{\ell+t}-1)$ | all agree |
| `slot` | Lemma 4.3: $\tau=\chi(H)$ on 300 random 4-vertex hypergraphs with edges of sizes 2–4; Theorem 3.3 at filter level on 6 of them | all agree |
| `hyper` | Lemma 4.5 for $\ell=1,2$ (19 conflict relations, 12 YES and 7 NO, incl. $K_4$, $C_4$): the NFAs $N_1,\dots,N_4$ built from the text accept exactly the slot sets on **all** $(a,\mathrm{pos})$; $\tau\le2$ iff 3-colourable; $\tau\ne1$ always | all agree |
| `circuit` | Lemma 5.2 for 12 random circuits ($n=1$): NFA sets equal the intended sets on all $(v,\mathrm{pos})$; $\tau=\chi$ | all agree |
| `det` | Proposition 6.1 on all 47 graphs with 2–5 vertices and at least one edge (up to isomorphism) and on the Grötzsch graph: $m(D_G)=\chi+3$, fooling bound $=\omega+3$ ($7$ vs $5$ for Grötzsch) | all agree |
| `product` | Lemma 7.4: the NFA presentation of $\mathcal P^{\otimes k}$ ($k=2,3$) has exactly the intended answer sets; $\tau(\mathcal P)\le\tau(\mathcal P^{\otimes k})\le\tau(\mathcal P)^k$ on 30 random instances; Theorem 3.3 for $F[\mathcal P^{\otimes2}]$ on 4 of them (exact minimum); $\chi(C_5\vee C_5)=8$ by SAT | all agree |

The exact minima come from `code/minimize.py` (SAT with clique symmetry breaking; every witness is
re-verified as a simulator). The structured instances are the ones where the solver must prove a
lower bound strictly above the clique bound, i.e. where Claim 2 of Theorem 3.3, and not the
fooling-set argument, is what is being tested.

---

## 9. Scope: what is proved, what is not

**Proved here** (complete proofs above): Lemmas 1.3, 1.4; Lemma 2.2; Lemma 3.2, Theorem 3.3, Lemmas
3.4–3.6; Lemma 4.1, Corollary 4.2; Lemmas 4.3–4.5, Corollary 4.6, Theorem 4.7 (= Theorem 1); Lemma 5.2,
Theorem 5.3, Corollary 5.4; Proposition 6.1, Corollary 6.2 (given Zuckerman's theorem); Propositions
7.1–7.3, Lemma 7.4, Theorem 7.5 *as a conditional statement*, Proposition 7.6.

**Used from elsewhere:** the paper's Fact `fact:py` (Papadimitriou–Yannakakis), Lemma `lem:source`,
Theorem `thm:nexp`, Proposition `prop:pspace-upper`, `lem:det`, `lem:incomp`, `cor:clique`; the
deterministic and nondeterministic time hierarchy theorems; LP duality; Zuckerman's theorem (for §6
only); Lovász's greedy bound on the integrality gap of set cover (for the Claim in Remark 7.7 only);
Theorem B of `proofs/open1_binary.md` (for Remark 4.8 only).

**Not proved, and not claimed:**
1. NEXP-hardness of approximation within any constant $\ge3/2$. By Proposition 7.6 this needs a source
   with a genuine gap (e.g. succinct versions of PCP-based hypergraph-colouring hardness); Theorem 7.5
   shows that a *fractional* gap would already give $2^{n^c}$.
2. The hypothesis of Theorem 7.5 (see the paragraph after it).
3. Any non-trivial polynomial-space approximation algorithm: the best known ratio is
   $\max(1,(2^{|V|}-1)/(p(n)+1))$ for any polynomial $p$ (Proposition 7.2), against the lower bound
   $3/2$ (which holds unless $\mathsf{NEXP}=\mathsf{PSPACE}$).
4. Novelty of Corollary 6.2 (Remark 6.3).

**Relation to the paper.** The paper's remark at the end of §4.5 ("it says nothing about approximation") and
open problem 2 are answered for constant factors: approximating the minimum within any factor below
$3/2$ is NEXP-hard, impossible in polynomial time unconditionally, and possible in polynomial space only
if $\mathsf{NEXP}=\mathsf{PSPACE}$. Theorem 3.3 replaces the additive one-state gap of the main reduction
by an exact affine identity in which the number of answer tables appears with an exponentially large
coefficient; this is what makes the gap multiplicative, and it is also why any future result on
succinct (hyper)graph colouring transfers (Corollary 5.4).
