# Fixed budgets k: ETH-tight bounds and what the hardness depends on

> **Supports:** theory paper Thm 10.1 (§10.1) and Lemma 2.2 (`Param.lean`).
>
> **Read the paper first;** this is the working report behind it, written during the research rounds
> (see [`docs/PROCESS.md`](../../docs/PROCESS.md)). The `refute*/` subfolders hold the checking agents' reports.
>
> **Internal labels used below:** Theorems A–D and T = Thm 10.1.
>
> `pfdm.tex` is the project's earlier report, which is not included; its labels map to the theory paper as in [`../INDEX.md`](../INDEX.md#labels-of-the-earlier-report-pfdmtex).

*Original title of the working report:* Fine-grained complexity of PFDM: what the hardness depends on

Track `param`, deepened version. This file supersedes `param.md` in this folder. It is
self-contained: definitions, statements, complete proofs, the commands that produce the
computational evidence, the literature I checked, and a hostile self-review.

Code. Old code is in this folder (`pfdm.py`, `constructions.py`, `tests.py`, `test_so3.py`,
`test_pipeline.py`, `scale_col.py`). New code is in `deep2/`. Lean is in `lean/Param.lean`. All of it
was written from scratch for this track. Paths are relative to
`supplement/fixed-k`.

---

## 0. Summary

**What changed in this deepening.** The three refuters agreed that the earlier headline was
*correct but misleading*. That headline said exact minimization costs $2^{2^{\Theta(|V|)}}$ in the
size of the world model, and that one bit of memory already costs that much. The hard instances
always had an observation alphabet of size $|Y|=2^{\Theta(|V|)}$. I asked what the right parameter
is and obtained an ETH-tight answer.

**Main new result (Theorem T).** Fix the size bound $k\ge2$ of the estimator. Then deciding
$\min(F)\le k$ takes
$$2^{\Theta(|Y|)+\Theta(|V|)}\cdot\mathrm{poly}(n)$$
under ETH. In detail:

* **(A)** For every $k$ there is an exact algorithm with running time
  $k^{k|Y|}\cdot O(kD|Y||C|)+O(D|Y|n)$, where $D=|\mathrm{Reach}(F)|\le2^{|V|}$.
  Its correctness lemma is machine-checked in Lean.
* **(B)** Under ETH there is no $2^{o(|Y|)}\mathrm{poly}(n)$ algorithm, even on instances with
  $|V|=O(\log|Y|)$.
* **(C)** Under ETH there is no $2^{o(|V|)}\mathrm{poly}(n)$ algorithm, even over the binary alphabet
  $|Y|=2$, for acyclic filters with one initial vertex.

For $k=1$ the cost is $2^{\Theta(|V|)}$ with no dependence on $|Y|$.

**Consequences.**

* **Where the double exponential comes from.** The doubly exponential bounds in $|V|$
  (Theorems 7 and 8) are exactly the $2^{\Theta(|Y|)}$ alphabet cost, on instances with
  $|Y|=2^{\Theta(|V|)}$. By Theorem A this is unavoidable. On any class with $|Y|=2^{o(|V|)}$, every
  fixed $k$ is solvable in $2^{2^{o(|V|)}}\mathrm{poly}(n)$. For a constant number of observations it
  is solvable in $2^{O(|V|)}\mathrm{poly}(n)$, which is linear in $D$.
* **Bounded alphabets.** For $|Y|=O(1)$ and arbitrary $k$, the problem (NEXP-complete in general) is
  solvable in $2^{O(D\log D)}\mathrm{poly}(n)$. This answers, for bounded alphabets, my own earlier
  open question (2), which asked for $2^{O(D\log D)}$ instead of $2^{D^2}$.
* **Deterministic input** (DFA consistency with don't-cares). The problem is FPT in $(k,|Y|)$ with
  running time $k^{k|Y|}\mathrm{poly}(n)$. Neither parameter can be dropped:
  * $k=2$ is NP-hard with no $2^{o(|Y|)}$ algorithm (Theorem 3).
  * $|Y|=2$ is NP-hard with no $2^{o(k)}$ algorithm (Theorem D).

**Robotics reading.** For a robot with few distinct observations and a small target estimator,
exact minimization of a nondeterministic world model is *singly* exponential in the model, and
linear in the number $D$ of reachable belief states. The algorithm is brute force over
$k^{k|Y|}$ candidate estimators followed by one product sweep over $\Det(F)$, and under ETH this
cannot be improved substantially. The expensive regime is a large observation alphabet, and that
cost is $2^{\Theta(|Y|)}$, not $2^{2^{|V|}}$.

**Honest significance.** This is a clarifying and corrective result, not a breakthrough. The
algorithm is brute force. The binary-alphabet lower bound transfers a 3-colouring gadget of
Fernau and Krebs (2017), built for NFA universality. The padding and Bin tools are elementary or
come from the team paper. What is new, as far as I could check, is the complete ETH-tight
two-parameter picture for PFDM, and the correction of the earlier "doubly exponential in model
size" message.

**Results table.** Old results are kept, with the refuters' corrections applied.

| # | statement (short) | status |
|---|---|---|
| A | time $k^{k\lvert Y\rvert}\cdot O(kD\lvert Y\rvert\lvert C\rvert)$ + Det; Lean: `pfdmDec_iff_fin` | proved, Lean-checked core |
| B | fixed $k\ge2$: no $2^{o(\lvert Y\rvert)}\mathrm{poly}(n)$ (ETH), also with $\lvert V\rvert=O(\log\lvert Y\rvert)$ | proved |
| C | fixed $k\ge1$: no $2^{o(\lvert V\rvert)}\mathrm{poly}(n)$ (ETH), $\lvert Y\rvert=2$, acyclic | proved |
| T | fixed $k\ge2$: $2^{\Theta(\lvert Y\rvert+\lvert V\rvert)}$; $k=1$: $2^{\Theta(\lvert V\rvert)}$ | proved (A+B+C) |
| W | $\lvert Y\rvert=2^{o(\lvert V\rvert)}$ implies $2^{2^{o(\lvert V\rvert)}}$ (so Thms 7 and 8 need huge alphabets) | proved |
| D | deterministic input over $\{a,b\}$: $k^{2k}\mathrm{poly}$, no $2^{o(k)}\mathrm{poly}$ (ETH) | proved |
| P | padding on an existing letter: $\min\mapsto\min+1$ | proved, Lean-checked |
| R | barrier: no poly-time reduction gives $2^{2^{\lvert V\rvert^\varepsilon}}$ bounds with $\lvert Y\rvert,\lvert C\rvert$ small, unless NP $\subseteq$ coNP/poly | proved (remark) |
| 3,4,5,Prop2 | fixed-$k$ NP-hardness for deterministic, SSO and single-output inputs (corrected scope) | proved; novelty of k=2/3 uncertain (FHV15) |
| 6 | Compression Theorem (edge case fixed; new evidence in the compressive regime) | proved; Claim A Lean-checked |
| 7,8 | $2^{2^{\Omega(\lvert V\rvert)}}$ lower bounds, *on instances with $\lvert Y\rvert=2^{\Theta(\lvert V\rvert)}$* | proved (restated) |
| 9 | approximation within $2^{(1-\varepsilon)\lvert V\rvert}$ is NP-hard (a re-parametrisation of Zuckerman) | proved (downgraded) |

---

## 1. Definitions and facts used

A filter is $F=(V,V_0,Y,\tau,C,c)$ with $\tau(v,y)\subseteq V$ and $\emptyset\ne c(v)\subseteq C$.
For $s\in Y^*$, $V_F(s)$ is the set of vertices reached from $V_0$ along $s$.
$\LI(F)=\{s:V_F(s)\ne\emptyset\}$ and $C(F,s)=\bigcup_{v\in V_F(s)}c(v)$.
$\mathrm{Reach}(F)=\{V_F(s):s\in\LI(F)\}$ and $D=D(F)=|\mathrm{Reach}(F)|\le 2^{|V|}-1$.
$\mathrm{post}(S,y)=\bigcup_{v\in S}\tau(v,y)$.

A deterministic filter $F'$ (one initial state, at most one $y$-successor per state) output
simulates $F$ if $\LI(F)\subseteq\LI(F')$ and $c'(\delta'(s))\subseteq C(F,s)$ for all
$s\in\LI(F)$. $\min(F)$ is the least number of states of such an $F'$. $n$ is the input length.
Since the encoding lists all of $V$, $Y$, $C$, $n\ge|V|+|Y|+|C|$.

Facts used:

* **Determinization** (paper): $\min(F)\le D(F)$.
* **Merging lemma** (paper): one fresh initial vertex can replace $V_0$ without changing
  $\LI$ or $C(F,\cdot)$.
* **$(\star)$**: in a deterministic filter, $\delta(s)=\delta(t)$ implies $\delta(sw)=\delta(tw)$.

ETH facts (all standard):

* **(E1)** [Impagliazzo–Paturi–Zane 2001] 3-SAT with $N$ variables has no $2^{o(N)}$ algorithm.
  With sparsification, the same holds for $M=O(N)$ clauses. With variable splitting, it also holds
  when every variable occurs at most 3 times.
* **(E2)** For every fixed $q\ge3$, $q$-colouring of $N$-vertex graphs with $O(N)$ edges has no
  $2^{o(N)}$ algorithm (Cygan et al., *Parameterized Algorithms*, Thm. 14.6, for $q=3$; for
  $q>3$ add $q-3$ universal vertices).
* **(Z)** [Zuckerman 2007] For every $\varepsilon>0$, distinguishing $\chi\le N^\varepsilon$ from
  $\chi\ge N^{1-\varepsilon}$ is NP-hard.

---

## 2. Theorem A: the alphabet-sensitive exact algorithm

**Lemma A1 (complete single-output form; Lean: `pfdmDec_iff_completeSim`, `pfdmDec_iff_fin`).**
For every specification $S$ (in particular $S=(\LI(F),C(F,\cdot))$) and every $k$, the
following are equivalent:

1. some deterministic filter with $\le k$ states output simulates $S$;
2. there are a *complete* transition function $\delta:[k]\times Y\to[k]$, a state $q_0$ and *one*
   colour $\mathrm{col}(q)\in C$ per state such that $\mathrm{col}(\delta^*(q_0,s))\in C(F,s)$ for all
   $s\in\LI(F)$.

*Proof.* (2⇒1): the DFA $([k],q_0,\delta,q\mapsto\{\mathrm{col}(q)\})$ is a deterministic filter.
Its language is $Y^*\supseteq\LI(F)$, and its output on $s$ is $\{\mathrm{col}(\delta^*(q_0,s))\}\subseteq C(F,s)$.

(1⇒2): let $F'$ be deterministic with state set $Q$, $|Q|\le k$, initial state $v_0$.
Define $\delta(v,y)$ as the unique $y$-successor of $v$ if it exists, and $v$ otherwise. Define
$\mathrm{col}(v)$ as any element of $c'(v)$. We show by induction along $s\in\LI(F)$ that
$V_{F'}(s)=\{\delta^*(v_0,s)\}$:

* Prefixes of $s$ lie in $\LI(F)\subseteq\LI(F')$.
* $V_{F'}(sy)=\mathrm{post}(\{\delta^*(v_0,s)\},y)$ is non-empty and a singleton (determinism),
  so the successor exists and equals $\delta(\delta^*(v_0,s),y)$.

Hence $\mathrm{col}(\delta^*(v_0,s))\in c'(\delta^*(v_0,s))\subseteq C(F,s)$.

Finally, embed $Q$ into $[k]$ by an injection $e$ with left inverse $g$. Set
$\delta_k(x,y)=e(\delta(g(x),y))$, initial state $e(v_0)$ and $\mathrm{col}_k=\mathrm{col}\circ g$.
Then $\delta_k^*(e(v_0),s)=e(\delta^*(v_0,s))$. $\square$

**Theorem A.** $\min(F)\le k$ can be decided in time
$$O\big(D|Y|n\big)+\min(k,D)^{\,\min(k,D)\cdot|Y|}\cdot O\big(\min(k,D)\cdot D\cdot|Y|\cdot|C|\big).$$

*Algorithm* (`deep2/enum_alg.py`):

1. Compute $\Det(F)$ by breadth-first search over sets. If $k\ge D$, answer yes.
2. Otherwise, by Lemma A1 with $q_0=0$ (rename the states), enumerate all
   $\delta:[k]\times Y\to[k]$.
3. For each $\delta$, explore the pairs $(S,q)$ reachable from $(V_0,0)$ in
   $\Det(F)\times\delta$. There are at most $kD$ pairs, each with $|Y|$ successors.
4. Compute, for every state $q$, $A_q=\bigcap\{C(S):(S,q)\text{ reached}\}$. Answer yes iff some
   $\delta$ gives $A_q\neq\emptyset$ for every $q$ that occurs.

*Correctness.* The pairs reached are exactly $\{(V_F(s),\delta^*(0,s)):s\in\LI(F)\}$, by
induction on $|s|$. So condition (2) of Lemma A1 holds for $\delta$ iff every $A_q$ is non-empty:
choose $\mathrm{col}(q)\in A_q$, and choose anything for states that do not occur. $\square$

**Corollaries.**

* **(A-i)** Fixed $k$ and $|Y|=O(1)$: time $O(D\,n)\le2^{|V|}\mathrm{poly}(n)$. This is linear in $D$.
* **(A-ii)** Deterministic input ($D\le|V|$): time $k^{k|Y|}\mathrm{poly}(n)$. So the problem is FPT in $(k,|Y|)$.
* **(A-iii)** $|Y|=O(1)$ and arbitrary $k$: time $2^{O(D\log D)}\mathrm{poly}(n)$, against
  $2^{D\min(k,D)}$ from Theorem 1 below.
* **(A-iv)** Arbitrary input and $k$: time $\le 2^{\min(D\min(k,D),\ \min(k,D)|Y|\log_2\min(k,D))}\mathrm{poly}(n)$,
  taking the better of Theorem 1 and Theorem A.

**Theorem 1 (cover enumeration, from `param.md`).** Time $2^{D\min(k,D)}\mathrm{poly}(n,D)$.

*Proof.* A $k$-state simulator gives families $\mathcal S_j=\{V_F(s):\delta(s)=j\}$, and
conversely (Lemma 1 of `param.md`): $\bigcap_{S\in\mathcal S_j}C(S)\ne\emptyset$, and for each
$j,y$ the non-empty $y$-posts of $\mathcal S_j$ lie in one $\mathcal S_{j'}$. Enumerate $k$-tuples
of subsets of $\mathrm{Reach}(F)$. $\square$

---

## 3. Lower bounds: alphabet size and model size separately

### 3.1 Padding with an existing letter

**Lemma P (Lean: `pfdmDec_pad_iff`).** Let $F$ satisfy $V_0\ne\emptyset$. Let $y_0\in Y$ be any
letter (not necessarily fresh), and let $\#\notin C$ be a fresh colour. Add a vertex $\iota$ with
$c(\iota)=\{\#\}$, make $\iota$ the only initial vertex, and add the transitions
$\iota\xrightarrow{y_0}v$ for all $v\in V_0$. Then $\min(F')=\min(F)+1$. $F'$ has the same
alphabet, one more vertex and one more colour, and it is deterministic, acyclic or a tree if $F$ is.

*Proof.* $\LI(F')=\{\varepsilon\}\cup y_0\LI(F)$, $C(F',\varepsilon)=\{\#\}$ and
$C(F',y_0t)=C(F,t)\not\ni\#$.

($\ge$) Take a simulator in the form of Lemma A1 on state set $Q'$. Then
$\mathrm{col}(q_0')=\#$, so no string $y_0t$ with $t\in\LI(F)$ ends in $q'_0$. The states other
than $q'_0$ therefore carry a simulator of $F$:

* initial state $\delta'(q_0',y_0)$;
* a transition leading into $q_0'$ is redirected arbitrarily, since it is never used by a run of
  a string of $\LI(F)$;
* this simulator has $|Q'|-1$ states.

($\le$) Given a simulator of $F$, add a state $\hat\iota$ with colour $\#$ and
$\delta(\hat\iota,y)=q_0$ for all $y$. $\square$

(`param.md`'s Lemma 5 used a fresh letter. This version keeps $|Y|$ unchanged, which matters
below.)

### 3.2 Theorem B: alphabet lower bound

**Theorem B.** Assume ETH and fix $k\ge2$. No algorithm decides $\min(F)\le k$ in time
$2^{o(|Y|)}\mathrm{poly}(n)$. This holds in each of the following cases:

* **(i)** On deterministic trees: for $k=2$, depth 3 with colours $\{+\},\{-\},\{+,-\}$
  (Theorem 3); for $k\ge3$, depth 2 with two colours (Lemma 4 and (E2)).
* **(ii)** On nondeterministic filters with $|V|=O(\log|Y|)$ and one initial vertex, so that the
  $2^{|V|}$ factor of Theorem A is polynomial: for $k=2$, two colours (Theorem 7); for $k\ge3$,
  acyclic with two colours (Theorem 8).

*Proof.*

* (i), $k=2$. Theorem 3 maps an $N$-variable formula to a tree with $|Y|=3N+1$ and
  $n=\mathrm{poly}(N)$, with $\min\le2$ iff the formula is satisfiable. A
  $2^{o(|Y|)}\mathrm{poly}(n)$ algorithm would decide 3-SAT in $2^{o(N)}$ time, contradicting (E1).
  Sparsification is not needed here.
* (i), $k\ge3$. Lemma 4 on a sparse graph gives $|Y|=N+|E|=O(N)$ and $\min=\chi$; use (E2).
* (ii) is Theorems 7 and 8 below: there $|Y|=\Theta(N)$ and $|V|=O(\log N)$, and the lower bound is
  $2^{\Omega(N)}$. $\square$

### 3.3 Theorem C: model-size lower bound over a binary alphabet

**The ternary 3-colouring filter** (the gadget of Fernau–Krebs 2017 for NFA universality,
rebuilt and re-proved here). Let $G=([n],E)$ be a graph and let $\Sigma=\{a,b,c\}$ be the
alphabet. Write each edge as $\{i,j\}$ with $i<j$. The filter $H_G$ has:

* *Vertices:* a chain $q_1,\dots,q_n$; a vertex $s$; countdown vertices $x_d$ for $x\in\Sigma$ and
  $1\le d\le n-1$; and a vertex $f$.
* *Initial vertex:* $q_1$.
* *Colours:* $c(s)=\{\mathsf b\}$; every other vertex has colour $\{\mathsf g\}$.
* *Transitions:*
  * $q_i\xrightarrow{\sigma}q_{i+1}$ for $i<n$ and $q_n\xrightarrow{\sigma}s$, for all $\sigma\in\Sigma$;
  * $q_i\xrightarrow{x}x_{j-i}$ for every edge $\{i,j\}$ and every $x\in\Sigma$;
  * $x_d\xrightarrow{\sigma}x_{d-1}$ for $d\ge2$ and all $\sigma$;
  * $x_1\xrightarrow{x}f$ (only on its own letter);
  * $f\xrightarrow{\sigma}f$ for all $\sigma$.

$|V(H_G)|=4n-1$.

*Acyclic variant:* replace $f$ by a chain $\varphi_1\to\dots\to\varphi_n$ on all letters, with
$x_1\xrightarrow{x}\varphi_1$. Then $|V|=5n-2$.

**Lemma C1.** $\min(H_G)=1$ iff $G$ is not 3-colourable. The same holds for the acyclic variant.

*Proof.* For $m\le n$ and every $w\in\Sigma^m$:

* $q_{m+1}\in V(w)$ if $m<n$; $s\in V(w)$ if $m=n$; and $s$ has no transitions.
* $x_d\in V(w)$ iff there is an edge $\{i,j\}$ with $i\le m<j$, $w_i=x$ and $d=j-m$. (The token
  enters at step $i$ with value $j-i$ and decreases by one per step.)
* $f\in V(w)$ iff some edge $\{i,j\}$ with $j\le m$ has $w_i=w_j$. (The token reaches $x_1$ after
  step $j-1$, and moves to $f$ at step $j$ iff $w_j=x=w_i$. Afterwards $f$ persists. In the acyclic
  variant, $\varphi_{m-j+1}$ is present at step $m\le n$.)

So every reachable set of a word of length $<n$ contains $q_{m+1}$ (green). At length $n$ the set
is $\{s\}$ or $\{s,f\}$ (countdowns have expired). Longer words reach only $\{f\}$-type sets or
$\emptyset$.

The only reachable set without $\mathsf g$ is therefore $\{s\}$, reached by $w$ iff $w$ is a proper
3-colouring. The initial set $\{q_1\}$ lacks $\mathsf b$. By Lemma A1 with $k=1$, $\min=1$ iff
$\bigcap_{S\in\mathrm{Reach}}C(S)\neq\emptyset$, and this holds iff the green constant estimator
works, iff no proper colouring exists. $\square$

**Lemma C2 (binary encoding for $k=1$).** Let $F$ be over $Y$ with $|Y|\ge2$. Let
$L=\lceil\log_2|Y|\rceil$ and let $\mathrm{code}:Y\to\{0,1\}^L$ be injective. For each vertex $v$
fix a default $d(v)\in\{\text{die},\text{loop}\}$. Let $N(v)$ be the set of letters with
$\tau(v,y)\ne\emptyset$ (resp. $\tau(v,y)\neq\{v\}$), i.e. the non-default letters. Let $y^*$ be a
new letter that acts on every vertex by its default, and put $F^*=F+y^*$.

The binary filter $F_2$ has:

* *Vertices:*
  * boundary copies $\bar v$ of all $v$, with colour $c(v)$;
  * trie nodes $(v,p)$ for every proper non-empty prefix $p$ of a code in $\mathrm{code}(N(v))$;
  * for loop-default $v$, skip nodes $(v,\mathrm{skip},m)$, $1\le m\le L-1$.

  Trie and skip nodes get the colour set $C$.
* *Transitions:* from $\bar v$ ($=(v,\varepsilon)$) or $(v,p)$, on bit $b$:
  * if $pb=\mathrm{code}(y)$ with $y\in N(v)$, go to $\{\bar u:u\in\tau(v,y)\}$;
  * else if $pb$ is a proper prefix of such a code, go to $(v,pb)$;
  * else ("off the trie"): for die-default, no transition; for loop-default, go to
    $(v,\mathrm{skip},L-|pb|)$, or to $\bar v$ if $|pb|=L$.
  * $(v,\mathrm{skip},m)$ goes on both bits to $(v,\mathrm{skip},m-1)$, and $(v,\mathrm{skip},1)$ to $\bar v$.
* *Initial set:* $\{\bar v: v\in V_0\}$.

Then the information states of $F_2$ at block boundaries are exactly the copies
$\overline{V_{F^*}(w)}$, for $w$ ranging over the words over the set $\hat Y$ of *realised*
letters, with $Y\subseteq\hat Y\subseteq Y\cup\{y^*\}$. In particular, if
$\bigcap_{S\in\mathrm{Reach}(F^*)}C(S)=\bigcap_{S\in\mathrm{Reach}(F)}C(S)$, then
$\min(F_2)=1\iff\min(F)=1$. Moreover
$|V(F_2)|\le\sum_v\big(1+(L-1)|N(v)|+(L-1)[d(v)=\text{loop}]\big)$.

*Proof.* From $\bar v$, a path of $j<L$ bits ends in a trie or skip node of $v$, and a path of
exactly $L$ bits ends in boundary vertices. Reading a block $\beta\in\{0,1\}^L$ from $\bar v$:

* it leads to $\{\bar u:u\in\tau(v,y)\}$ if $\beta=\mathrm{code}(y)$ with $y\in N(v)$;
* otherwise the run leaves the trie and performs the default.

Define $\hat y(\beta)=y$ if $\beta=\mathrm{code}(y)$, and $\hat y(\beta)=y^*$ otherwise. If $y$ is a
default letter of $v$, then $\tau(v,y)$ is the default action. So in all cases block $\beta$ acts
on $\bar v$ as $\hat y(\beta)$ acts on $v$ in $F^*$. By induction,
$V_{F_2}(\beta_1\cdots\beta_m)=\overline{V_{F^*}(\hat y(\beta_1)\cdots\hat y(\beta_m))}$.
Every non-empty set reached in the middle of a block consists of trie and skip nodes and has all
colours.

Every block is the code of a letter of $Y$ or an invalid block, so the realised letters $\hat Y$
are $Y$, plus $y^*$ if $|Y|<2^L$. Hence the boundary sets are as claimed, and
$\mathrm{Reach}(F)\subseteq\{\text{boundary sets}\}\subseteq\mathrm{Reach}(F^*)$ (up to the
bar). Mid-block sets contribute $C$ to the intersection, so
$\bigcap_{\mathrm{Reach}(F)}C\supseteq\bigcap_{\mathrm{Reach}(F_2)}C\supseteq\bigcap_{\mathrm{Reach}(F^*)}C$.
Under the hypothesis all three are equal, and Lemma A1 for $k=1$ ($\min=1$ iff the intersection
is non-empty) gives the claim. $\square$

For $H_G$ with codes $a=00$, $b=01$, $c=10$: $f$ loops by default and all other vertices die by
default. $y^*$ (the block $11$) kills everything except $f$. So $\mathrm{Reach}(H_G^*)$ adds only
sets $\subseteq\{f\}$, which are green, and $\min(H_G^*)=1$ iff $\min(H_G)=1$. Counting the trie
nodes exactly gives $|V(H_{G,2})|=12n-9$, and $15n-13$ for the acyclic variant. This matches the
code: `deep2/fk.py`, size table in §7.

**Theorem C.** Assume ETH. For every fixed $k\ge1$ there is no algorithm deciding $\min(F)\le k$
in time $2^{o(|V|)}\mathrm{poly}(n)$, even for acyclic filters over $Y=\{0,1\}$ with one initial
vertex, $k+1$ colours and $O(|V|)$ transitions.

*Proof.* Start from a sparse graph (E2). Build $H_{G,2}$ (acyclic), and apply Lemma P $k-1$ times
with the existing letter $y_0=0$. Then $\min\le k$ iff $G$ is not 3-colourable, and
$\min\ge k+1$ otherwise. $|V|\le15n+k$ and $n_{\text{input}}=O(n)$. A $2^{o(|V|)}$ algorithm would
decide 3-colourability in $2^{o(n)}$ time. $\square$

**Theorem T (ETH-tight two-parameter bound).** Fix $k\ge2$.

* By Theorem A, $\min(F)\le k$ is decidable in time $2^{k\log_2k\cdot|Y|}\cdot2^{|V|}\cdot\mathrm{poly}(n)$.
* Under ETH there is no algorithm with running time $2^{o(|Y|+|V|)}\mathrm{poly}(n)$. On the family
  of Theorem B(ii), $|V|=O(\log|Y|)$, so such an algorithm would be $2^{o(|Y|)}\mathrm{poly}(n)$. On
  the family of Theorem C, $|Y|=2$, so it would be $2^{o(|V|)}\mathrm{poly}(n)$.
* For $k=1$: time $O(D|Y|n)\le 2^{|V|}\mathrm{poly}(n)$, and no $2^{o(|V|)}\mathrm{poly}(n)$
  algorithm, even for $|Y|=2$.

**Corollary W (where the double exponential lives).** Fix $k$. On every class of instances with
$|Y|\le2^{g(|V|)}$ where $g(m)=o(m)$, $\min(F)\le k$ is decidable in
$2^{2^{o(|V|)}}\mathrm{poly}(n)$. If $|Y|=O(1)$, it is decidable in $2^{O(|V|)}\mathrm{poly}(n)$.
Hence the $2^{2^{\Omega(|V|)}}$ lower bounds of Theorems 7 and 8 must use $|Y|=2^{\Omega(|V|)}$.

*Proof.* $k^{k|Y|}=2^{k\log k\cdot2^{o(|V|)}}=2^{2^{o(|V|)}}$. $\square$

### 3.4 Theorem D: binary deterministic input, parameter $k$

**Theorem D.** For deterministic $F$ over $\{a,b\}$, $\min(F)\le k$ is decidable in time
$k^{2k}\mathrm{poly}(n)$. Under ETH there is no $2^{o(k)}\mathrm{poly}(n)$ algorithm, even for
deterministic acyclic filters over $\{a,b\}$ with colour sets $\{+\},\{-\},\{+,-\}$.

*Proof.* The upper bound is Theorem A with $D\le|V|$.

For the lower bound, let $T_\varphi$ be the tree of Theorem 3, with $|Y|=3N+1$ and
$\min(T_\varphi)=2$ iff $\varphi$ is satisfiable (otherwise $\ge3$). Apply the paper's
construction $\Bin$ (the earlier report `pfdm.tex`, Construction `con:bin`, Theorem `thm:B`; now the theorem on Bin in the theory paper) with
$\gamma_0=+$, $\gamma_1=-$. It gives $\min(\Bin(T))=(|Y|+1)\min(T)+1$.

$\Bin(T)$ is deterministic:

* (B1) and (B2) give one $a$-successor per vertex;
* (B3) gives at most one $b$-successor at phases $j\le m-2$, since $T$ is deterministic;
* (B4) is used only at phase $m-1$, where (B3) does not apply;
* there is one initial vertex.

$\Bin(T)$ is acyclic because $T$ is (paper). With $k=2(3N+2)+1=6N+5$, $\varphi$ is satisfiable iff
$\min(\Bin(T))\le k$. The instance has polynomial size. A $2^{o(k)}\mathrm{poly}(n)$ algorithm would
decide 3-SAT in $2^{o(N)}$ time. $\square$

The gap between $2^{\Omega(k)}$ and $2^{O(k\log k)}$ is open.

### 3.5 A barrier for doubly exponential bounds over small alphabets

**Remark R.** Fix $c$ and $\varepsilon>0$. Suppose a polynomial-time many-one reduction maps
3-CNF formulas $\varphi$ to PFDM instances $(F,k)$ with $|Y|\le c$, $|C|\le|V|^c$ and
$|V|\le(\log|\varphi|)^{1/\varepsilon}$. Then NP $\subseteq$ coNP/poly. So, unless
NP $\subseteq$ coNP/poly, no "no $2^{2^{|V|^\varepsilon}}$" lower bound for bounded alphabets and
polynomially many colours can be proved by a polynomial reduction from 3-SAT.

For fixed $k$ such bounds are false unconditionally, by Corollary W. The remark concerns
unbounded $k$, where the problem is NEXP-complete.

*Proof.* WLOG $k\le2^{|V|}$, since otherwise the answer is a constant. The output then has
$O(|V|^2c+|V|^{c+1}+|V|)=\mathrm{polylog}|\varphi|$ bits. Given $t$ formulas of size $\le s$:

1. Remove duplicates; at most $2^{O(s)}$ distinct formulas remain.
2. Form their disjunction as a 3-CNF of size $O(ts\log t)$, using selector variables.
3. Apply the reduction.

This compresses OR-SAT to $\mathrm{polylog}(2^{O(s)}s)=\mathrm{poly}(s)$ bits. By Fortnow–Santhanam
(JCSS 2011), this implies NP $\subseteq$ coNP/poly.

If the reduction is only defined on sparse or bounded-occurrence formulas, as ETH arguments
use, the composition still works. The disjunction has $O(ts)$ clauses on $\Omega(t+\sum N_i)$
variables, and adding unused variables makes $M\le N$. Every variable can be split into copies
linked by an implication cycle, which gives bounded occurrence with a linear blow-up. All of
this is polynomial time and preserves satisfiability. $\square$

---

## 4. Fixed $k$: NP-hardness on deterministic and SSO inputs (corrected scope)

Inputs in this section are deterministic filters. A deterministic tree filter is a
DFA-consistency sample: $\{+\}$ marks a positive example, $\{-\}$ a negative one, and $\{+,-\}$ an
unlabelled prefix.

**Proposition 2 ($k\le2$ for SSO).** Let $F$ be SSO: $|C(F,s)|=1$ for all $s\in\LI(F)$. Then
$\min(F)\le2$ is decidable in polynomial time.

Membership in SSO is itself decidable in polynomial time, so this is not a promise problem: $F$
is not SSO iff some reachable pair $(u,v)$ in the pair graph over $V_0\times V_0$ has
$c(u)\cup c(v)$ of size $\ge2$.

*Proof.* Every reachable vertex has a singleton colour. Let $U$ be the set of these colours. A
simulator needs at least $|U|$ states.

* If $|U|\le1$, one state suffices.
* If $|U|\ge3$, the answer is no.
* If $U=\{c_1,c_2\}$, every $s$ must be sent to the state $q_{C(F,s)}$. Such a simulator exists iff
  there are no two reachable vertices $u,u'$ of the same colour whose $y$-successors $v,v'$ have
  different colours. Such a pair gives strings $s\ni u$ and $s'\ni u'$ with
  $C(F,s)=C(F,s')$, hence $\delta(s)=\delta(s')$, but different required outputs after $y$.
  Conversely, without such a pair, $\delta(q_c,y):=q_{c(v)}$ (for any $y$-successor $v$ of a
  reachable $c$-coloured vertex) is well defined, and by induction $\delta(s)=q_{C(F,s)}$. This is
  a reachability computation. $\square$

**Theorem 3 ($k=2$, deterministic trees of depth 3).** 3-SAT reduces to deterministic tree
filters with colour sets $\{+\},\{-\},\{+,-\}$ such that $\min=2$ iff the formula is satisfiable
(and $\ge3$ otherwise). The instance has $|Y|=3N+1$ and $|V|\le2+6N+2M$. If every variable occurs
$\le B$ times, every letter labels $\le B+2$ transitions.

*Construction.* Letters are $z$ and $x_i,\bar x_i,y_i$. For a literal $L$, let $m(L)$ be the letter
of $\neg L$ ($m(X_i)=\bar x_i$, $m(\neg X_i)=x_i$). The sample is:

* positive: $\varepsilon$, and $x_iy_i$;
* negative: $z$, $zx_i$, $z\bar x_i$, $\bar x_iy_i$, and $m(L_1)m(L_2)m(L_3)$ for each clause.

$F$ is the prefix tree. Labelled nodes get their colour; unlabelled nodes get $\{+,-\}$.

*Proof.* A 2-state simulator in normal form has states $1=\delta(\varepsilon)$ (output $+$) and
$0=\delta(z)$ (output $-$). Write $f_a(b):=\delta(b,a)$. The sample forces:

* $f_z(1)=0$;
* $f_{x_i}(0)=f_{\bar x_i}(0)=0$;
* $f_{y_i}(f_{x_i}(1))=1\ne0=f_{y_i}(f_{\bar x_i}(1))$, hence $f_{\bar x_i}(1)=\neg f_{x_i}(1)$.

Set $X_i:=f_{x_i}(1)$. For every literal letter $a$, $f_a(0)=0$, and $f_a(1)$ is the value of the
literal $\neg L$ with $m(L)=a$. So a clause string reaches $\bigwedge_j[\neg L_j]$, which must be
$0$; that is, the clause is satisfied.

Conversely, from a satisfying assignment set:

* $f_{x_i}=(0\mapsto0,1\mapsto X_i)$ and $f_{\bar x_i}=(0\mapsto0,1\mapsto\neg X_i)$;
* $f_z\equiv0$;
* $f_{y_i}=\mathrm{id}$ if $X_i=1$, and the swap otherwise.

All labels are then met.

Counting: $x_i$ labels the root edge, the edge from $z$, and one edge per occurrence of
$\neg X_i$ in position 2 or 3. $\square$

**Lemma 4 ($\chi$ on depth-2 trees).** For an oriented graph $G$, let $T_G$ have:

* a root $\rho$ with colour $\{1,2\}$;
* edges $\rho\xrightarrow{a_u}x_u$, with colour $\{1,2\}$ at $x_u$;
* edges $x_{u_e}\xrightarrow{y_e}(\{1\})$ and $x_{w_e}\xrightarrow{y_e}(\{2\})$.

Then $\min(T_G)=\chi(G)$.

*Proof.* By $(\star)$, $u\mapsto\delta(a_u)$ is a proper colouring. Conversely, take states
$q_1,\dots,q_\chi$ with $q_1$ coloured 1 and the others coloured 2. Set $\delta(q_1,a_u)=q_{\kappa(u)}$,
and $\delta(q_j,y_e)=q_1$ if $\kappa(u_e)=j$ and $q_2$ if $\kappa(w_e)=j$. $\square$

**Theorem 5 ($k=3$, vertex-single-output deterministic trees of depth 4, two colours).** 3-SAT
reduces to these with $\min=3$ iff satisfiable (otherwise $\ge4$). The construction and proof are
as in `param.md`, §2, and were re-verified by all three refuters:

* the tree $T$ of Theorem 3, with every node coloured $\{-\}$;
* gadgets $\mathrm{gad}(a,b)$, each a fresh letter $g$ with leaves $a\xrightarrow g(+)$ and
  $b\xrightarrow g(-)$, forcing $\delta(a)\ne\delta(b)$;
* $\mathrm{gad}(s,R)$ for $s\in P_-$;
* for $s\in P_+\setminus\{R\}$, a helper $w_s$ with $\mathrm{gad}(s,w_s)$ and $\mathrm{gad}(R,w_s)$.

With three states (one $+$ state and two $-$ states $B_1=\delta(R)$ and $B_0$), the restriction to
$\{B_0,B_1\}$ is a consistent 2-state DFA, and conversely.

**Corollary 3 (fixed-$k$ classification, corrected).**

* (a) Deterministic input with colour sets: $k=1$ is in P, and every fixed $k\ge2$ is NP-complete.
  * For $k=2$: trees of depth 3 with two colours (Theorem 3).
  * For $k\ge3$: trees of depth 2 with two colours (Lemma 4 with $k$-colouring).
* (b) Vertex-single-output deterministic input, and SSO input: $k\le2$ is in P, and every fixed
  $k\ge3$ is NP-complete.
  * For $k=3$: trees of depth 4 with two colours (Theorem 5).
  * For $k\ge4$: the $\chi+1$ tree of O'Kane–Shell / Zhang, of depth 2 with two colours, via
    $(k-1)$-colouring. This is the vertex-single-output version of Lemma 4's tree: root $\{1\}$,
    $x_u$ $\{2\}$; the proof is as for $F^{so}_G$ in Theorem 8. Checked by
    `deep2/test_tgso.py 1 120`: 105 graphs, $\chi\in\{2,3,4\}$, $\min=\chi+1$ always, bad 0.

If one uses Lemma P instead, each padding step adds a colour and a level.

What is new is only $k=2$ in (a) and $k=3$ in (b). Para-NP-hardness in $k$ already followed from
the known fixed $k=4$ result (paper, Theorem np-classes). For open question 5 of `pfdm.tex`, this
settles $k=2$ for depth $\ge3$ and, in the SO case, $k=3$ for depth $\ge4$. Depth $\le2$ (resp.
$\le3$) remains open for these $k$.

In the light of Theorem A, all of this hardness lives in the alphabet. For fixed $|Y|$ and fixed
$k$, deterministic input is polynomial (Corollary A-ii).

---

## 5. Compression and the alphabet-heavy double-exponential bounds

**Lemma 6a (cover-free codes).** Let $r\ge1$ and $N\ge2$; for a bank with one vertex use a single
bit. Let $t=\lceil\log_2N\rceil$, $w=r(t-1)+1$ and $l=\lceil2er^2t\rceil$. The greedy scan of
$w$-subsets of $[l]$ that keeps a set when it meets every kept set in fewer than $t$ points keeps
$\ge N$ sets, and the result is $r$-cover-free.

*Proof.* If $\kappa(x)\subseteq\bigcup_{j\le r}\kappa(u_j)$ then $w\le r(t-1)$, a contradiction.
For the count: each kept set blocks at most a $\binom wt\binom{l-t}{w-t}/\binom lw\le(er^2t/l)^t\le2^{-t}\le1/N$
fraction of the $w$-sets.

The scan costs $2^l=N^{O(r^2)}$, which is about $|V|^{136}$ for $r=5$: polynomial only in name.
Explicit constructions (Porat–Rothschild) give the same $O(r^2\log N)$ length in genuinely
polynomial time. $\square$

**Theorem 6 (Compression Theorem).** Let $F$ be deterministic with one initial vertex. Suppose
that for every $y$ and every colour set $\beta$, at most $r$ vertices of colour $\beta$ have a
$y$-successor, and let $b$ be the number of colour sets. Then there is a filter $\tilde F$:

* over the same $Y$ (so the alphabet is not compressed) and the same $C$;
* with $|\tilde V|\le1+b(2er^2\lceil\log_2|V|\rceil+1)$;
* with exactly the same complete deterministic simulators as $F$; in particular $\min(\tilde F)=\min(F)$.

*Construction.*

* A sink $J$ with $c(J)=C$ that loops on every letter.
* Per bank $\beta$, bits $(\beta,i)$ with colour $\beta$, and an $r$-cover-free code $\kappa$ of the
  bank. Initial set $\tilde\kappa(v_0)$.
* For a bit $(\beta,i)$ and letter $y$, let $D$ be the set of vertices of the bank with a
  $y$-successor, and $O$ the set of those in $D$ whose code contains $i$:
  * if $O=\emptyset$, go to $J$;
  * if $O=\{v\}$, go to $\tilde\kappa(\delta(v,y))$;
  * if $|O|\ge2$, no transition.

*Proof.*

* **Claim A** (Lean: `claimA`). For $|D|\le r$: if $v\in D$, some bit of $\kappa(v)$ has $O=\{v\}$;
  if $v\notin D$, some bit has $O=\emptyset$. Hence $\mathrm{post}(\tilde\kappa(v),y)$ equals
  $\tilde\kappa(\delta(v,y))$ if $\delta(v,y)$ is defined, and contains $J$ otherwise.
* **Claim B.** By induction on $|s|$: $V_{\tilde F}(s)=\tilde\kappa(\delta(s))$ for $s\in\LI(F)$,
  and $J\in V_{\tilde F}(s)$ otherwise. So $\LI(\tilde F)=Y^*$, $C(\tilde F,s)=C(F,s)$ on
  $\LI(F)$, and $C(\tilde F,s)=C$ elsewhere.

Simulators therefore coincide (complete ones directly; partial simulators of $F$ can be completed).
$\square$

Caveats. $D(\tilde F)$ can be exponentially larger than $D(F)$, because of the $J$-states. The
construction does not preserve SSO or vertex-single-output.

**Theorem 7.** Assume ETH. For fixed $k\ge2$ there is no $2^{2^{o(|V|)}}\mathrm{poly}(n)$
algorithm for $\min\le k$ (explicitly, no $2^{o(2^{|V|/410})}\mathrm{poly}(n)$ for $k=2$) *on
instances with $|Y|=\Theta(N)=2^{\Theta(|V|)}$ observation letters*. For $k=2$ the instances have
one initial vertex and colours $\{+,-\}$. For $k\ge3$, add $k-2$ vertices by Lemma P (which adds
colours), or use Theorem 8 for two colours.

*Proof.* Take bounded-occurrence 3-SAT (E1) and Theorem 3, which gives $r\le5$ and $b=3$. Apply
Theorem 6 and merging. This gives
$|\tilde V|\le2+3(136\lceil\log_2(2+6N+2M)\rceil+1)\le410\log_2N$ for large $N$, with the same
answer. $\square$

By Corollary W this is the alphabet cost $2^{\Theta(|Y|)}$ in disguise. Measured in $|Y|$ it is
exactly Theorem B(ii).

**Theorem 8 (Sperner-coded colouring filter).** $F_G$ has:

* vertices $r,b_1..b_l,P,M$, where $l$ is least with $\binom l{\lfloor l/2\rfloor}\ge N$ and $N\ge2$;
* antichain codes $\varphi(u)$;
* letters $a_u$ ($u\in U$) and $y_e$ ($e\in E$), so $|Y|=N+|E|$;
* transitions $r\xrightarrow{a_u}b_i$ for $i\in\varphi(u)$, and $y_e$ sending $A\setminus W$ to $P$,
  $W\setminus A$ to $M$, the outside to both, and $A\cap W$ nowhere.

$F_G$ is acyclic with one initial vertex and two colours, and $\min(F_G)=\chi(G)$. The
vertex-single-output variant has $\min=\chi(G)+1$. So for fixed $k\ge3$ there is no
$2^{o(2^{|V|}/\sqrt{|V|})}\mathrm{poly}(n)$ algorithm under ETH, *on instances with
$|Y|=N+|E|=\Theta(2^{|V|}/\sqrt{|V|})$ letters*.

*Proof.* As in `param.md` §4: $\mathrm{post}(B_x,y_e)$ is $\{P\}$, $\{M\}$ or $\{P,M\}$ according
as $x=u_e$, $x=w_e$, or neither, by the antichain property. So the constraints are those of
$T_G$ (Lemma 4). $\square$

(The earlier line "26 vertices encode 3-colouring of a million-vertex graph" is true, but that
26-vertex model has about $10^6+|E|$ observation letters.)

**Theorem 8′ ($k=1$, large alphabet).** The gadget of `param.md` gives $|V|=N+M+3$, but it uses
$|Y|=2N+1$. It is superseded by Theorem C, which needs only $|Y|=2$.

---

## 6. Approximation (downgraded)

**Theorem 9.** For every $\varepsilon>0$, unless P=NP, no polynomial-time algorithm computes a
value within a factor $2^{(1-\varepsilon)|V|}$ of $\min(F)$, even for acyclic filters with one
initial vertex and two colours. Ratio $2^{|V|}$ is trivial: output the number $2^{|V|}-1$, since
$1\le\min(F)\le D<2^{|V|}$. Note that this outputs a value, not a simulator.

*Proof.* (Z) together with $\min(F_G)=\chi(G)$ and $N\ge2^{|V|-4}/|V|$. $\square$

This is Zuckerman's $N^{1-\varepsilon}$ bound for the chromatic number, re-expressed through
Sperner coding in a parameter that is logarithmic in $N$. In input length it is no stronger than
the paper's $|V|^{1-\varepsilon}$ result for deterministic input. It says nothing about the paper's
open constant-ratio question.

---

## 7. Computational evidence (own code, exact)

There are three independent exact deciders:

* SAT on $\Det(F)\times[k]$ (`pfdm.sim_exists_sat`, CaDiCaL);
* lazy backtracking with no pruning (`pfdm.sim_exists_backtrack`);
* new: the Theorem A enumeration (`deep2/enum_alg.py`), which has its own subset construction and
  imports nothing from `pfdm.py`.

All commands are run in `deep2/` unless stated otherwise.

```
python3 test_enum.py 1 300      enum vs SAT vs backtrack: trials 300 bad 0  answers (k,ans): (1,F)57 (1,T)243 (2,F)20 (2,T)280 (3,F)8 (3,T)292
python3 test_enum.py 2 300      bad 0   (1,F)60 (2,F)24 (3,F)12
python3 test_enum.py 3 300 1    bad 0   (single-colour vertices) (1,F)81 (2,F)34 (3,F)9
python3 test_enum.py 4 300 1    bad 0   (1,F)73 (2,F)22 (3,F)11                          [Theorem A, Lemma A1]

python3 test_fk.py 1 150        trials 150 3-colourable 118 not 32 bad 0
python3 test_fk.py 2 150        trials 150 3-colourable 107 not 43 bad 0
python3 test_fk.py 3 150        trials 150 3-colourable 109 not 41 bad 0                  [Lemma C1, C2, Lemma P, Theorem C]
```

For each random graph ($n\le7$), `test_fk.py` checks the following, for the cyclic and acyclic
ternary filter and for its binary encoding:

* $\min=1$ iff the graph is not 3-colourable, by direct intersection and by SAT;
* after $p=1,2$ paddings on the existing letter `0`: $\min\le1+p$ iff not 3-colourable, and never
  $\min\le p$, by SAT, and by the enumeration decider for $n\le5$.

Sizes of the binary instances (exact formula $12n-9$ cyclic, $15n-13$ acyclic):
```
n=5  |V3|=19 |Vbin|=51  ;  n=20 |Vbin|=231 ; n=80 |E|=152 |Vbin|=951 (acyclic 1187), transitions 2036
```

```
python3 bin_det.py 2 12        trials 12 unsat 2 sat 10 bad 0   (Bin(T) deterministic; a simulator with (|Y|+1)min(T)+1 states exists)   [Theorem D]
python3 bin_det.py 1 1 full    n=1: min(Bin(T)) = 11 exactly (lower bound by SAT as well)
```

The lower-bound half of $\min(\Bin(T))=(|Y|+1)\min(T)+1$ is the paper's Theorem `thm:B`. My SAT
check of it is too slow beyond $n=1$, because these are pigeonhole-like UNSAT instances.

```
python3 test_comp_forced.py 1 60 1   R 1 instances 50 bad 0 min distribution [(1,40),(2,10)]   compressing instances: 46
python3 test_comp_forced.py 2 60 1   R 1 instances 47 bad 0 [(1,42),(2,5)]                     compressing instances: 45
python3 test_comp_forced.py 3 40 2   R 2 instances 35 bad 0 [(1,26),(2,8),(3,1)]               compressing instances: 5
```

These runs address the refuters' point that the old `auto_compress` evidence never actually
compressed. They use $|\tilde V|<|V|$, for example $18\to11$ and $14\to10$. Codes are Sperner
codes for $r=1$ and the 12 lines of AG(2,3) for $r=2$. Checked:

* $\min(F)=\min(\tilde F)$;
* every $J$-free information state is the code of a reachable vertex, with the same colour;
* every $J$-state has all colours;
* the enumeration decider agrees for $k\le2$.

Old evidence, unchanged (in the parent folder, from `param.md` §6 and `evidence_log.txt`):

* `tests.py col|colb|k1|k2|comp|compk2`, `test_so3.py`, `test_pipeline.py`, `scale_col.py`: all
  agree, 0 failures.
* The three refuters reproduced every construction with their own code: `refute1/`, `refute2/`,
  `refute3/`, 0 failures.

---

## 8. Lean 4 (machine-checked core)

File `lean/Param.lean`, 251 lines, on top of `lean/Pfdm/Filter.lean`. Check with:
```
cd lean
\
  lake env lean ../supplement/fixed-k/lean/Param.lean
```
The output, saved in `lean/lean_output.txt`, has only linter and deprecation warnings, and:
```
'Pfdm.pfdmDec_iff_completeSim' depends on axioms: [propext, Classical.choice, Quot.sound]
'Pfdm.pfdmDec_iff_fin' depends on axioms: [propext, Classical.choice, Quot.sound]
'Pfdm.pfdmDec_pad_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'Pfdm.claimA' depends on axioms: [propext, Classical.choice, Quot.sound]
```
There is no `sorry`, `admit` or `native_decide`.

* `pfdmDec_iff_fin`: `PFDMDec S k ↔ CompleteSim S (Fin k)`. This is exactly the search space of
  Theorem A: $(\mathrm{Fin}\,k\to Y\to\mathrm{Fin}\,k)\times\mathrm{Fin}\,k\times(\mathrm{Fin}\,k\to C)$.
  It holds for arbitrary specifications, nondeterministic sources included.
* `pfdmDec_pad_iff`: Lemma P at the specification level, for an arbitrary letter $y_0$, under the
  hypotheses $[]\in S.L$ and $h\notin S.\mathrm{out}(t)$ for $t\in S.L$.
* `claimA`: Claim A of the Compression Theorem for arbitrary $r$-cover-free Finset codes.

Not formalized:

* the product-sweep implementation and the running time;
* the gadgets (Lemmas C1 and C2, Theorems 3 and 5);
* the ETH arguments.

---

## 9. Literature check (what I searched, and what is known)

* **Read: Balun–Masopust–Osička**, arXiv:2304.09920 (opacity under ETH). Their §5 reproduces the
  construction of **Fernau–Krebs**, *Problems on finite automata and the exponential time
  hypothesis*, Algorithms 10(1):24, 2017. That paper shows that universality of $n$-state NFAs
  over a binary alphabet has no $2^{o(n)}$ algorithm under ETH, via the 3-colouring gadget I use
  in Lemma C1.
  * Since $\min(F)=1$ is equivalent to a universality-type condition (some colour is present in
    every reachable set), Theorem C for $k=1$ is essentially a transfer of Fernau–Krebs.
  * My contributions there are the PFDM formulation, the explicit binary encoding with
    all-colour internal nodes (Lemma C2), and the extension to every fixed $k$ via Lemma P.
  * I could not read Fernau–Krebs itself (MDPI is not reachable from here); I rebuilt and
    re-proved the gadget.
* **Lingg–de Oliveira Oliveira–Wolf**, arXiv:2206.10025 (read): binary-alphabet DFA consistency
  is NP-complete, and earlier binary proofs (de la Higuera; Fernau et al. 2015) were flawed. They
  state no fixed-$k$ or ETH results.
* **Fernau–Heggernes–Villanger**, *A multi-parameter analysis of hard problems on deterministic
  finite automata*, JCSS 2015: not accessible. Semantic Scholar returned HTTP 429 on every
  attempt, OpenAlex is blocked by the proxy, and the publisher site is blocked. **It very likely
  contains FPT-in-(states, alphabet) brute force for DFA consistency (Corollary A-ii), and it may
  contain NP-hardness for a fixed number of states (Theorem 3). I cannot exclude either.**
  * Pfleeger 1973 (reduction of incompletely specified machines, Garey–Johnson AL7) might also
    contain fixed-$k$ results; not accessible.
* **Fortnow–Santhanam** (JCSS 2011) is used in Remark R, cited from memory.
* **Cygan–Pilipczuk–Pilipczuk** (SODA 2013 / SICOMP 2016) is the source of the log-coding
  technique in Theorem 6.
* **Zhang–Shell**, arXiv:2309.06664 (FPT for deterministic filter reduction with
  clique/zipper parameters): no $|V|$-of-NFA, $|Y|$, $D$ or ETH analysis.
* arXiv API queries in this round, several rate-limited (HTTP 429):
  * `"exponential time hypothesis" AND automata` (found 2304.09920 and 1802.04708);
  * `au:Fernau AND au:Krebs`, `"DFA consistency"`, `"consistent DFA"`,
    `universality AND NFA AND "exponential time"`, `"reduction of incompletely specified"`,
    `"DFA identification" AND parameterized`: these returned nothing or were rate-limited.

**Novelty, honestly.**

* Theorem A's enumeration is folklore-level. What is new is its use as the matching upper bound
  in Theorem T, and the observation (Corollary W) that the double exponential lives entirely in
  the alphabet.
* Theorem C transfers Fernau–Krebs (plus the padding).
* Theorem D combines Theorem 3 with the team paper's $\Bin$.
* Theorems 3 and 5 may be folklore or in FHV15.
* The Compression Theorem is an application of the CPP technique.
* The genuinely new conceptual content is the two-parameter ETH-tight picture of Theorem T,
  together with the correction of the earlier headline.

---

## 10. Hostile self-review

* *Theorem A, colour handling.* The algorithm intersects colour sets per simulator state over all
  reached pairs. A state that is reached by no pair is unconstrained. Single output and
  completeness are WLOG by Lemma A1, which is Lean-checked.
* *Theorem B (i)* needs no sparsification. The polynomial input size is the only requirement,
  since $|Y|=3N+1$ is independent of $M$. *Theorem B (ii)* needs bounded-occurrence 3-SAT for the
  appearance bound $r$; this is a standard consequence of sparsification, cited and not re-proved.
* *Theorem C, $y^*$.* The block $11$ is an invalid code. Lemma C2 handles it by passing to
  $F^*=F+y^*$, and for $H_G$ the extra sets are $\subseteq\{f\}$ (green). The test runs the actual
  binary filter, so this is checked computationally as well.
* *Mid-block sets:* trie and skip nodes carry *all* colours of $C$. After padding, $C$ also
  contains $\#_1,\dots$, and the internal nodes carry only $\{\mathsf g,\mathsf b\}$. That does not
  matter: Lemma P is applied to the already binarised filter $F_2$, and its proof is
  filter-agnostic.
* *Theorem C, colours.* It uses $k+1$ colours. Whether fixed $k\ge2$ over a binary alphabet stays
  $2^{\Omega(|V|)}$-hard with two colours is open. It probably does, via a two-colour forcing gadget,
  but I have not proved it.
* *Theorem T, form of the statement.* "No $2^{o(|Y|+|V|)}$" is witnessed by two different families,
  one with $|V|\ll|Y|$ and one with $|Y|=2$. I do not claim hardness on every slice
  $|Y|\approx|V|$. On deterministic trees (Theorem 3) both parameters are $\Theta(N)$, so that
  slice is covered too.
* *Theorem D* uses the paper's $\Bin$ theorem for the lower bound. My SAT check of the lower bound
  is limited to $n=1$; the upper-bound half and determinism were checked on 12 instances.
* *Remark R* depends on Fortnow–Santhanam (cited from memory, not re-checked). It is a remark
  about proof techniques, not a lower bound.
* *Compression evidence:* the $r=2$ runs compress only 5 of 35 instances, because AG(2,3) uses 9
  bits per bank. The $r=1$ runs compress 91 of 97.

**Open.**

1. The $k\log k$ factor: is fixed-$k$ PFDM solvable in $2^{O(|Y|)}2^{O(|V|)}$ with a constant
   independent of $k$? Is deterministic binary input $2^{\Theta(k\log k)}$ or $2^{\Theta(k)}$?
2. Binary alphabet with unbounded $k$: $2^{\Omega(|V|)}$ against $2^{O(D\log D)}$. Remark R says
   polynomial reductions from 3-SAT cannot give $2^{2^{|V|^\varepsilon}}$ bounds there.
3. Two-colour version of Theorem C.
4. SSO parameterized by $|V|$ (compression does not preserve SSO).
5. Whether Theorems 3 and 5 are in FHV15 or Pfleeger 1973.

---

## 11. Parameter table (team paper + this file)

| parameter / regime | status | source |
|---|---|---|
| $k$ alone (general input) | para-PSPACE-hard ($k=1$ PSPACE-c.) | paper |
| $k$, deterministic input | para-NP-hard; $k=1$ P, $k\ge2$ NP-c. | Thm 3, L4, paper ($k\ge4$) |
| $k$, SSO / single-output deterministic | $k\le2$ P, $k\ge3$ NP-c. | Prop 2, Thm 5 |
| $\lvert Y\rvert$ alone | para-NEXP ($\lvert Y\rvert=2$, binary $k$) | paper |
| $(k,\lvert Y\rvert)$, deterministic input | FPT $k^{k\lvert Y\rvert}\mathrm{poly}$; $k=2$: no $2^{o(\lvert Y\rvert)}$; $\lvert Y\rvert=2$: no $2^{o(k)}$ | Thm A, B, D |
| $(k,\lvert Y\rvert,\lvert V\rvert)$ general | FPT $k^{k\lvert Y\rvert}2^{\lvert V\rvert}\mathrm{poly}$ | Thm A |
| fixed $k\ge2$, in $(\lvert Y\rvert,\lvert V\rvert)$ | $2^{\Theta(\lvert Y\rvert+\lvert V\rvert)}\mathrm{poly}$ (ETH-tight) | Thm T |
| fixed $k=1$ | $2^{\Theta(\lvert V\rvert)}\mathrm{poly}$, also for $\lvert Y\rvert=2$ | Thm A, C |
| $\lvert V\rvert$ alone, fixed $k\ge2$ | $2^{2^{\Theta(\lvert V\rvert)}}$, only when $\lvert Y\rvert=2^{\Theta(\lvert V\rvert)}$ | Thm 7, 8, Cor W |
| $\lvert Y\rvert=O(1)$, any $k$ | $2^{O(D\log D)}$; no $2^{o(\lvert V\rvert)}$ (ETH) | Thm A, C |
| $D$, fixed $k$ | $\min(k^{k\lvert Y\rvert},2^{kD})\cdot\mathrm{poly}$; no $2^{o(D)}$ (needs $\lvert Y\rvert=\Theta(D)$) | Thm A, 1, 3 |
| approximation in $\lvert V\rvert$ | $2^{(1-\varepsilon)\lvert V\rvert}$ NP-hard (re-parametrised Zuckerman) | Thm 9 |
