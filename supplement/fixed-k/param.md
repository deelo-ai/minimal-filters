# Fine-grained and parameterized complexity of PFDM

> **Superseded first-pass write-up.** The authoritative statement is `README.md`. This file is kept only
> because `README.md` cites its constructions and proofs. Its headline ("exact minimization costs
> 2^{2^{Θ(|V|)}}, and one bit of memory already costs that much") was judged misleading by the refuters, because
> the hard instances have |Y| = 2^{Θ(|V|)}; `README.md` replaces it with the ETH-tight Theorem T.

Track `param`. All code is in this folder and was written from scratch for this track
(`pfdm.py`, `constructions.py`, `tests.py`, `test_so3.py`, `scale_col.py`). Notation follows
the earlier report `pfdm.tex` (not included in this repository). $F=(V,V_0,Y,\tau,C,c)$; $\LI(F)$ is the interaction language; $V_F(s)$ the
information state; $C(F,s)=\bigcup_{v\in V_F(s)}c(v)$; $\mathrm{Reach}(F)$ the set of non-empty
information states, $D(F):=|\mathrm{Reach}(F)|\le 2^{|V|}-1$; $\min(F)$ the least number of states
of a deterministic output simulator; $n$ the input length ($n\ge |V|,|Y|$). From the paper we use
only: the normal form lemma (a simulator may be taken complete and single-output without adding
states), the determinization lemma ($F$ and $\Det(F)$ have the same simulators, so
$\min(F)\le D(F)$), the merging lemma (initial vertices can be merged into one fresh vertex
without changing $\LI$ or $C(F,\cdot)$), and the fact $(\star)$: in a deterministic filter,
$\delta(s)=\delta(t)$ implies $\delta(sw)=\delta(tw)$ when both are defined.

**ETH facts used.** (E1) [Impagliazzo–Paturi–Zane 2001] Under ETH, 3-SAT with $N$ variables
and $M=O(N)$ clauses has no $2^{o(N)}$ algorithm. Replacing a variable with $d$ occurrences by
$d$ copies linked by the implication cycle $x^1\to x^2\to\dots\to x^d\to x^1$ keeps this
(linear blow-up), and then every variable occurs at most 3 times, every clause has
$\le3$ literals. (E2) Under ETH, for every fixed $q\ge3$, $q$-colouring of $N$-vertex graphs with
$O(N)$ edges has no $2^{o(N)}$ algorithm (standard, e.g. Cygan et al., *Parameterized
Algorithms*, Ch. 14, for $q=3$; add $q-3$ universal vertices for larger $q$). (Z) [Zuckerman,
Theory of Computing 2007] For every $\varepsilon>0$ it is NP-hard to distinguish $\chi(G)\le
N^{\varepsilon}$ from $\chi(G)\ge N^{1-\varepsilon}$.

---

## 0. Results at a glance

| parameter / restriction | result | where |
|---|---|---|
| $|V|$ (model size), any $k$ | FPT: time $2^{D\cdot\min(k,D)}\mathrm{poly}(n)\le 2^{2^{2|V|}}\mathrm{poly}(n)$; under ETH **no $2^{2^{o(|V|)}}\mathrm{poly}(n)$ algorithm, already for every fixed $k\ge2$**. So the true complexity is $2^{2^{\Theta(|V|)}}$. | Thm 1, Thm 6 |
| $|V|$, fixed $k\ge3$ | $2^{O(k2^{|V|})}\mathrm{poly}(n)$ vs. no $2^{o(2^{|V|}/\sqrt{|V|})}\mathrm{poly}(n)$ (ETH) — tight up to a $k\sqrt{|V|}$ factor *in the second exponent*; hard instances acyclic, one initial vertex, two colours, $|V|=\log_2N+\tfrac12\log_2\log_2N+O(1)$ | Thm 1, Thm 7 |
| $|V|$, $k=1$ | $O(2^{|V|}\,n|V|)$ vs. no $2^{o(|V|)}\mathrm{poly}(n)$ (ETH): **single** exponential. The jump from $k=1$ to $k=2$ is a jump from $2^{\Theta(|V|)}$ to $2^{2^{\Theta(|V|)}}$. | Thm 8 |
| approximation, nondeterministic input | unless P=NP no poly-time algorithm approximates $\min(F)$ within $2^{(1-\varepsilon)|V|}$; ratio $2^{|V|}$ is trivial | Thm 9 |
| $k$, deterministic input (multi-colour vertices allowed, i.e. DFA consistency with don't-cares) | $k=1$ in P; **every fixed $k\ge2$ NP-complete**, on trees of depth 3, two colours | Thm 3, Lemma 4, Lemma 5 |
| $k$, vertex-single-output deterministic input, or SSO input | **$k\le2$ in P; every fixed $k\ge3$ NP-complete** (trees of depth 4, two colours) | Prop 2, Thm 5 |
| $D=|\mathrm{Reach}(F)|$ | FPT $2^{D\min(k,D)}\mathrm{poly}(n)$; for every fixed $k\ge2$ no $2^{o(D)}\mathrm{poly}(n)$ (ETH); $k=1$ polynomial in $D\cdot n$ | Thm 1, Cor 3' |
| compression | every deterministic filter in which each observation labels $\le r$ transitions has an *equivalent* nondeterministic filter with $O(r^2\log|V|)$ vertices: same $\min$, same simulators | Thm 6 (Compression Theorem) |

The previously known part of the frontier (from the team paper) is collected in Section 9.

---

## 1. Upper bounds

**Lemma 1 (cover characterization).** Let $V_0\neq\emptyset$. A deterministic filter with at most
$k$ states output simulates $F$ iff there are families $\mathcal S_1,\dots,\mathcal S_k\subseteq
\mathrm{Reach}(F)$ and an index $j_0$ with $V_0\in\mathcal S_{j_0}$ such that

* (i) for every $j$, $\bigcap_{S\in\mathcal S_j}C(F,S)\neq\emptyset$ (an empty intersection is $C$), where $C(F,S):=\bigcup_{v\in S}c(v)$;
* (ii) for every $j$ and $y\in Y$ there is $j'$ with $\{\mathrm{post}(S,y): S\in\mathcal S_j,\ \mathrm{post}(S,y)\ne\emptyset\}\subseteq\mathcal S_{j'}$.

*Proof.* ($\Rightarrow$) Let $F'$ be a simulator with state set $\{1,\dots,k'\}$, $k'\le k$, initial
state $j_0$ (pad with empty families). Put $\mathcal S_j=\{V_F(s): s\in\LI(F),\ \delta(s)=j\}$.
$V_0=V_F(\varepsilon)\in\mathcal S_{j_0}$. (i): $\emptyset\ne c'(j)\subseteq C(F,s)$ for every $s$
with $\delta(s)=j$. (ii): if $S=V_F(s)\in\mathcal S_j$ and $\mathrm{post}(S,y)\neq\emptyset$ then
$sy\in\LI(F)\subseteq \LI(F')$, so $\delta(j,y)$ is defined, and $V_F(sy)=\mathrm{post}(S,y)\in
\mathcal S_{\delta(j,y)}$; take $j'=\delta(j,y)$ (if no $S\in\mathcal S_j$ has a $y$-successor, any
$j'$ works). ($\Leftarrow$) Define $\delta(j,y):=$ the $j'$ of (ii), initial state $j_0$, and $c'(j)$
one colour of the intersection in (i). By induction on $|s|$, for $s\in\LI(F)$ the run of $s$ is
defined and $V_F(s)\in\mathcal S_{\delta(s)}$; hence $c'(\delta(s))\in C(F,s)$. $\square$

**Theorem 1 (FPT upper bounds).** $\min(F)\le k$ can be decided in time
$2^{D\cdot\min(k,D)}\cdot\mathrm{poly}(n,D)$, where $D=D(F)$. Consequently in time
$2^{k\,2^{|V|}}\mathrm{poly}(n)$, and, for arbitrary $k$, in time $2^{4^{|V|}}\mathrm{poly}(n)
=2^{2^{2|V|}}\mathrm{poly}(n)$. For $k=1$ it takes time $O(D\cdot n\cdot |V|)\le O(2^{|V|}n|V|)$.

*Proof.* Compute $\mathrm{Reach}(F)$ by breadth-first search on sets ($D$ sets, $|Y|$ letters,
$O(n)$ per post-image). If $k\ge D$, answer yes ($\Det(F)$ with one colour per state). Otherwise
enumerate all $k$-tuples of subsets of $\mathrm{Reach}(F)$ and all $j_0$ ($k\,2^{Dk}$ choices) and
check (i), (ii) of Lemma 1 in time $\mathrm{poly}(D,k,n)$. For $k=1$, Lemma 1 says: yes iff
$\bigcap_{S\in\mathrm{Reach}}C(F,S)\ne\emptyset$ (condition (ii) holds trivially with
$\mathcal S_1=\mathrm{Reach}$). $\square$

So PFDM is FPT in $|V|$ and in $D$, despite being NEXP-complete in general (the NEXP-hard instances
have $D=2^{\mathrm{poly}}$). The rest of this file shows that these upper bounds are essentially
optimal.

---

## 2. Fixed $k$: one bit of memory is already hard

Throughout this section inputs are *deterministic* filters. A deterministic filter whose
transition graph is a tree rooted at the initial vertex is exactly a DFA-consistency sample:
vertices coloured $\{+\}$ are positive examples, $\{-\}$ negative, $\{+,-\}$ unlabelled prefixes
(don't-cares), and a simulator is a DFA consistent with the sample.

**Proposition 2 ($k\le2$ for SSO).** If $F$ is string-single-output (in particular, if it is
deterministic and vertex single-output), $\min(F)\le2$ is decidable in polynomial time.

*Proof.* In an SSO filter every reachable vertex $v$ has a singleton colour $c(v)$ (it lies in some
$V_F(s)$ and $\emptyset\ne c(v)\subseteq C(F,s)$, a singleton). Let $U$ be the set of colours of
reachable vertices. A simulator's state after $s$ must output the unique colour of $C(F,s)$, so it
needs $\ge|U|$ states. If $|U|\le1$, one state suffices. If $|U|\ge3$, answer no. If
$U=\{c_1,c_2\}$, a 2-state simulator must send every $s$ to the state $q_{C(F,s)}$; it exists iff
there are no reachable vertices $u,u'$ of the same colour with $y$-successors $v,v'$ of different
colours (such a pair gives strings $s,s'$ with $\delta(s)=\delta(s')$ but different required
outputs after $y$; conversely, without such a pair, $\delta(q_c,y):=q_{c(v)}$ for any $y$-successor
$v$ of a reachable $c$-coloured vertex is well defined and correct). This is a reachability
computation. $\square$

**Theorem 3 ($k=2$ is NP-hard on deterministic trees).** There is a polynomial reduction from
3-SAT to the set of deterministic tree filters $F$ of depth 3, with colours $\{+\},\{-\},\{+,-\}$,
such that $\min(F)=2$ if the formula is satisfiable and $\min(F)\ge3$ otherwise. If the formula
has $N$ variables and $M$ clauses then $|V|=O(N+M)$, and if every variable occurs at most $B$ times,
every observation labels at most $B+2$ transitions.

*Construction* (`constructions.k2_sample`, `sample_tree`). Variables $X_1..X_N$, clauses
$K_1..K_M$ (at most 3 literals each). Letters: $z$; $x_i,\bar x_i,y_i$ for each $i$. For a literal
$L$ let $m(L):=\bar x_i$ if $L=X_i$ and $m(L):=x_i$ if $L=\neg X_i$ (the letter of $\neg L$). Sample:

* positive: $\varepsilon$; $x_iy_i$ ($1\le i\le N$);
* negative: $z$; $zx_i$, $z\bar x_i$, $\bar x_iy_i$ ($1\le i\le N$); $m(L_1)m(L_2)m(L_3)$ for each clause $K=(L_1\vee L_2\vee L_3)$ (shorter for shorter clauses).

$F$ is the prefix tree; labelled nodes get their colour, the other nodes $\{+,-\}$. The sets are
disjoint: positive strings are $\varepsilon$ and strings ending in $y_i$ that start with $x_i$;
negative strings either start with $z$, or end in $y_i$ and start with $\bar x_i$, or contain only
literal letters and are non-empty.

*Proof.* Every simulator needs $\ge2$ states ($\varepsilon$ needs $+$, $z$ needs $-$). Take a
2-state simulator in normal form; its states are $1$ (output $+$, $=\delta(\varepsilon)$) and $0$
(output $-$, $=\delta(z)$). Write $f_a(b):=\delta(b,a)$. The sample forces: $f_z(1)=0$;
$f_{x_i}(0)=f_{\bar x_i}(0)=0$ (from $zx_i$, $z\bar x_i$); $f_{y_i}(f_{x_i}(1))=1\neq0=f_{y_i}(f_{\bar
x_i}(1))$, hence $f_{\bar x_i}(1)=\neg f_{x_i}(1)$. Put $X_i:=f_{x_i}(1)$. Then for every literal
letter $a$: $f_a(0)=0$ and $f_a(1)=$ the truth value of the literal $\neg L$ with $m(L)=a$. Since $0$
is absorbing for literal letters, $\delta(m(L_1)m(L_2)m(L_3))=\bigwedge_j[\neg L_j]$, and the negative
label says this is $0$: some $L_j$ is true. So the assignment satisfies every clause.
Conversely, for a satisfying assignment set $f_{x_i}=(0\mapsto0,1\mapsto X_i)$, $f_{\bar
x_i}=(0\mapsto0,1\mapsto\neg X_i)$, $f_z(1)=f_z(0)=0$, $f_{y_i}=\mathrm{id}$ if $X_i=1$ and the swap if
$X_i=0$; colours $c'(1)=+$, $c'(0)=-$. Then $\delta(x_iy_i)=f_{y_i}(X_i)=1$,
$\delta(\bar x_iy_i)=f_{y_i}(\neg X_i)=0$, $\delta(zx_i)=\delta(z\bar x_i)=0$, and each clause
string reaches $\bigwedge_j[\neg L_j]=0$. Unlabelled nodes impose nothing. The counts:
$|V|\le 2+6N+2M$; letter $x_i$ labels the root edge, the edge from $z$, and at most one edge per
occurrence of $\neg X_i$ as 2nd or 3rd literal; $y_i$ labels two edges, $z$ one. $\square$

**Lemma 4 ($k=3$, a colouring variant on depth 2).** For a graph $G=(U,E)$ with each edge oriented
$e=(u_e,w_e)$, let $T_G$ be the deterministic tree with root $\rho$ (colour $\{1,2\}$), children
$\rho\xrightarrow{a_u}x_u$ (colour $\{1,2\}$), and leaves $x_{u_e}\xrightarrow{y_e}\lambda_e^+$
(colour $\{1\}$), $x_{w_e}\xrightarrow{y_e}\lambda_e^-$ (colour $\{2\}$). Then $\min(T_G)=\chi(G)$.
(Compare Zhang, Acta Inf. 2020 / O'Kane–Shell, whose labelled root gives $\chi+1$.)

*Proof.* Lower bound: by $(\star)$, $\delta(a_{u_e})=\delta(a_{w_e})$ would force
$\delta(a_{u_e}y_e)=\delta(a_{w_e}y_e)$ with outputs in $\{1\}\cap\{2\}$; so $u\mapsto\delta(a_u)$
is a proper colouring. Upper bound for $\chi\ge2$ with a proper colouring $\kappa$: states
$q_1,\dots,q_\chi$, $q_1$ coloured 1, the others 2; $\delta(\varepsilon)=q_1$,
$\delta(q_1,a_u)=q_{\kappa(u)}$, $\delta(q_j,y_e)=q_1$ if $\kappa(u_e)=j$ and $q_2$ if $\kappa(w_e)=j$
(never both). The root's and $q_1$'s class roles use disjoint letters. $\chi\le1$ is trivial. $\square$

**Lemma 5 (padding).** Let $F'$ arise from $F$ by a new initial vertex $\iota$ with a fresh colour
$\#$ and transitions $\iota\xrightarrow{\$}v_0$ for $v_0\in V_0$ (fresh letter $\$$). Then
$\min(F')=\min(F)+1$, and $F'$ stays deterministic / vertex single-output / a tree / acyclic if $F$ is.

*Proof.* $\LI(F')=\{\varepsilon\}\cup\$\LI(F)$, $C(F',\varepsilon)=\{\#\}$, $C(F',\$t)=C(F,t)$, so
the state $\delta(\varepsilon)$ outputs $\#$ and is reached by no $\$t$. Deleting it (and redirecting
transitions into it arbitrarily — runs of strings in $\$\LI(F)$ never use them) leaves a simulator
of $F$ with initial state $\delta(\$)$; conversely add a $\#$-state. $\square$

**Theorem 5 ($k=3$ is NP-hard for vertex-single-output deterministic trees).** There is a polynomial
reduction from 3-SAT to deterministic, vertex-single-output tree filters of depth 4 with two colours
such that $\min=3$ iff the formula is satisfiable (otherwise $\min\ge4$).

*Construction* (`constructions.so3_tree`). Start from the prefix tree $T$ of the sample
$(P_+,P_-)$ of Theorem 3, root $R=\varepsilon$, and colour *every* node of $T$ with $\{-\}$. A
*gadget* $\mathrm{gad}(a,b)$ on two vertices adds a fresh letter $g$ and two leaves
$a\xrightarrow{g}(+)$, $b\xrightarrow{g}(-)$. For every $s\in P_-$ add $\mathrm{gad}(s,R)$. For every
$s\in P_+\setminus\{R\}$ add a helper vertex $R\xrightarrow{h_s}w_s$ (fresh letter, colour $-$) and the
gadgets $\mathrm{gad}(s,w_s)$, $\mathrm{gad}(R,w_s)$.

*Proof.* A gadget forces $\delta(a)\neq\delta(b)$ (else $(\star)$ gives one state with outputs
$+$ and $-$). ($\Rightarrow$) Let a simulator in normal form have $\le3$ states. Both colours
occur, and $\mathrm{gad}(z,R)$ forces two distinct $-$ states; so the states are one $+$ state $A$
and two $-$ states $B_1:=\delta(R)$ and $B_0$. All nodes of $T$ and all helpers are $-$ vertices, so
their states are in $\{B_0,B_1\}$, and if a $T$-node $s$ with $\delta(s)=B_i$ has a $T$-child $sa$,
then $\delta(B_i,a)=\delta(sa)\in\{B_0,B_1\}$. Hence the restriction to $\{B_0,B_1\}$ and the letters
of $T$ (transitions into $A$ redirected arbitrarily) is a 2-state DFA $D$ agreeing with the
simulator on all of $T$. For $s\in P_-$: $\delta(s)\ne\delta(R)=B_1$, so $D$ rejects $s$. For
$s\in P_+\setminus\{R\}$: $\delta(s)\ne\delta(w_s)\ne\delta(R)$ with only two $-$ states, so
$\delta(s)=B_1$: accepted. $R$ is accepted. So $D$ is consistent, and the formula is satisfiable by
Theorem 3. ($\Leftarrow$) From a consistent 2-state DFA (states $1=\delta(\varepsilon)$, $0$) build
$B_1,B_0,A$ with the DFA's transitions on $T$-letters, $\delta(B_1,h_s)=B_0$, and, for each
$\mathrm{gad}(a,b)$, $\delta(B_{\mathrm{st}(a)},g)=A$, $\delta(B_{\mathrm{st}(b)},g)=B_0$, where
$\mathrm{st}$ is the DFA state ($\mathrm{st}(w_s):=0$). Each gadget's two endpoints have different
states ($\mathrm{st}(s)=0\ne1=\mathrm{st}(R)$ for $s\in P_-$; $1\ne0$ for the two gadgets of
$s\in P_+$), so the two assignments are on different keys, and gadget letters are fresh. All
colours match. Lower bound $\ge3$: two $-$ states and one $+$ state are always needed. $\square$

**Corollary (fixed-$k$ classification).** With Lemma 5:
(a) deterministic input with colour sets: $k=1$ in P, every fixed $k\ge2$ NP-complete;
(b) vertex-single-output deterministic input, and SSO input: $k\le2$ in P, every fixed $k\ge3$
NP-complete. Membership: guess the $k$-state simulator and check it by the product test (paper,
Thm. product). This settles, for deterministic/tree/bounded-depth inputs, the cases $k=2,3$ that
the earlier report `pfdm.tex` (not included) lists as unclassified in its open question 5, and shows $k$ is para-NP-hard
even on width-1 inputs. Answer to the track question: **PFDM on deterministic input is not FPT in
$k$ unless P=NP.**

**Corollary 3' (ETH in $D$).** By (E1) and Theorem 3 (and Theorem 5, Lemma 4 with (E2)), for every
fixed $k\ge2$ there is no $2^{o(D)}\mathrm{poly}(n)$ algorithm under ETH, already for deterministic
trees (where $D=|V|$). With Theorem 1, $2^{\Theta(D)}$ is the exact complexity for fixed $k\ge2$.

---

## 3. The Compression Theorem

**Definition.** A family $(\kappa(v))_{v\in W}$ of distinct non-empty subsets of $[l]$ is
*$r$-cover-free* if no member is contained in the union of $r$ (or fewer) other members.

**Lemma 6a (explicit cover-free families).** For $r\ge1$, $N\ge2$, $t=\lceil\log_2N\rceil$,
$w=r(t-1)+1$ and $l=\lceil2e\,r^2t\rceil$, the greedy procedure that scans all $w$-subsets of $[l]$
and keeps a set when it meets every kept set in fewer than $t$ points keeps at least $N$ sets, and
the result is $r$-cover-free. It runs in time $2^{l}\mathrm{poly}(N)=N^{O(r^2)}$. (For $r=1$, the
$\lfloor l/2\rfloor$-subsets of $[l]$ with $\binom{l}{\lfloor l/2\rfloor}\ge N$ suffice: Sperner.)

*Proof.* Cover-free: if $\kappa(x)\subseteq\bigcup_{j\le r}\kappa(u_j)$ then $w\le\sum_j|\kappa(x)
\cap\kappa(u_j)|\le r(t-1)<w$. Count: for a fixed $w$-set $A$, the fraction of $w$-sets $B$ with
$|A\cap B|\ge t$ is at most $\binom wt\binom{l-t}{w-t}/\binom lw\le\binom wt(w/l)^t\le(ew^2/(tl))^t
\le(er^2t/l)^t\le2^{-t}\le 1/N$ (using $w\le rt$ and $l\ge 2er^2t$). Each kept set blocks at most a
$1/N$ fraction of all $w$-sets (itself included), so while fewer than $N$ sets are kept an unblocked
set remains, and the scan finds it. $\square$

**Theorem 6 (Compression Theorem).** Let $F=(V,\{v_0\},Y,\tau,C,c)$ be deterministic, and suppose
that for every $y\in Y$ and every colour set $\beta$, at most $r$ vertices $v$ with $c(v)=\beta$
have a $y$-successor. Let $b$ be the number of colour sets occurring. Then one can compute in time
$\mathrm{poly}(n)\cdot|V|^{O(r^2)}$ a filter $\tilde F$ over the same $Y$ and $C$ with
$$|\tilde V|\le 1+b\,(2e\,r^2\lceil\log_2|V|\rceil+1)$$
such that **$F$ and $\tilde F$ have exactly the same deterministic complete simulators**; in
particular $\min(\tilde F)=\min(F)$, and $(F,k)$ and $(\tilde F,k)$ have the same answer for every $k$.
Moreover the information states of $\tilde F$ not containing the vertex $J$ below are in bijection
with the reachable vertices of $F$, with the same colours and transitions.

*Construction* (`constructions.compress`). For each colour set $\beta$ let $V_\beta=\{v:
c(v)=\beta\}$ and fix an $r$-cover-free family $(\kappa(v))_{v\in V_\beta}$ over a private ground set
$[l_\beta]$ (Lemma 6a). Vertices of $\tilde F$: a sink $J$ with $c(J)=C$ and $J\xrightarrow{y}J$ for
all $y$; bits $(\beta,i)$, $i\in[l_\beta]$, with colour $\beta$. Write
$\tilde\kappa(v)=\{\beta\}\times\kappa(v)$ for $v\in V_\beta$. Initial set $\tilde V_0=\tilde\kappa(v_0)$.
For $y\in Y$ and a bit $(\beta,i)$ let $D=\{v\in V_\beta:\delta(v,y)\text{ defined}\}$ and
$O=\{v\in D: i\in\kappa(v)\}$:
if $O=\emptyset$, $(\beta,i)\xrightarrow{y}J$; if $O=\{v\}$, $(\beta,i)\xrightarrow{y}u$ for every
$u\in\tilde\kappa(\delta(v,y))$; if $|O|\ge2$, no $y$-transition.

*Proof.* **Claim A.** For $v\in V_\beta$: if $\delta(v,y)=v'$ then
$\mathrm{post}(\tilde\kappa(v),y)=\tilde\kappa(v')$; otherwise $J\in\mathrm{post}(\tilde\kappa(v),y)$.
If $v\in D$, every bit $i\in\kappa(v)$ has $v\in O$, so it contributes $\tilde\kappa(v')$ (if
$O=\{v\}$) or nothing; and some bit has $O=\{v\}$, because $\kappa(v)\not\subseteq
\bigcup_{u\in D\setminus\{v\}}\kappa(u)$ ($|D\setminus\{v\}|\le r-1$). If $v\notin D$, then
$|D|\le r$ and $\kappa(v)\not\subseteq\bigcup_{u\in D}\kappa(u)$, so some bit of $\kappa(v)$ has
$O=\emptyset$ and goes to $J$.
**Claim B.** For every $s\in Y^*$: if $s\in\LI(F)$ then $V_{\tilde F}(s)=\tilde\kappa(\delta(s))$;
otherwise $J\in V_{\tilde F}(s)$. (Induction on $|s|$ with Claim A; once $J$ is present it stays,
since $J$ loops on every letter.) Hence $\LI(\tilde F)=Y^*$, $C(\tilde F,s)=c(\delta(s))=C(F,s)$ for
$s\in\LI(F)$, and $C(\tilde F,s)=C$ for $s\notin\LI(F)$.
Now a deterministic complete $F'$ output simulates $\tilde F$ iff $c'(\delta'(s))\subseteq
C(\tilde F,s)$ for all $s$, iff $c'(\delta'(s))\subseteq C(F,s)$ for all $s\in\LI(F)$, iff $F'$ output
simulates $F$. Every simulator of $\tilde F$ is complete (as $\LI(\tilde F)=Y^*$), and every
simulator of $F$ can be completed without new states (normal form lemma); so the minima agree.
Size: bits per bank $\le2er^2\lceil\log_2|V_\beta|\rceil+1$; transitions $O(|Y|\,|\tilde V|^2)$.
Codes are distinct inside a bank and banks are disjoint, and $J\notin\tilde\kappa(v)$, which gives
the bijection. $\square$

*Remarks.* (1) Merging the initial vertices (paper's merging lemma) gives one initial vertex at
the cost of one more vertex. (2) If $F$ is acyclic of depth $d$ one can keep $\tilde F$ acyclic by
using one bank per (depth, colour set) and a chain $J_1\to\dots\to J_{d+1}$ instead of the loop
(bits of depth $t$ go to $J_{t+1}$); I have not machine-checked this variant, so the theorems below
do not rely on it. (3) The theorem is a *succinctness* statement about world models: nondeterminism
lets a model with $O(\log|V|)$ states carry any bounded-appearance deterministic filter's entire
minimization problem, unchanged.

---

## 4. Double-exponential lower bounds in $|V|$

**Theorem 7 (main lower bound).** Assume ETH. For every fixed $k\ge2$ there is no algorithm that
decides $\min(F)\le k$ in time $2^{2^{o(|V|)}}\cdot\mathrm{poly}(n)$. Explicitly, there is no
$2^{o(2^{|V|/c})}\mathrm{poly}(n)$ algorithm for an absolute constant $c$ ($c=410$ suffices for
$k=2$). The hard instances have one initial vertex and two colours.

*Proof.* Take a 3-SAT instance as in (E1) ($N$ variables, $O(N)$ clauses, each variable $\le3$
occurrences). Theorem 3 gives a deterministic tree $F$ with $|V|=O(N)$ vertices, colour sets
$\{+\},\{-\},\{+,-\}$ ($b=3$) and appearance bound $r=5$, with $\min(F)\le2$ iff satisfiable.
Theorem 6 and the merging lemma give $\tilde F$ with $|\tilde V|\le 2+3(136\lceil\log_2|V|\rceil+1)
\le c\log_2 N$ for large $N$ (as $2e\cdot25<136$), input length $\mathrm{poly}(N)$, and the same answer.
An algorithm with running time $2^{2^{g(|\tilde V|)}}\mathrm{poly}(n)$, $g(m)=o(m)$, runs in time
$2^{N^{o(1)}}\mathrm{poly}(N)=2^{o(N)}$ on these instances, contradicting (E1). The same with
$2^{o(2^{|\tilde V|/c})}=2^{o(N)}$. For $k>2$ apply Lemma 5 $k-2$ times to $\tilde F$ (its proof works for arbitrary, also
nondeterministic, filters); this adds $k-2$ vertices. $\square$

**Theorem 8 (sharper bound for $k\ge3$; acyclic).** For a graph $G=(U,E)$, $|U|=N$, with oriented
edges, let $l$ be least with $\binom{l}{\lfloor l/2\rfloor}\ge N$ and let $\varphi:U\to\binom{[l]}{\lfloor l/2\rfloor}$
be injective (an antichain). The filter $F_G$ (`constructions.col_filter`) has vertices
$r,b_1,\dots,b_l,P,M$; $V_0=\{r\}$; $c(r)=c(b_i)=\{1,2\}$, $c(P)=\{1\}$, $c(M)=\{2\}$; transitions
$r\xrightarrow{a_u}b_i$ for $i\in\varphi(u)$, and for each edge $e=(u_e,w_e)$ with $A=\varphi(u_e)$,
$W=\varphi(w_e)$: $b_i\xrightarrow{y_e}P$ for $i\in A\setminus W$, $b_i\xrightarrow{y_e}M$ for
$i\in W\setminus A$, $b_i\xrightarrow{y_e}P$ and $b_i\xrightarrow{y_e}M$ for $i\notin A\cup W$, nothing
for $i\in A\cap W$. Then $F_G$ is acyclic with $|V|=l+3$, and $\min(F_G)=\chi(G)$. The variant
$F^{so}_G$ with $c(r)=\{1\}$, $c(b_i)=\{2\}$ is vertex single-output and has $\min=\chi(G)+1$.
Consequently, under ETH, for every fixed $k\ge3$ there is no algorithm deciding $\min(F)\le k$ in
time $2^{o(2^{|V|}/\sqrt{|V|})}\mathrm{poly}(n)$, even for acyclic filters with one initial vertex
and two colours; Theorem 1 gives $2^{O(k2^{|V|})}\mathrm{poly}(n)$.

*Proof.* Write $B_x=\{b_i:i\in\varphi(x)\}$. **Claim.** $\mathrm{post}(B_x,y_e)$ is $\{P\}$ if
$x=u_e$, $\{M\}$ if $x=w_e$, and $\{P,M\}$ otherwise. Indeed $P\in\mathrm{post}$ iff $\varphi(x)$ meets
$(A\setminus W)\cup\overline{A\cup W}$, and $M\in\mathrm{post}$ iff it meets
$(W\setminus A)\cup\overline{A\cup W}$. If $\varphi(x)=A$: it meets $A\setminus W\neq\emptyset$ (equal
sizes, $A\neq W$) and misses the other two parts: $\{P\}$. Symmetrically for $W$. If $\varphi(x)\notin
\{A,W\}$, then $\varphi(x)\not\subseteq A$ and $\not\subseteq W$ (antichain); if it meets
$\overline{A\cup W}$ we get both; otherwise $\varphi(x)\subseteq A\cup W$, and $\varphi(x)\not\subseteq A$
forces a point of $W\setminus A$, $\not\subseteq W$ a point of $A\setminus W$: both. So
$\mathrm{Reach}(F_G)=\{\{r\}\}\cup\{B_x\}\cup\{\{P\},\{M\},\{P,M\}\}$ and $\LI(F_G)=\{\varepsilon,a_x,
a_xy_e\}$, with $C(a_x)=\{1,2\}$ and $C(a_xy_e)$ equal to $\{1\}$, $\{2\}$, $\{1,2\}$ in the three cases.
These are exactly the constraints of the tree $T_G$ of Lemma 4 (where non-endpoints crash instead
of seeing $\{1,2\}$, which imposes nothing either), and the proof of Lemma 4 applies verbatim:
$\min(F_G)=\chi(G)$. For $F^{so}_G$: $\delta(\varepsilon)$ outputs 1, every $\delta(a_x)$ outputs 2, so
$\ge\chi+1$; the construction of Lemma 4 with an extra root state $q_0$ (colour 1, also used as the
target for $u_e$-classes) gives $\chi+1$.
ETH: by minimality of $l$, $N>\binom{l-1}{\lfloor(l-1)/2\rfloor}\ge2^{l-1}/\sqrt{2(l-1)}$, so
$2^{|V|}/\sqrt{|V|}\le 8\cdot2^l/\sqrt l\le 24N$. A $2^{o(2^{|V|}/\sqrt{|V|})}\mathrm{poly}(n)$ algorithm
decides $k$-colourability of $N$-vertex graphs with $O(N)$ edges in time $2^{o(N)}$ ($n=O((N+|E|)l)$),
contradicting (E2). $\square$

**Theorem 8' ($k=1$ is single-exponential).** $\min(F)=1$ is decidable in $O(2^{|V|}n|V|)$
(Theorem 1), and under ETH not in $2^{o(|V|)}\mathrm{poly}(n)$.

*Proof of the lower bound* (`constructions.k1_filter`). For a 3-CNF $\varphi$ with $N$ variables
and $M$ clauses: green chain $g_0\xrightarrow{y_{1,0},y_{1,1}}g_1\to\cdots\to g_N$,
$g_N\xrightarrow{z}\beta$ ($\beta$ blue); for each clause $j$ a green vertex $c_j$ with a self-loop on
every $y_{i,b}$ except when the literal "$X_i=b$" satisfies clause $j$, and $c_j\xrightarrow{z}\gamma$
(green); $V_0=\{g_0,c_1,\dots,c_M\}$. A string containing $\beta$ in its information state is
$wz$ with $w=y_{1,b_1}\cdots y_{N,b_N}$, and $V(wz)=\{\beta\}\cup\{\gamma:\ \text{some clause is
falsified by } b\}$. Every other non-empty information state is all green. So the single-state
simulator coloured green works iff $\varphi$ is unsatisfiable, and blue never works (at
$\varepsilon$). $|V|=N+M+3=O(N)$ by (E1); merge initial vertices for $|V_0|=1$. $\square$

So, in terms of the world-model size, **memoryless estimators cost $2^{\Theta(|V|)}$, and every
estimator with $\ge$ one bit of memory costs $2^{2^{\Theta(|V|)}}$** (under ETH).

---

## 5. Approximation in terms of $|V|$

**Theorem 9.** For every $\varepsilon>0$, unless P=NP, no polynomial-time algorithm approximates
$\min(F)$ within a factor $2^{(1-\varepsilon)|V|}$, even for acyclic filters with one initial vertex
and two colours. The factor $2^{|V|}$ is trivial (output $2^{|V|}-1$, since $1\le\min(F)\le D(F)<2^{|V|}$).

*Proof.* Apply (Z) with $\varepsilon'=\varepsilon/4$ and Theorem 8: $\min(F_G)=\chi(G)$ and
$N\ge2^{l-1}/\sqrt{2l}\ge2^{|V|-4}/|V|$. If the algorithm had ratio $\rho=2^{(1-\varepsilon)|V|}$, its
output would be $\le\rho N^{\varepsilon'}$ on YES and $\ge N^{1-\varepsilon'}$ on NO instances; and
$\rho N^{\varepsilon'}<N^{1-\varepsilon'}$ because $N^{1-2\varepsilon'}\ge2^{(1-\varepsilon/2)(|V|-4-\log_2|V|)}
>2^{(1-\varepsilon)|V|}$ for large $|V|$. $\square$

(The paper's Theorem det-approx gives $|V|^{1-\varepsilon}$ for deterministic input; for
nondeterministic input the right scale is $2^{|V|}$, and the problem is hard up to the trivial
ratio.)

---

## 6. Computational evidence (own code, exact)

`pfdm.py` has two independent exact deciders for "$\exists$ simulator with $\le k$ states": a SAT
encoding over the product $\mathrm{Reach}(F)\times[k]$ (CaDiCaL via python-sat; it discards
"free" information states all of whose descendants admit every colour), and a backtracking search
that builds the simulator lazily along the product, with no pruning. Commands (run in this
folder) and outputs (also in `evidence_log.txt`):

```
python3 tests.py col 1      colouring filters: 200/200 agree (min=chi, min=chi+1)            [Thm 8, both variants]
python3 tests.py colb 2     colouring filters: backtracking search = SAT = chi: 25 ok
python3 tests.py k1 1|2|3   k=1 filter: 300 trials agree (unsat 80, sat 220) / (63,237) / (66,234)   [Thm 8']
python3 tests.py k2 1|2|3   k=2 sample trees (+ padding to k=3): 300 trials agree (unsat 63, sat 237) / (57,243) / (69,231)  [Thm 3, Lemma 5; backtracking cross-check for <=3 variables]
python3 tests.py comp 1|2|3 compression: 150/400/400 random deterministic filters, min preserved and Det structure verified  [Thm 6]
python3 tests.py compk2 1|5 compressed k=2 instances: 40 agree (unsat 7, sat 33) / (unsat 5, sat 35)  [Thm 6+Thm 3]
python3 test_so3.py 1 150   single-output deterministic trees, k=3: 150 agree (unsat 47, sat 103)   [Thm 5]
python3 test_so3.py 2 150   single-output deterministic trees, k=3: 150 agree (unsat 35, sat 115)
python3 test_pipeline.py 7 40  pipeline (compress+merge+pad, k=3): 40 agree (unsat 7, sat 33)   [Thm 7 end-to-end]
python3 scale_col.py 1 60 8 / 2 120 6   e.g. N=120 |E|=308 |V(F)|=12 |Y|=428 D=124: min<=3 False, 3-col False
```

The random deterministic filters in `comp` have up to 9 vertices, 4 letters and colour sets
$\{a\},\{b\},\{a,b\},\{c\}$; for each, the test checks that every information state of
$\tilde F$ without $J$ is a code with the right colour, that every state with $J$ is free, and that
$\min(\tilde F)=\min(F)$ (SAT; backtracking on $F$ for $|V|\le5$ and on $\tilde F$ when it has
$\le12$ vertices). `scale_col.py` compares $\min(F_G)\le3$ against a direct SAT 3-colouring
encoding on random graphs near the threshold: a 12-vertex filter carries the 3-colouring problem
of a 120-vertex graph. Sizes for Theorem 8 (`out_sizes.txt`): $N=10^6\Rightarrow|V|=26$,
$N=10^{12}\Rightarrow|V|=46$, and $2^{|V|}/(\sqrt{|V|}N)\in[9,17]$ throughout (constant, as claimed).
No test was ever observed to fail after the final code version.

---

## 7. Literature check (what I searched)

* Read: Zhang & Shell, *A fixed-parameter tractable algorithm for combinatorial filter reduction*,
  arXiv:2309.06664 (the task text attributes it to Rahmani–O'Kane; the arXiv record lists Zhang and
  Shell). It treats deterministic input with parameters $(\beta,m,\ell,\omega,d)$ (clique sizes and
  zipper-constraint structure), time $(2+\ell)^\omega2^{(\beta+d)(m+d)\log(m+d)}n^{O(1)}$. It does
  not consider $|V|$-of-a-nondeterministic-model, $D$, fixed $k$, or ETH. Our Theorem 3 shows its
  parameter set cannot be reduced to $k$ (or $m$) alone. It cites Saberifar et al. (JCSS 2017) for
  non-FPT results w.r.t. output size, treewidth and maximum observation appearances (I could not
  access that paper).
* arXiv API searches: `"consistent DFA"`, `"DFA identification"`, `"exponential time hypothesis"
  AND automata`, `"combinatorial filter" AND parameterized`, `"double exponential" AND
  "exponential time hypothesis" AND automat`, `"minimum consistent" AND automaton`,
  `"positive and negative examples"`. Read Lingg–de Oliveira Oliveira–Wolf (arXiv:2206.10025:
  binary-alphabet DFA-consistency) and Dumitru–Yoshinaka–Shinohara (arXiv:2601.12621:
  single-string samples); neither treats a fixed number of states. Semantic Scholar was mostly
  rate-limited; it located Fernau–Heggernes–Villanger, *A multi-parameter analysis of hard problems
  on deterministic finite automata*, JCSS 2015, which I could not read (publisher site blocked).
  **That paper may already contain NP-hardness of DFA consistency for a fixed number of states
  (Theorem 3 / Lemma 4); I cannot exclude it.** The earlier report's literature notes (not included) list
  Zhang (Acta Inf. 2020): $K$-colouring $\le$ consistent DFA with $K+1$ states, i.e. fixed $k\ge4$.
* The compression idea (encoding $N$ objects by $O(\log N)$-bit codes so that a parameter becomes
  logarithmic, yielding $2^{2^{o(p)}}$ ETH bounds) is the technique of Cygan–Pilipczuk–Pilipczuk
  (*Known algorithms for Edge Clique Cover are probably optimal*, SODA 2013/SICOMP 2016). I found
  no application to automata/filter minimization, and no double-exponential ETH bound for any
  DFA-minimization-from-NFA-type problem. The cover-free-family construction is standard
  (Erdős–Frankl–Füredi; Porat–Rothschild give $O(r^2\log N)$ explicitly); Lemma 6a is a
  self-contained greedy version.

Novelty assessment, honestly: Theorem 1 is routine. Theorems 3 and 5 are short and may be folklore
in grammatical inference (see the FHV15 caveat). The genuinely new parts, as far as I could
check, are the Compression Theorem 6 and its consequences: the ETH-tight $2^{2^{\Theta(|V|)}}$ bound
(Theorems 7, 8), the single- vs double-exponential dichotomy between $k=1$ and $k\ge2$ (Theorem 8'),
and the $2^{(1-\varepsilon)|V|}$ inapproximability (Theorem 9).

---

## 8. Hostile self-review

* *ETH reductions must be polynomial (or $2^{o(N)}$).* All are polynomial; Lemma 6a costs
  $N^{O(r^2)}=N^{O(1)}$ for $r=5$. The compressed instances have $n=\mathrm{poly}(N)$ and $|V|=O(\log N)$,
  so $\mathrm{poly}(n)$ factors are harmless.
* *Large alphabet.* The lower bounds use $|Y|=\Theta(N)$. This is essential: if $|Y|=O(1)$ then
  $n=O(|V|^2|Y|)$ and a polynomial reduction from 3-SAT to instances with $|V|=O(\log N)$ would
  compress NP instances to polylog size. **For $|Y|=2$ the $|V|$-parameterized complexity is open**
  (the problem is then NEXP-complete with $n=\mathrm{poly}(|V|)$, so the question is about the
  deterministic time of NEXP-complete problems).
* *Gap between upper and lower bound for general $k$:* $2^{2^{2|V|}}$ vs $2^{2^{|V|/c}}$, both
  $2^{2^{\Theta(|V|)}}$, but the constant in the inner exponent is not settled; in terms of $D$,
  $2^{O(D\min(k,D))}$ vs $2^{\Omega(D)}$. Is there a $2^{O(D\log D)}$ algorithm for general $k$?
  (For tree-shaped $\Det(F)$ guessing a state per info state gives $2^{O(D\log k)}$.) Open.
* *Theorem 7's constant* ($c=410$) is crude; for $k\ge3$ Theorem 8 gives the clean bound.
  The $\sqrt{|V|}$ loss in Theorem 8 comes from Sperner's bound and I do not know whether it is real.
* *Normal form use in Theorem 3/5:* single-output states are WLOG (paper's normal form lemma), and
  "two states with distinct outputs" follows from $\varepsilon$ and $z$ having disjoint admissible sets.
  In Theorem 5 the step "$\delta(B_i,a)\in\{B_0,B_1\}$ whenever a $T$-node in $B_i$ has an $a$-child"
  uses that all $T$-nodes are $-$ vertices; transitions into $A$ on $T$-letters can only occur from
  states with no such child, and are redirected without affecting runs on $T$.
* *Theorem 8 vs Lemma 4:* in $F_G$, non-endpoints see $\{1,2\}$ after $y_e$ instead of crashing.
  Both impose nothing, but the upper-bound construction must still define $\delta(q_j,y_e)$; it is
  defined for all $(j,e)$ (to $q_1$ or $q_2$), so every $a_xy_e$ is covered.
* *Compression requires the appearance bound per (letter, colour bank)*; Theorem 3's instances
  satisfy it with $r=5$ (the bound $B+2$ is proved in Theorem 3; `tests.max_appear` printed e.g. $r=3$ on the small
  random formulas).
* *SSO is not preserved by compression* (the sink $J$ has every colour). Whether SSO filters admit
  $2^{2^{\Omega(|V|)}}$ lower bounds is open; a crash-based code cannot work for sparse conflict
  graphs (an SSO conflict must be witnessed by strings on which non-endpoints crash or agree, and
  bit-wise survival is monotone), which is consistent with SSO being the open case of the paper.
* Remark (2) after Theorem 6 (acyclic compression) is a sketch and is not used.

---

## 9. The full parameter frontier (combining the team paper and this file)

| parameter | status | source |
|---|---|---|
| $k$ (general input) | para-PSPACE-hard ($k=1$ PSPACE-c., even $|Y|=|C|=2$) | paper |
| $k$, deterministic input | para-NP-hard: $k=1$ P, every fixed $k\ge2$ NP-c. (trees, depth 3) | Thm 3, L4, L5 |
| $k$, single-output det. / SSO | $k\le2$ P, every fixed $k\ge3$ NP-c. | Prop 2, Thm 5 |
| $|V|$ | FPT, $2^{2^{\Theta(|V|)}}$ ETH-tight, already for each fixed $k\ge2$; $k=1$: $2^{\Theta(|V|)}$ | Thm 1, 7, 8, 8' |
| $D=|\Reach(F)|$ | FPT; fixed $k\ge2$: $2^{\Theta(D)}$ (ETH) | Thm 1, Cor 3' |
| $|Y|$ | para-NEXP ($|Y|=2$, binary $k$); $|Y|=1$ coNP-c. | paper |
| $|C|$ | para-NEXP ($|C|=2$) ; $|C|=1$ trivial | paper |
| $|V_0|$, #nondeterministic vertices, fan-out | para-NEXP (1, 1, 2) | paper |
| #vertices with $>1$ colour | para-NEXP (0: vertex single-output) | paper |
| $\max_s|C(F,s)|$ | 2: NEXP-c.; 1 (SSO): NP-hard, in NEXP (binary $k$ open) | paper |
| cyclicity | acyclic still NEXP-c. | paper |
| width $\max|V_F(s)|$ | para-NP-hard (width 1, $k=2$) | Thm 3 |
| max appearances of an observation | para-NP-hard (5, deterministic, $k=2$) | Thm 3 |
| $(|V|,|Y|)$, $(k,D)$, $(k,|V|)$ | FPT (trivially, resp. Thm 1) | — |
| approximation in $|V|$ | $2^{(1-\varepsilon)|V|}$ NP-hard, $2^{|V|}$ trivial | Thm 9 |

**Open:** (1) $|V|$-parameterized complexity for $|Y|=2$; (2) the inner constant / $\sqrt{|V|}$ in
Theorem 8 and a $2^{O(D\log D)}$ algorithm for general $k$; (3) SSO parameterized by $|V|$;
(4) whether Theorems 3/5 appear in FHV15.

**What this means for estimator design.** Exact minimization cannot avoid, even in principle,
paying exponentially in the number $D$ of reachable belief states, and this is so already for
deciding whether *one bit* of memory suffices; since $D$ can be $2^{|V|}$ for a nondeterministic
model, the cost in model size is doubly exponential. Determinize-then-optimize (SAT on $\Det(F)$)
is therefore the right architecture, and $D$, not $|V|$, is the quantity that practitioners should
measure and try to reduce. By contrast, deciding whether a memoryless (one-state) estimator exists
is only singly exponential in the model size.
