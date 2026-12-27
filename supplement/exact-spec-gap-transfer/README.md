# Exact specifications: transferring gaps to SSO filters, and a barrier for the SUBCUBE route

> **Supports:** theory paper §9.2 and Appendix C item 3; the floor identity used with Thm 5.2.
>
> **Read the paper first;** this is the working report behind it, written during the research rounds
> (see [`docs/PROCESS.md`](../../docs/PROCESS.md)). The `refute*/` subfolders hold the checking agents' reports.
>
> **Internal labels used below:** Theorem B = Thm 5.2; Bin = Thm 6.2; T1–T3 are this folder's own theorems (cited by the paper as "T1 there").
>
> `pfdm.tex` is the project's earlier report, which is not included; its labels map to the theory paper as in [`../INDEX.md`](../INDEX.md#labels-of-the-earlier-report-pfdmtex).

*Original title of the working report:* Track sso-gap: multiplicative gaps for SSO minimisation. A transfer theorem, a product calculus, and a PSPACE barrier for the SUBCUBE route

All files are under `supplement/exact-spec-gap-transfer`: code in `code/`, Lean in `lean/`,
literature notes in `lit/`.

**Revision note (post-refutation).** Three independent refuters found no broken or fatal claim. This version
applies their fixes:
* status labels corrected (T2, W);
* the T1 remark rephrased (Theorem B is not wrong); the Bin clause proved, and the $1+o(1)$ loss removed;
* C3.2 extended to $\delta\ge1/\mathrm{poly}(m)$;
* the constant written as $c>\ln3$; "sharp ceiling" withdrawn;
* the weights version of W restricted to a common poly-bit denominator;
* missing prior work cited (Young; Gutoski–Wu; Fortnow–Impagliazzo–Kabanets–Umans; Geller–Stahl);
* the instance count corrected from 245 to 190, and the `nan` LP entry rerun;
* the unary-$k$ NP remark attributed to pfdm.tex Cor. `cor:sso`;
* the interval obstruction labelled a heuristic.

New in this version:
* Lean proofs of the cover half of T2(b), T1's floor identity, and T1's ratio bounds, with and without Bin;
* Proposition S: polynomially bounded thresholds put SUBCUBE-HIT in $\Sigma_2^p$;
* strength-3 covering-array data.

## 0. Verdict first

**I did not prove multiplicative NEXP-hardness for SSO PFDM or DISJOINT-SEP.** That holds for constant factors as
well as for $2^{n^c}$. What I did prove explains why the two suggested routes fail, and where any success would
have to come from.

| # | Statement | Status |
|---|---|---|
| **T1** (transfer) | Any NEXP-hard gap $h\le A$ vs. $h\ge B$ for SUBCUBE-HIT gives an NEXP-hard gap of ratio $>B/(A+1)$ for SSO PFDM (acyclic, 2 colours; also with 2 observations via Bin) and for DISJOINT-SEP. On the image of Theorem B, $\min(F_N)$ determines $h$ exactly: $h=\lfloor\min(F_N)/T\rfloor$. | proved, from sso-upper Theorem B. Arithmetic in Lean (`floor_identity`, `ratio_bound`, `ratio_bound_bin`) |
| **T2** (product calculus) | For concatenation products: $\tau^*(\mathcal F\times\mathcal G)=\tau^*(\mathcal F)\tau^*(\mathcal G)$, and $\tau^*(\mathcal F)\,h(\mathcal G)\le h(\mathcal F\times\mathcal G)\le h(\mathcal F)h(\mathcal G)$. Moreover $h\le(1+m\ln 3)\tau^*$, so $\tau^*(\mathcal F)^k\le h(\mathcal F^{\times k})\le\tau^*(\mathcal F)^k(1+km\ln3)$. In general $h$ is **not** multiplicative: for the $C_5$ family, $h(\mathcal C\times\mathcal C)=8<9$. | proved. (b) both halves (`packing_product`, `cover_product`) and (c) (`hit_lower`) are machine-checked. (d) is classical and (f) is a SAT computation |
| **T3** (PSPACE approximation) | Given an NFA (or DFA) presenting $\mathcal F\subseteq\{0,1,*\}^m$, a PSPACE algorithm outputs $\tilde\tau\in[\tau^*,(1+\varepsilon)\tau^*]$. Hence $h$ is approximable within $(1+\varepsilon)(1+m\ln3)$ in PSPACE. | proved modulo one cited theorem (Luby–Nisan's NC solver for positive LPs) and the standard depth-to-space scaling |
| **C3** (barrier) | Suppose GapSUBCUBE is NEXP-hard with ratio $g(m)\ge(1+\varepsilon)(1+m\ln3)$ (e.g. $c\cdot m$ with a constant $c>\ln3$, for large $m$). Or suppose GapSUBCUBE with a *fractional* NO side ($\tau^*>(1+\delta)A$) is NEXP-hard for some $\delta\ge1/\mathrm{poly}(m)$. Then NEXP = PSPACE. So, unless NEXP = PSPACE, the SUBCUBE route (the N2 proof) cannot give an SSO ratio of $\omega(n)$, let alone $2^{n^c}$. Polynomial-length powering of a base family cannot give more than a $(1+o(1))\cdot O(m)$ amplification. | proved, modulo T3 |
| **W** (elementary barrier) | Suppose a reduction's soundness is certified by a poly-time samplable (or PSPACE-computable) distribution on patterns under which every point has weight $<1/A$. Then the language is in PSPACE. This holds even for gap $1$, with no LP theory. | proved; only the averaging step is in Lean (`heavy_point`) |
| **P4** (N1 cap) | For every Exp-Tiling instance, $K\le\tau^*\le h\le 3K/2$. The N1 family can never yield a ratio above $3/2$. | proved, plus data |
| **S** (small thresholds) | $h(L(N))\le A$ with $A\le\mathrm{poly}(m)$ is in $\Sigma_2^p$. So any NEXP-hard SUBCUBE gap needs superpolynomial thresholds, unless NEXP $\subseteq\Sigma_2^p$ | proved (elementary) |
| **P5** (filler cap) | If every cross-address pattern contains a fixed "universal filler" point at each of its addresses, then $\max(h(\mathcal P),\tau_A(\mathcal M))\le h\le h(\mathcal P)+\tau_A(\mathcal M)$. Such designs never give a ratio above $2$ beyond the hardness of their pure and address parts. | proved |
| **O** | Constant-factor NEXP-hardness for SUBCUBE-HIT, and any multiplicative NEXP-hardness for SSO in general | **open**. By C3, a constant factor for SUBCUBE-HIT must live inside the LP integrality gap, which is at most $O(m)$. Covering arrays exhibit a gap of $\Theta(\log m)$; no family with a gap of order $m$ is exhibited |

The headline is **negative**:

> Relative to NEXP ≠ PSPACE, the approximability threshold of SUBCUBE-HIT lies between $1+2^{-\Theta(m)}$ and
> $O(m)$. The lower end comes from N1's exact hardness, for N1 instances with $b=O(n)$; the upper end from T3. The
> window is exponentially wide, and I do not know where in it the truth lies. T3 is a ceiling, not a tight one.

Every SSO hardness gap obtained through SUBCUBE-HIT inherits this ceiling. The exponential gap of approx B* for
general PFDM uses hypergraph colourings, whose colour classes are exponential objects. In SUBCUBE-HIT a colour
class is a single $m$-bit point, by the Helly property. That locality is exactly what puts the fractional
relaxation in PSPACE.

---

## 1. Definitions

* A *family* $\mathcal F\subseteq\{0,1,*\}^m$ is finite and nonempty.
* A point $\sigma\in\{0,1\}^m$ *lies in* $p$ ($\sigma\in p$) if $\sigma_i=p_i$ whenever $p_i\ne*$.
* $h(\mathcal F)$ is the least size of a set of points that hits every pattern.
* The *fractional hitting number* is
  $$\tau^*(\mathcal F)=\min\Bigl\{\textstyle\sum_\sigma y_\sigma:\ y\ge0,\ \sum_{\sigma\in p}y_\sigma\ge1\ \forall p\in\mathcal F\Bigr\}.$$
  By LP duality it equals
  $$\nu^*(\mathcal F)=\max\Bigl\{\textstyle\sum_p w_p:\ w\ge0,\ \sum_{p\ni\sigma}w_p\le1\ \forall\sigma\Bigr\}.$$
  A feasible $w$ is a *packing*.
* Pairwise consistent patterns have a common point (Helly). So $h=\chi$ and $\tau^*=\chi_f$ of the
  inconsistency graph: every independent set lies in the star of a point.
* **Product.** $\mathcal F\times\mathcal G=\{pq: p\in\mathcal F, q\in\mathcal G\}\subseteq\{0,1,*\}^{m+m'}$, by
  concatenation. Then $\sigma\sigma'\in pq$ iff $\sigma\in p$ and $\sigma'\in q$. The inconsistency graph of the
  product is the disjunctive (co-normal) product of the two graphs. If $\mathcal F,\mathcal G$ are presented by
  layered NFAs (DFAs) $N,N'$, then $\mathcal F\times\mathcal G$ is presented by their concatenation, a layered NFA
  (DFA) with $|N|+|N'|$ states.
* **GapSUBCUBE$_g$** is the promise problem on pairs $(N,A)$, with $N$ a layered NFA over $\{0,1,*\}$ of length
  $m$ and $A$ in binary:
  * YES if $h(L(N))\le A$;
  * NO if $h(L(N))>g(m)\,A$.

  **FracGap$_\delta$** has the same YES side, and NO side $\tau^*(L(N))>(1+\delta)A$.

---

## 2. Theorem T1: gaps transfer exactly through Theorem B

**Theorem T1.** Let $N$ be a layered NFA with $\mathcal F=L(N)\ne\emptyset$, and let $F_N$ be the acyclic SSO
filter of sso-upper Theorem B, with $n'=\lceil\log_2(P_{\max}+3)\rceil$, so that $T=2^{n'+1}-1\ge P_{\max}+3$. Then
$$h(\mathcal F)\,T<\min(F_N)<(h(\mathcal F)+1)\,T,\qquad\text{hence}\qquad h(\mathcal F)=\lfloor\min(F_N)/T\rfloor .$$
Consequently, a poly-time reduction to GapSUBCUBE with thresholds $(A,B)$, $B>A+1$, composes with
$N\mapsto(F_N,\ AT+P_{\max}+2,\ BT+3)$ to give a reduction to GapPFDM on SSO filters with ratio
$$\frac{BT+3}{AT+P_{\max}+2}>\frac{B}{A+1}.$$
The same holds for DISJOINT-SEP, since $\min_{sep}\in[hT+1,hT+P_{\max}+2]$ (quoted from sso-upper Theorem C).

It also holds with two observations, with the same bound $>B/(A+1)$ and no loss. This uses the paper's exact
alphabet reduction Bin, pfdm.tex Theorem `thm:B`: $\min(\mathrm{Bin}(G))=(|Y|+1)\min(G)+1$. The fact that Bin
preserves SSO and acyclicity is quoted from sso-upper §N2(a). With $c=|Y|+1$, the YES side is at most
$c(AT+P_{\max}+2)+1$ and the NO side at least $c(BT+3)+1$. Their ratio exceeds $B/(A+1)$ when $T\ge P_{\max}+3$
(Lean `ratio_bound_bin`).

*Proof.* Theorem B gives $\min(F_N)=hT+P+2$ with $1\le P\le P_{\max}$, where $n'=\lceil\log_2(P_{\max}+3)\rceil$.
Then $T=2^{n'+1}-1\ge2P_{\max}+5\ge P_{\max}+3$. Hence
$$hT<hT+3\le\min(F_N)\le hT+P_{\max}+2<(h+1)T .$$
The ratio bound follows from the two inequalities: YES gives $\min\le AT+P_{\max}+2<(A+1)T$, and NO gives
$\min\ge BT+3>BT$. The cross-multiplied forms, for the SSO bound $BT+3$ and the SEP bound $BT+1$, are Lean
`ratio_bound`. The floor identity $(hT+P+2)\,\mathrm{div}\,T=h$ is Lean `floor_identity`. $\square$

(This is a strengthening of Theorem B, not a correction. Theorem B's threshold statement, $h\le K$ iff
$\min\le KT+P_{\max}+2$, is correct under its condition $T>P_{\max}+1$. The floor formula, which Theorem B does
not state, needs $T\ge P_{\max}+3$: with $T=P_{\max}+2$, $\min(F_N)=(h+1)T$ is possible. Theorem B's own choice
of $n'$ gives $T\ge2P_{\max}+5$.)

T1 is routine, but it fixes the logic of the rest of this file. **For the N2 route, approximating SSO
minimisation is literally the same problem as approximating $h$,** on the image of Theorem B. In particular, an approximation algorithm for $h$
gives one for $\min(F_N)$ of the same ratio, up to $(h+1)/h$.

---

## 3. Theorem T2: the product calculus

**Theorem T2.** For all families $\mathcal F\subseteq\{0,1,*\}^m$ and $\mathcal G\subseteq\{0,1,*\}^{m'}$:

* (a) $h(\mathcal F\times\mathcal G)\le h(\mathcal F)\,h(\mathcal G)$.
* (b) $\tau^*(\mathcal F\times\mathcal G)=\tau^*(\mathcal F)\,\tau^*(\mathcal G)$.
* (c) $h(\mathcal F\times\mathcal G)\ge\max\{\tau^*(\mathcal F)h(\mathcal G),\ h(\mathcal F)\tau^*(\mathcal G)\}$.
* (d) $h(\mathcal F)\le H(\Delta)\,\tau^*(\mathcal F)\le(1+m\ln3)\,\tau^*(\mathcal F)$, where
  $\Delta=\max_\sigma|\{p\in\mathcal F:\sigma\in p\}|\le|\mathcal F|\le3^m$.
* (e) Hence, for $k\ge1$, $\tau^*(\mathcal F)^{k-1}h(\mathcal F)\le h(\mathcal F^{\times k})\le\min\{h(\mathcal F)^k,\ \tau^*(\mathcal F)^k(1+km\ln3)\}$.
* (f) Equality in (a) fails in general. The $C_5$ family $\mathcal C=\{0{*}{*}{*}0,\,10{*}{*}{*},\,{*}10{*}{*},\,{*}{*}10{*},\,{*}{*}{*}11\}$
  has $h(\mathcal C)=3$, $\tau^*(\mathcal C)=5/2$, and $h(\mathcal C\times\mathcal C)=8<9$.

*Proof.*

(a) If $H,H'$ hit $\mathcal F,\mathcal G$, then $H\times H'$ hits $\mathcal F\times\mathcal G$.

(b), upper bound. Take optimal covers $y,y'$ and use $y\otimes y'$:
$\sum_{\sigma\sigma'\in pq}y_\sigma y'_{\sigma'}=(\sum_{\sigma\in p}y_\sigma)(\sum_{\sigma'\in q}y'_{\sigma'})\ge1$.

(b), lower bound. Take optimal packings $w,w'$ and use $w\otimes w'$. For each point $\sigma\sigma'$,
$$\sum_{pq\ni\sigma\sigma'}w_pw'_q=\Bigl(\sum_{p\ni\sigma}w_p\Bigr)\Bigl(\sum_{q\ni\sigma'}w'_q\Bigr)\le1,$$
and its total is $\nu^*\nu'^*$. (Lean: `packing_product`; the upper half with the total identity is `cover_product`.)

(c) Let $H$ hit $\mathcal F\times\mathcal G$, and let $c_\sigma=|\{\sigma':\sigma\sigma'\in H\}|$.
* Fix $p\in\mathcal F$. For each $q\in\mathcal G$, the pattern $pq$ is hit by some $\sigma\sigma'\in H$ with
  $\sigma\in p$ and $\sigma'\in q$. So $\{\sigma':\exists\sigma\in p,\ \sigma\sigma'\in H\}$ hits $\mathcal G$,
  and $\sum_{\sigma\in p}c_\sigma\ge h(\mathcal G)$.
* So $y_\sigma=c_\sigma/h(\mathcal G)$ is a fractional cover of $\mathcal F$.
* Hence $|H|=\sum_\sigma c_\sigma\ge\tau^*(\mathcal F)h(\mathcal G)$.

The Lean statement `hit_lower` proves it in dual form: for every packing $w$ of $\mathcal F$,
$|H|\ge(\sum_pw_p)\cdot h(\mathcal G)$.

(d) This is the greedy/LP bound for set cover: Lovász 1975, Chvátal 1979. The universe is $\mathcal F$, and the
sets are the stars of points.

(e) Combine (c) inductively with (a), and (d) applied to $\mathcal F^{\times k}$, whose $\tau^*$ is $\tau^*(\mathcal F)^k$
by (b) and whose size is at most $3^{km}$.

(f) This is a computation, `code/test_product.py` (§8). The inconsistency graph is the 5-cycle, so $h=\chi(C_5)=3$ by Helly. The value $8$ was confirmed independently by all three refuters' own solvers; refuter 2 also found $h(C_7\times C_5)=8$ and $h(C_5^{\times3})=20$ with $\tau^*=15.625$. The lower bound $8$ already follows from (c):
$\lceil 2.5\cdot3\rceil=8$. $\square$

**Corollary T2.1 (what powering can and cannot do).** For any two families $\mathcal F_Y$ (YES) and
$\mathcal F_N$ (NO),
$$\frac{h(\mathcal F_N^{\times k})}{h(\mathcal F_Y^{\times k})}\le\Bigl(\frac{\tau^*(\mathcal F_N)}{\tau^*(\mathcal F_Y)}\Bigr)^{k}(1+km\ln3),\qquad
\frac{h(\mathcal F_N^{\times k})}{h(\mathcal F_Y)^{k}}\ge\Bigl(\frac{\tau^*(\mathcal F_N)}{h(\mathcal F_Y)}\Bigr)^{k}.$$
So $k$-fold powering amplifies exactly the *fractional* gap. An integral-only gap ($\tau^*$ the same on both sides)
is amplified by at most a factor $1+km\ln3$.

The answer to the question "is $h(F\times G)=h(F)h(G)$?" is therefore: no (f). The right invariant is $\tau^*$,
which is multiplicative. The base gap the product route would need is a FracGap. By C3 below, that is
PSPACE-decidable.

---

## 4. Theorem T3: SUBCUBE-HIT is $O(m)$-approximable in PSPACE

**Fact LN (Luby–Nisan, STOC 1993).** There is an NC algorithm that, given a positive LP with $N$ nonzero entries
and $\varepsilon>0$, outputs a $(1+\varepsilon)$-approximation of its value. It runs in parallel time
$\mathrm{polylog}(N)\cdot\mathrm{poly}(1/\varepsilon)$ with $\mathrm{poly}(N)$ processors. Equivalently, there is a
logspace-uniform family of Boolean circuits of depth $(\log N)^{O(1)}$ for constant $\varepsilon$, and size
$\mathrm{poly}(N)$.

I did not obtain the LN paper (the publisher is blocked). The statement is quoted as it appears in the abstract of
Jain–Yao, arXiv:1104.2502: "runs in (parallel) time poly(1/eps)·polylog(N), using poly(N) processors, and outputs
a value which is within multiplicative factor of (1+eps) … generalizes analogous result of Luby and Nisan [1993]
for positive linear programs" (`lit/abstracts.txt`, fetched abstracts, not kept). Width-independent successors are Allen-Zhu–Orecchia
(arXiv:1407.1925) and Peng–Tangwongsan–Zhang (arXiv:1201.5135, "NC parallel algorithm"). Independent confirmation
comes from Young, "Sequential and parallel algorithms for mixed packing and covering" (arXiv:cs/0205039, abstract
fetched, `lit/abstracts_round2.txt`, not kept). That paper gives a polylogarithmic-time parallel algorithm generalising "pure
packing and covering … by Michael Luby and Noam Nisan (1993)". The bit-level precision analysis is the one
ingredient I have not re-derived.

**Fact B (Borodin 1977; scaled).**
* *Setting.* Let $\{C_N\}$ be logspace-uniform fan-in-2 circuits of depth $d(N)$ and size $s(N)$. Let the input
  $z\in\{0,1\}^N$ be available through a procedure that computes any bit $z_i$ in space $S$.
* *Claim.* Then $C_N(z)$ can be computed in space $O(d(N)\log s(N)+\log N+S)$.
* *Proof.* Evaluate by depth-first search: keep the root-to-gate path, with $O(\log s)$ bits per level. Recompute
  gate descriptions with the uniformity machine, in space $O(\log s)$. Recompute input bits on demand.

This is the same "exponential-size NC is PSPACE" scaling used in QIP = PSPACE (Jain–Ji–Upadhyay–Watrous,
arXiv:0907.4737) for positive SDPs. Gutoski–Wu (arXiv:1011.2787, abstract fetched) package "parallel MWU for
min-max problems, hence collapse to PSPACE" as a general technique. **T3 is an application of this standard
technique, not a new method.**

**Theorem T3.** There is a polynomial-space algorithm that, given a layered NFA $N$ over $\{0,1,*\}$ of length $m$
and $\varepsilon\ge1/\mathrm{poly}(m)$ (in unary), outputs $\tilde\tau$ with $\tau^*(L(N))\le\tilde\tau\le(1+\varepsilon)\tau^*(L(N))$.
Consequently it can output $\tilde h=\tilde\tau(1+m\ln3)$ with $h\le\tilde h\le(1+\varepsilon)(1+m\ln3)\,h$.

*Proof.*

*The LP.* Index rows by all $3^m$ strings $p\in\{0,1,*\}^m$ and columns by all $2^m$ points. Put
$A[p,\sigma]=[\sigma\in p]$ if $p\in L(N)$, and $A[p,\sigma]=1$ for all $\sigma$ if $p\notin L(N)$.

*Padding does not change the value.* Each padding row says $\sum_\sigma y_\sigma\ge1$, which every feasible
cover of the nonempty $L(N)$ already satisfies. So the positive LP $\min\{\mathbf1^\top y: Ay\ge\mathbf1, y\ge0\}$
has value $\tau^*(L(N))$.

*Size and entries.* The LP has $N\le 6^m$ entries. Each entry is computable in polynomial time: test membership
of $p$ in $L(N)$ by simulating the NFA, and test $\sigma\in p$.

*Running the solver.* Apply Fact LN: depth $\mathrm{poly}(1/\varepsilon)(\log N)^{O(1)}=m^{O(1)}$ for
$\varepsilon\ge1/\mathrm{poly}(m)$, and size $2^{O(m)}$. Fact B then gives space $m^{O(1)}$.

*The bound on $h$.* It follows from T2(d). $\square$

**Corollary C3 (barrier).** Fix $\varepsilon>0$.
1. GapSUBCUBE$_g$ with $g(m)\ge(1+\varepsilon)(1+m\ln3)$ is in promise-PSPACE. The algorithm accepts iff
   $\tilde\tau\le(1+\varepsilon)A$.
   * YES: $\tau^*\le h\le A$.
   * NO: $\tau^*\ge h/(1+m\ln3)>(1+\varepsilon)A$.
2. FracGap$_\delta$ is in promise-PSPACE for every $\delta\ge1/p(m)$, $p$ a polynomial. Run T3 with
   $\varepsilon=\delta/2$ and accept iff $\tilde\tau\le(1+\varepsilon)A$.
   * YES: $\tilde\tau\le(1+\varepsilon)\tau^*\le(1+\varepsilon)A$.
   * NO: $\tilde\tau\ge\tau^*>(1+\delta)A>(1+\varepsilon)A$.
3. Hence, if either problem is NEXP-hard under poly-time (promise) many-one reductions, then NEXP $\subseteq$
   PSPACE, i.e. NEXP = PSPACE.
4. By T1 the same holds for every reduction to SSO PFDM or DISJOINT-SEP that factors through SUBCUBE-HIT followed
   by Theorem B. Under NEXP ≠ PSPACE, such a reduction has ratio $O(m)\le O(n)$; there $|V(F_N)|\ge m$.
   * In particular it cannot reach $2^{n^c}$, nor $n^{1+c}$.
   * Product amplification (T2.1). Powering $k\le\mathrm{poly}$ times multiplies the fractional ratio by its
     $k$-th power, and adds at most a factor $1+km\ln3$. A base FracGap with $\delta\ge1/\mathrm{poly}$ is already
     PSPACE-decidable. A base fractional gap with $\delta=1/\mathrm{superpoly}$ gives $(1+\delta)^k=1+o(1)$. In
     every case the powered gap is at most $(1+o(1))(1+km\ln3)=O(m_{\rm total})$, consistent with C3.1. So
     powering adds nothing beyond what C3.1 already permits.

**Proposition S (small thresholds).** Deciding $h(L(N))\le A$ with $A\le p(m)$ given in unary is in
$\Sigma_2^p$.

*Proof.* Guess $H$, $|H|\le A$. Then verify, universally, that no pattern $p$ lies in $L(N)$ while missing every
$\sigma\in H$. Each check is a poly-time NFA run plus $|H|$ subcube tests. $\square$

Hence, unless NEXP $\subseteq\Sigma_2^p$, every NEXP-hard SUBCUBE gap, multiplicative or not, has
superpolynomial YES thresholds. This is why N1 uses $K=2^{\Theta(m)}$. It is also consistent with pfdm.tex
Cor. `cor:sso`: SSO with polynomially bounded $k$ is in NP.

*Related prior work (cited from memory, not re-read).* Fortnow–Impagliazzo–Kabanets–Umans, "On the complexity of
succinct zero-sum games" (CCC 2005; Comput. Complexity 2008). $1/\tau^*(\mathcal F)$ is the value of the succinct
0/1 game "pattern player vs point player, payoff $[\sigma\in p]$". They show the exact value is EXP-complete, and
that additive approximations lie low in the polynomial hierarchy, via Lipton–Young sparse strategies.
* Additive $1/\mathrm{poly}$ accuracy on the value gives multiplicative accuracy on $\tau^*$ only when $\tau^*$
  is polynomial. That is the regime already covered, more simply, by Proposition S.
* So T3 adds the case of exponential $\tau^*$, at the price of PSPACE rather than a low PH level.

*Remarks on scope.*
* The barrier is conditional only on NEXP ≠ PSPACE (open, but universally believed). Given that, it is a proof
  that the route fails, not a heuristic.
* It says nothing about SSO instances that use closure non-trivially. The direct reductions of sso-hard and
  semantics are of this kind (§7).

---

## 5. Proposition W: an elementary barrier for "natural" soundness proofs

T3 rests on a cited NC theorem. The following weaker statement needs nothing.

**Proposition W.**
* *Setting.* Let $L$ be a language, and suppose a poly-time map $x\mapsto(N_x,A_x,D_x)$ satisfies the following.
  $D_x:\{0,1\}^{r}\to\{0,1,*\}^m$ is a circuit, $r$ is polynomial, and every output of $D_x$ lies in $L(N_x)$.
  * $x\in L$ ⇒ $h(L(N_x))\le A_x$.
  * $x\notin L$ ⇒ for every point $\sigma$, $\Pr_\rho[\sigma\in D_x(\rho)]<1/A_x$.
* *Claim.* Then $L\in$ PSPACE.

The same holds if the distribution is given by weights $w_p=c_p/D$: here $D$ is a common denominator of
polynomially many bits, and each $c_p$ is a poly-bit integer computable in polynomial space. (For arbitrary
PSPACE-computable rationals with distinct denominators, an iterated-arithmetic argument would be needed. I do not
claim that case.)

*Proof.*
* *YES.* Let $H$ be a hitting set with $|H|\le A_x$. Then
  $1\le\sum_{\sigma\in H}\Pr[\sigma\in D_x(\rho)]$, so some point has probability $\ge1/|H|\ge1/A_x$. (Lean:
  `heavy_point`.)
* *NO.* Every point has probability $<1/A_x$.
* *Algorithm.* Decide by computing $\max_\sigma|\{\rho:\sigma\in D_x(\rho)\}|$: enumerate $\sigma$ and $\rho$ with
  counters, in polynomial space.
* *Weights version.* Accumulate $\sum_{p\ni\sigma}c_p$, a sum of at most $3^m$ poly-bit integers, hence of
  poly-bit size, over all $p\in L(N_x)$ containing $\sigma$. Compare it with $D/A_x$. $\square$

*Relation to C3.* W's NO condition is itself a fractional certificate: $w/\max_\sigma w(\sigma)$ is a packing of
value $>A_x$, so $\tau^*>A_x$. W is the explicit-certificate form of C3.2. It needs no multiplicative gap and no LP
solver, because the certificate is handed to us.

*Why this matters.*
* Every label-cover/PCP soundness analysis I know for colouring proves "no colour class is heavy under the
  edge/vertex-induced distribution". Approx's Lemma 3.5 / Cor. 3.6 is one example; its weights are
  $\Pr_e[b(e)=b]2^{-m}$.
* In SUBCUBE-HIT a colour class is a single point (Helly). So "no heavy colour class" is a PSPACE-checkable
  statement about a polynomial-size object.
* So, unless NEXP = PSPACE, approx Theorem A cannot be transplanted *with its soundness template* to
  pattern-inconsistency graphs. Other soundness arguments are not excluded by W.

---

## 6. Caps for the natural encodings

**Proposition P4 (the N1 family is capped at 3/2).** For every Exp-Tiling instance $\mathcal T$, with
$K=2A$ ($A$ the number of addresses):
$$K\le\tau^*(\mathcal F(\mathcal T))\le h(\mathcal F(\mathcal T))\le\tfrac32K .$$

*Proof.*
* *Lower bound.* At each address, the two P1 patterns with $0{*}{*}$ and $1{*}{*}$ on the active block (111
  elsewhere) are disjoint. Over all addresses these $2A$ patterns are pairwise disjoint, so weight 1 on each is a
  packing.
* *Upper bound.* Take $\{pt(a,110),pt(a,001),pt(a,111)\}$ for every address $a$.
  * The first two are pair(0), which hits the gadget $\Gamma$ by Lemma N.1(b). The other blocks are 111, as P1
    requires.
  * Every P2–P5 pattern $pat(\alpha,L)$ contains $pt(a,111)$ for each $a\in\alpha$. The active block of $a$
    carries some $T_\ell\ni111$, and all other blocks are ${*}{*}{*}$ or some $T_{\ell'}\ni111$.
  * So $3A=\tfrac32K$ points suffice. $\square$

*Data* (`code/test_n1.py`, exact MaxSAT for $h$ and HiGHS LP for $\tau^*$ over the dominating candidates):
* YES instances: $h/K=\tau^*/K=1$.
* NO instances: $h/K\in[1.016,1.25]$ and $\tau^*/K\in[1.0,1.125]$, on 190 random instances (150 with $n=1$, 40 with $n=2$).
* Refuter 2 independently checked 27 instances with the original generator, including $\tau^*$ over all $2^{14}$
  points at $m=14$. The candidate set is dominating, so the candidate-restricted $\tau^*$ values are exact.
* The $\tfrac32K$ cheat cover was verified on all instances.

On tiny random tile sets the LP sometimes exceeds $K$ by unit propagation. T3 says this cannot persist as an
NEXP-hard separation.

**Proposition P5 (universal-filler designs are capped at 2).**
* *Setting.* Let each point $\sigma$ carry an address $\mathrm{ad}(\sigma)\in\mathcal A$ (for example a block of
  coordinates). Write $\mathrm{ad}(M)=\{\mathrm{ad}(\sigma):\sigma\in M\}$. Let
  $\mathcal F=\mathcal P\cup\mathcal M$, where every $P\in\mathcal P$ lies inside one address. Suppose there are
  points $u_a$ ($a\in\mathcal A$) with $u_a\in M$ for every $M\in\mathcal M$ and every $a\in\mathrm{ad}(M)$. Let
  $\tau_A(\mathcal M)$ be the least number of addresses meeting every $\mathrm{ad}(M)$.
* *Claim.* Then
  $$\max\{h(\mathcal P),\tau_A(\mathcal M)\}\le h(\mathcal F)\le h(\mathcal P)+\tau_A(\mathcal M)\le2\max\{h(\mathcal P),\tau_A(\mathcal M)\}.$$

*Proof.*
* *First inequality.* $\mathcal P\subseteq\mathcal F$, and the addresses of any hitting set meet every
  $\mathrm{ad}(M)$.
* *Second inequality.* Take an optimal hitting set of $\mathcal P$, plus $u_a$ for $a$ in an optimal address
  transversal. $\square$

N1 is the case where $u_a=pt(a,111)$. The filler is "1 on every non-active block", which is forced when
cross-address patterns may fix only 1s there; this is the reason N1 uses 1-only tests.

**Interval obstruction (a heuristic, not a theorem).** A pattern containing $\sigma$ and $\sigma'$ contains every point $z$ with
$z_i\in\{\sigma_i,\sigma'_i\}$. So a clause that is hit by points at two addresses $a,b$ also admits every address
in the Hamming interval $[a,b]$, with mixed data. In N1-style designs, where active blocks must be distinct within
a clause, this suggests that clauses can only join addresses at Hamming distance $O(\log m)$. The sketch: the $2^d$
addresses of an interval of dimension $d$ each need a distinct active block, and there are at most $4b\le m$
blocks, so $2^d\le m$. Making "needs a distinct active block" precise for arbitrary designs is not done.

A constant-factor reduction in this style would need a NEXP-hard **gap** CSP whose constraints live on small
Hamming subcubes of the address space and are recognisable by a polynomial-size automaton. I know no such PCP:
* exponential grid tilings repair any NO instance with a single defect line, so their violation fraction is
  $2^{-\Theta(n)}$;
* circuit-uniform PCPs are not automaton-recognisable.

This is not a theorem, only the reason the attempt stopped.

---

## 7. What is still possible, and what is open

1. **Window for SUBCUBE-HIT.** Relative to NEXP ≠ PSPACE, NEXP-hard gaps can exist only in $[1+2^{-\Theta(m)},\,O(m)]$.
   * The lower end is attained by N1: $K$ vs $K+1$ with $K=2^{\Theta(m)}$, for N1 instances with $b=O(n)$. There
     $K=2\cdot4^nb$ and $m=2n+\beta+12b$.
   * By C3, a gap inside the window must keep $\tau^*$ essentially equal on YES and NO instances. It must be an
     *integrality-gap* phenomenon.
   * Integrality gaps do exist. For $\mathcal F_2(m)$ = all patterns with exactly 2 fixed coordinates,
     $\tau^*=4$ and $h=\mathrm{CAN}(2,m)\sim\log_2m$ (Kleitman–Spencer / Katona). The data (`code/test_ca.py`)
     give $h=4,5,6,6,\dots,6$ for $m=3..10$, with LP value $\tau^*=4.0000$ at every $m$, including $m=10$
     (rerun). For strength 3, $\tau^*=8$ and $h=8,10,12,12$ for $m=4..7$, which matches the known
     $\mathrm{CAN}(3,m)$.
   * The integrality gap exhibited is therefore $\Theta(\log m)$. I exhibit no subcube family whose gap is of
     order $m$. The $O(m)$ upper bound comes from (d), and I do not know if it is attained.
   * So a $\Theta(\log m)$- or even $\Theta(m)$-factor NEXP-hardness is **not** excluded. It would require YES
     instances with "aligned" structure ($h\approx\tau^*$) and NO instances behaving like covering arrays
     ($h\approx\tau^*\log m$). I do not know how to make global (in)consistency switch that behaviour.
2. **SSO in general.** For SSO filters the det simulator's states are still poly-size objects. A member of a
   closed independent cover is a subset of $V$. This is why SSO PFDM-DEC with $k$ in unary is in NP. **This
   is not new:** it is pfdm.tex Corollary `cor:sso` (line 2334), restated in sso-upper. The argument: guess $k$
   independent sets and the transition table, and check $V_0\subseteq U_1$ and $U_i\cdot y\subseteq U_{\delta(i,y)}$
   with the polynomial-time relation Bad. Contrast general PFDM, which is PSPACE-complete already for $k=1$.
   * But the *closure* constraint is not a covering constraint. The natural LP over members (fractional closed
     covers) has no integrality bound I can prove.
   * So T3 does **not** extend to SSO in general. A multiplicative gap for SSO via closure-based reductions
     (sso-hard Thm 1, semantics Thm 1) remains open. Those reductions currently use exact budgets, so their gaps
     are additive.
3. **Open question (sharpest form).** Is approximating $h$ for DFA-presented families within some constant
   $c>1$ NEXP-hard? Equivalently, by T1, is the same true for SSO minimisation via the SUBCUBE route? Is
   SSO-PFDM approximable within $\mathrm{poly}(n)$ in PSPACE? (By S and `cor:sso`, the interesting regime is
   that of exponential $k$.)

---

## 8. Evidence: exact commands and outputs

Everything below is from scratch (`code/hit.py`: SAT with sequential-counter cardinality for $h$, HiGHS LP for
$\tau^*$). `code/n1gen.py` is a verbatim copy of sso-upper's `nexp/subcube_nexp.py`, used only as an instance
generator.

```
cd supplement/exact-spec-gap-transfer/code
python3 test_product.py 1 60      # run_product_s1.txt
random pairs: 60 checked, 0 failures, 0 with h(FxG) < h(F)h(G)
C5 family ['0***0', '10***', '*10**', '**10*', '***11'] h = 3 tau* = 2.5000
C5 x C5: h = 8  tau* = 6.2500  h(C5)^2 = 9
python3 test_product.py 2 100     # run_product_s2.txt
random pairs: 100 checked, 0 failures, 0 with h(FxG) < h(F)h(G)
```

The checks are: $\tau^*(F\times G)=\tau^*(F)\tau^*(G)$, both lower bounds of T2(c), T2(a), and T2(d) with the true
$\Delta$. They hold on 160 random pairs with $m,m'\in\{2,3\}$ and up to 7 patterns each.

```
python3 test_n1.py 7 150 1 4      # run_n1_n1.txt
SUMMARY YES 55 h/K range (1.0, 1.0) tau*/K range (1.0, 1.0)
SUMMARY NO  95 h/K range (1.0625, 1.25) tau*/K range (1.0, 1.125)
3K/2-point cheat cover valid on all 150
python3 test_n1.py 8 40 2 3       # run_n1_n2.txt  (4x4 grids)
SUMMARY YES 14 h/K range (1.0, 1.0) tau*/K range (1.0, 1.0)
SUMMARY NO  26 h/K range (1.015625, 1.25) tau*/K range (1.0, 1.125)
3K/2-point cheat cover valid on all 40
python3 test_ca.py 2 12           # run_ca2.txt (old: LP skipped at m=10, printed nan; m=11 timed out)
python3 test_ca.py 2 10           # run_ca2_v2.txt (LP now run at all m)
t=2 m=3 h=4 tau*=4.0000 ... t=2 m=5 h=6 tau*=4.0000 ... t=2 m=10 |F|=180 h=6 tau*=4.0000
python3 test_ca.py 3 7            # run_ca3.txt
t=3 m=4 h=8 tau*=8.0000; m=5 h=10; m=6 h=12; m=7 h=12 (tau*=8.0000 throughout)
```

Lean (Lean 4 + Mathlib, no `sorry`):

```
cd lean
\
  lake env lean ../supplement/exact-spec-gap-transfer/lean/Product.lean
'ProductHit.packing_product' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProductHit.hit_lower' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProductHit.heavy_point' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProductHit.cover_product' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProductHit.floor_identity' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProductHit.ratio_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProductHit.ratio_bound_bin' depends on axioms: [propext, Classical.choice, Quot.sound]
```

(The round-1 file `lean/Product_v1.lean` is not kept in this folder.)

* `packing_product` is T2(b)'s lower half. `cover_product` is the upper half, including the product of the totals.
* `floor_identity`, `ratio_bound` and `ratio_bound_bin` are the natural-number arithmetic of T1.
* `hit_lower` is T2(c), in the form $|H|\ge(\sum w)\,h(\mathcal G)$ for every packing $w$.
* `heavy_point` is the averaging step of Proposition W.

They are stated for arbitrary finite point/pattern types with arbitrary membership relations, so they cover
subcube concatenation as a special case.

**Not machine-checked:** T2(d) (classical), T2(f) (SAT), T3 (LN + Borodin), the PSPACE algorithm of W, S, P4,
P5. T1's arithmetic is checked, but its input, Theorem B, comes from sso-upper.

---

## 9. Literature checked

* Luby–Nisan 1993 (positive LP in NC): quoted via the Jain–Yao abstract (arXiv:1104.2502). Successors are
  arXiv:1407.1925 and arXiv:1201.5135.
* QIP = PSPACE (arXiv:0907.4737), for the NC-to-PSPACE scaling of positive programs.
* Young, arXiv:cs/0205039, and Gutoski–Wu, arXiv:1011.2787 (abstracts fetched, `lit/abstracts_round2.txt`, not kept). The
  first gives parallel packing/covering; the second gives parallel MWU leading to a PSPACE collapse as a general
  technique.
* Fortnow–Impagliazzo–Kabanets–Umans, succinct zero-sum games (CCC 2005), cited from memory; see §4.
* Geller–Stahl 1975, $\chi(G[H])=\chi_{\chi(H)}(G)$ (cited from memory). This is the classical source for the
  lower bound T2(c).
* Lovász 1975 and Chvátal 1979, for the $H(\Delta)$ integrality gap (standard, cited from memory).
* Kleitman–Spencer 1973 and Katona 1973, for $\mathrm{CAN}(2,m)$ (standard, cited from memory; my SAT data agree).
* Multiplicativity of $\chi_f$ under disjunctive/lexicographic products is classical (Scheinerman–Ullman,
  *Fractional Graph Theory*, ch. 3; cited from memory). I give a self-contained proof for patterns. The inequality
  $\chi(G\ast H)\ge\chi_f(G)\chi(H)$ is folklore in the same circle (the co-normal product contains the
  lexicographic product, and Geller–Stahl applies). I make no novelty claim for T2.
* arXiv searches for "succinct covering array" and for succinct LP/PSPACE combined with hitting sets found nothing
  relevant (`lit/arxiv_search.txt`). Semantic Scholar was rate-limited (HTTP 429).

**Novelty claim.** The pieces are standard. What is new is how they are assembled for this problem:
* T1 as the exact equivalence of SSO-via-N2 approximation with $h$-approximation;
* C3 as a ceiling on the SUBCUBE route, not known to be tight. It is an application of the standard
  parallel-MWU-to-PSPACE technique (Gutoski–Wu, QIP = PSPACE).
* the diagnosis that the Helly/point-locality of SUBCUBE-HIT is what separates it from the hypergraph-colouring
  route of approx B*.

---

## 10. Hostile self-review

1. **The main goal was not reached.** No multiplicative NEXP-hardness for SSO was proved, not even a constant
   factor. Everything positive here is either a transfer (T1) or a ceiling (C3, W, P4, P5).
2. **T3 depends on a cited theorem I could not read in full.** The risk is in finite-precision details of the NC
   implementation. That LN is genuinely NC (bit-level) is standard and is restated by Jain–Yao and
   Peng–Tangwongsan–Zhang. The scaling to PSPACE is the textbook depth-to-space simulation, and it has been carried
   out in print for the harder SDP case (QIP = PSPACE).
   * If T3 were to fail, W still excludes every reduction whose soundness is certified by samplable weights.
   * T2.1 still shows that powering amplifies only $\tau^*$.
3. **C3 is conditional on NEXP ≠ PSPACE**, and **scoped to the SUBCUBE route.** It does not touch closure-based
   SSO reductions. I state this in §4 and §7.2. Overstating C3 as "SSO has no large gap" would be wrong.
4. **The ratio in C3 is in terms of $m$.** For SSO instances from Theorem B, $m\le|V|\le n$, so "$O(m)$" implies
   "$O(n)$". Gaps polynomial in $n$ (e.g. $\Theta(\log n)$) are not excluded.
5. **P4/P5 are about specific designs.** They explain why the attempted constructions stop at $3/2$ or $2$; they
   are not lower bounds on all reductions.
6. **The test data are small** ($n\le2$, $m\le 30$). They check the inequalities and the N1 cap; they cannot test
   asymptotic claims, which rest on the proofs.
7. I re-derived T1 from the statement of Theorem B, using $\min=hT+P+2$, $P\ge1$ and Theorem B's choice of
   $n'$, and nothing else from sso-upper.
8. **Round-1 bookkeeping errors, now fixed.** The instance count was misreported as 245; it is 190. One LP
   entry was printed as `nan`; it has been rerun. The unary-$k$ remark was presented without its source. Statuses
   were overstated for T2 and W.
9. **W's weights clause** is now restricted to a common denominator. The general version is plausible but not
   argued.
