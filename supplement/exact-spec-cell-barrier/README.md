# Exact specifications: no multiplicative gap from cell-certified soundness

> **Supports:** theory paper Appendix C items 3 and 5.
>
> **Read the paper first;** this is the working report behind it, written during the research rounds
> (see [`docs/PROCESS.md`](../../docs/PROCESS.md)). The `refute*/` subfolders hold the checking agents' reports.
>
> **Internal labels used below:** Theorem K = Appendix C item 3; the family Y_n = Appendix C item 5.
>
> **Quick check** (from the repository root): `(cd supplement/exact-spec-cell-barrier/code && python3 -B compactfam.py 4)`
>
> `pfdm.tex` is the project's earlier report, which is not included; its labels map to the theory paper as in [`../INDEX.md`](../INDEX.md#labels-of-the-earlier-report-pfdmtex).

*Original title of the working report:* Track gap-lc (round 3, revised after refutation): multiplicative hardness for SSO / DISJOINT-SEP. Negative result: a barrier for cell-certified soundness proofs, and a linear-size family on which closure beats every cell argument

All files are under `supplement/exact-spec-cell-barrier`:
- `code/`: from-scratch Python (pysat, scipy/HiGHS);
- `lean/CellCover.lean`: Lean 4 + Mathlib, 0 errors, no `sorry` (re-checked after revision: `lean/lean_output_r3fix.txt`);
- `lit/`: search logs and literature notes (the fetched CLN text, `lit/cln.txt`, is third-party and not kept);
- `refute1/ refute2/ refute3/`: the refuters' independent re-implementations (kept; cited below);
- `FINAL_pre_refute.md`: the version before this revision (not kept in this folder; superseded, see docs/PROCESS.md).



**Changes made in response to the three refutation reports** (all accepted):
1. Theorem K: status lowered from "machine-checked" to "proved; parts in Lean". K(3) no longer cites Helly (it is not needed). Scope restated: K covers arguments that use only *pairwise cell conflicts*, **not** arguments that use determinism under extension. The claim about "all known hardness proofs" is withdrawn. Prior work added: the consistency-graph colouring relaxation of DFA identification (Heule–Verwer 2010; Coste–Nicolas 1997) and the ISFSM incompatibility-graph bound.
2. The "no amplification of K vs K+1 gaps" remark was **broken**. It is now restricted to threshold-independent value maps such as product powering, and removed from the list of necessary conditions.
3. Consequence 2 of Corollary B: "the NO instances must" is corrected to "infinitely many NO instances must".
4. CLN item: the samplability assumption and the "full NO lower bound" requirement are stated explicitly. The item is rephrased as excluding α-certified CLN-type soundness proofs, not "succinct Pitt–Warmuth" as a whole. PW93 is marked unread.
5. Proposition H1: restricted to *pure* LY pattern families (no auxiliary patterns) and to the 2-part hypercube system. "Feige" is dropped from the claim.
6. Theorem Q: **strengthened** using refuter 2's compact family $Y_n$, which I re-verified with my own code and for which I proved the exact value. $|V|=4n+3$, $\kappa=3$, $\min_{sep}=n+1$ **exactly for every $n$**, so $\min/\kappa=\Omega(|V|)$ (previously $\Omega(\sqrt{|V|})$ with exact value only for $n\le6$). Also stated: this ratio ($\approx|V|/12$) is still below the B1 threshold ($\approx0.69|V|$), so it does not show closure escaping B1 quantitatively. "The only remaining place" is withdrawn; there are two remaining routes.
7. The section 7 conditions are now presented as necessary conditions on *soundness proofs of the analysed templates*, not on reductions.

## 0. Verdict

**I did not obtain multiplicative NEXP-hardness for SSO PFDM or DISJOINT-SEP**, neither a constant factor nor $2^{n^c}$. The round explains why the two suggested routes fail *in the form in which their soundness is usually proved*:
- succinct Pitt–Warmuth/CLN;
- succinct label cover → set cover (Lund–Yannakakis hypercube).

It also proves that one kind of argument escapes the round-2 barrier: closure (determinism under extension).

| # | Statement | Status |
|---|---|---|
| **K** (cell-cover theorem) | For every SSO filter / DISJOINT-SEP instance, let $\kappa$ be the least number of Bad-independent sets covering all cells, ignoring closure. Then $\kappa\le\min$, $\kappa=h(\mathrm{Pat}(F))$ (SUBCUBE-HIT on the instance's own states), $\kappa=\chi$(cell-conflict graph), and $\kappa_f=\tau^*$. | proved. Lean: K(1) for SEP from first principles (`Sep.cellCover_of_separator`, no axioms); the two pointwise lemmas behind K(2) (`indep_mem_pat`, `union_indep`). The numeric identities K(2)–K(4) and the SSO version are paper proofs |
| **P** (PSPACE approximation of $\kappa$) | In PSPACE one can compute $\tilde\kappa_f\in[\kappa_f,(1+\varepsilon)\kappa_f]$, hence $\kappa$ within $(1+\varepsilon)(1+|V|\ln2)$. | proved modulo the cited NC positive-LP theorem (Luby–Nisan), as round-2 T3 |
| **B** (barrier for cell-certified soundness) | Take a reduction with YES ⇒ $\min\le A$. If its NO side is certified by (B1) $\kappa>gA$ with $g\ge(1+\varepsilon)(1+|V|\ln2)$, or (B2) $\kappa_f>(1+1/\mathrm{poly})A$, or (B3) a poly-time samplable distribution on words under which every independent set has mass $<1/A$, then the language is in PSPACE. | B1, B2 modulo P; **B3 elementary** |
| **CLN** | (a) CLN's sample sets need $2^n$-state NFAs. (b) An NFA-presentable variant whose *full* NO lower bound is CLN's prefix-colouring argument, fed by a succinct colouring gap whose NO side is certified by small independence number over a uniformly samplable vertex set, yields a B3 certificate. | proved (scope as stated) |
| **H** (Helly collapse) | $h\le\chi(G_{co})$ for every subcube family. For *pure* LY hypercube pattern families (balanced projections, $L_W$ odd), $h\le|U|+|W|$ on every label-cover instance, under every subcube encoding of those patterns. | proved. Lean: `points_of_coloring` (general form); the H1 majority step is on paper |
| **Q′** (closure beats cells, linear) | DISJOINT-SEP family $Y_n$: $|V|=4n+3$, $\kappa=3$, $\min_{sep}=n+1$ exactly. SSO version: $\kappa\le4$, $\min=n+2$. So $\min/\kappa=\Omega(|V|)$. | proved. Lean: `Index.lower` (lower bound, abstract). Upper bound: explicit DFA, checked by code for $n\le9$ |
| **O** | (i) Is $\min/\kappa$ superlinear (or $2^{\Omega(n)}$) on some poly-NFA family? (ii) Is $\min$ PSPACE-approximable within $\mathrm{poly}(|V|)$? (iii) Is there a constant-factor NEXP-hard gap? | open |

The headline is negative but bounded in scope. Round 2's barrier was proved for the SUBCUBE route. By Theorem K, the same barrier applies to every soundness proof that lower-bounds the number of states only through **pairwise conflicts between cells** (a colouring of cells), whatever the route. CLN's soundness argument is of this kind, and so are the set-cover soundness arguments analysed in §5.

Two routes remain open:
- **closure-based** soundness, which uses that the state after $wy$ is a function of the state after $w$. Theorem Q′ proves it can force $\Omega(|V|)$ times more states than any cell argument sees;
- **κ-certified soundness through an integrality gap** $\chi/\chi_f$ of the cell-conflict graph, with no B3 certificate.

I could not use either to build a NEXP-hard multiplicative gap.

---

## 1. Setting

Both problems are handled at once through the cell lemma: sso-upper Lemma 1.2 for SSO, and Lemma 2.1 for SEP.

* **SEP.** One NFA $(V,I,\delta)$ with disjoint final sets $F_1,F_0$ and $L(F_1)\cap L(F_0)=\emptyset$.
  * $\min_{sep}$ is the least size of a complete DFA that accepts $L(F_1)$ and rejects $L(F_0)$.
  * $\mathrm{Bad}$ is the least backward-closed symmetric relation containing $F_1\times F_0\cup F_0\times F_1$. Equivalently, $(u,v)\in\mathrm{Bad}$ iff some word $x$ leads $u$ into $F_1$ and $v$ into $F_0$, or vice versa.
* **SSO.** A filter with vertex set $V$ and the relation Bad of sso-upper §1, computable in polynomial time.
* **Common definitions.**
  * The *cell* of a word $w$ is $S(w)=\delta(I,w)$. *Cells* are the non-empty $S(w)$.
  * Cells are independent (contain no Bad pair): a Bad pair inside $S(w)$ would put a word into both languages, or break SSO.
  * $\min$ is the least size of a **closed** independent cover: $U_1,\dots,U_k$ independent, $I\subseteq U_1$, and $U_i\cdot y\subseteq U_j$ for some $j$ whenever $U_i\cdot y\neq\emptyset$ (cell lemma).
* **$\kappa(F)$** is the least $k$ such that independent $U_1..U_k$ exist with every cell inside some $U_i$. There is no closure requirement.
* **$\kappa_f(F)$** is the LP relaxation: $\min\sum_U y_U$ over independent $U$, subject to $\sum_{U\supseteq S}y_U\ge1$ for every cell $S$.
* **$\mathrm{Pat}(F)\subseteq\{0,1,*\}^V$.** For each cell $S$, $\mathrm{pat}(S)$ is $1$ on $S$, $0$ on $\mathrm{Bad}(S)=\{v:\exists u\in S,\ (u,v)\in\mathrm{Bad}\}$, and $*$ elsewhere. This is well defined because cells are independent.

A useful fact used below: **independence is preserved by steps.** If $U$ is independent, so is $\delta(U,a)$, because Bad is backward closed.

## 2. Theorem K (cell covers)

**Theorem K.** For every SSO filter and every SEP instance:
1. $\kappa\le\min$;
2. $\kappa=h(\mathrm{Pat}(F))$, where $h$ is the SUBCUBE-HIT hitting number over points $\{0,1\}^V$;
3. $\kappa=\chi(\Gamma_F)$, where $\Gamma_F$ is the graph on cells with $S\sim S'$ iff some $u\in S$, $v\in S'$ have $(u,v)\in\mathrm{Bad}$;
4. $\kappa_f=\tau^*(\mathrm{Pat}(F))$, the fractional hitting number.

*Proof.*

(1) Let $D$ be a separator, or a deterministic simulator. Put $U_q=\bigcup\{S(w):\delta_D(w)=q\}$.
* Suppose $u\in S(w)$, $v\in S(w')$, $\delta_D(w)=\delta_D(w')$, and $x$ witnesses $(u,v)\in\mathrm{Bad}$.
* Then $wx$ and $w'x$ reach the same state of $D$ but need different answers.
* So each $U_q$ is independent, and every cell $S(w)$ lies in $U_{\delta_D(w)}$.

This is the "≤" half of the cell lemma without closure. Lean `Sep.compatible_of_separates` and `Sep.cellCover_of_separator` prove it for separation from first principles (lists, the NFA run relation, Bad as a suffix witness), with no axioms. The SSO version uses sso-upper's Bad and Lemma 1.2 and is not formalised here.

(2) Two directions.
* *From a cover to points.* If $U$ is independent and $S\subseteq U$, the indicator of $U$ lies in $\mathrm{pat}(S)$ (Lean `indep_mem_pat`). So a cover of size $k$ gives $k$ hitting points.
* *From points to a cover.* If $\sigma\in\mathrm{pat}(S)\cap\mathrm{pat}(S')$, there is no Bad pair between $S$ and $S'$ (Lean `union_indep`): if $u\in S$, $v\in S'$, $(u,v)\in\mathrm{Bad}$, then $v\notin S$ (cells are independent), so $\mathrm{pat}(S)$ fixes $v$ to 0 while $\mathrm{pat}(S')$ fixes it to 1. Hence the cells hit by one point are pairwise non-conflicting, and their union is independent because Bad is a binary relation. So $k$ points give a cover of size $k$.

(3) A colour class of $\Gamma_F$ is a set of pairwise non-conflicting cells. Since Bad is a binary relation, its union is independent. Conversely the cells inside one independent $U$ are pairwise non-conflicting. So $\kappa=\chi(\Gamma_F)$. (Helly is not needed; the earlier version wrongly cited it here.)

(4) The same correspondence holds between fractional covers and fractional hitting sets, using maximal independent sets as points. $\square$

**Lean coverage, precisely.** Lean proves K(1) for SEP and the two pointwise lemmas used in K(2). The numeric statements K(2)–K(4), and K for SSO, are not stated in Lean.

**Scope (corrected).** $\kappa$ is exactly what a lower-bound argument certifies when its only premises are **pairwise conflicts between cells**: "the states after $w$ and $w'$ must differ, because some suffix separates some $u\in S(w)$ from some $v\in S(w')$". It does **not** cover arguments that also use *determinism under extension* ($\delta_D(w)=\delta_D(w')\Rightarrow\delta_D(wy)=\delta_D(w'y)$). Theorem Q′'s own lower bound has pairwise premises of the first kind, yet escapes $\kappa$ precisely because its counting uses determinism. All DFA lower bounds are ultimately Myhill–Nerode-type, so the earlier phrase "every argument of the form *these prefixes need different states*" was misleading and is withdrawn. So is the claim that all known DFA-consistency hardness proofs are of the cell kind: I read only CLN (§5.1). Gold 1978 and Pitt–Warmuth 1993 were not read, and exact-threshold Gold-type proofs may well use determinism.

**Prior work.**
- For explicit samples (prefix-tree/APTA instances, where cells are singletons), $\Gamma_F$ is the *consistency graph* of DFA-identification SAT encodings. Colouring it is a relaxation of minimum consistent DFA, and the exact problem adds "parent-relation" (determinism) constraints. This is in Heule–Verwer (ICGI 2010), which I verified through Ulyantsev et al. arXiv:1602.05028 §2–3 (`refute1/lit/u.txt`, a local text copy of the paper, not kept; lines 189–222: colouring clauses of type 9 plus parent clauses of types 4, 5, 7, 8; max cliques of the consistency graph used as lower bounds). Coste–Nicolas, "Regular inference as a graph coloring problem" (1997), is the origin of this view; I cite it from memory and did not fetch it.
- For incompletely specified machines, the incompatibility-graph lower bound on closed covers is classical (Paull–Unger, Grasselli–Luccio).

So what K adds is only this: for **NFA-presented** instances (exponentially many cells), the closure-free relaxation is literally SUBCUBE-HIT on the instance's own state set. Round 2's SUBCUBE barrier therefore transfers to every cell-certified soundness proof.

## 3. Theorem P (κ is approximable in PSPACE)

**Theorem P.** Given an SSO filter or SEP instance on $|V|$ states and $\varepsilon\ge1/\mathrm{poly}$, a PSPACE algorithm outputs $\tilde\kappa_f\in[\kappa_f,(1+\varepsilon)\kappa_f]$. Hence it outputs $\tilde\kappa=\tilde\kappa_f(1+|V|\ln2)$ with $\kappa\le\tilde\kappa\le(1+\varepsilon)(1+|V|\ln 2)\kappa$.

*Proof.* This is round-2 T3 with one change: membership in the family is PSPACE-decidable rather than poly-time.
* *The LP.* Rows are all $p\in\{0,1,*\}^V$ and columns are all $\sigma\in\{0,1\}^V$. Set $A[p,\sigma]=[\sigma\in p]$ if $p\in\mathrm{Pat}(F)$, and $A[p,\sigma]=1$ otherwise. Padding rows do not change the value.
* *Computing an entry.* Deciding $p\in\mathrm{Pat}(F)$ means: $S=p^{-1}(1)$ is a cell, and $p^{-1}(0)=\mathrm{Bad}(S)$. Bad takes polynomial time. "$S$ is a cell" is reachability in the subset graph, which is in NPSPACE = PSPACE.
* *Running the solver.* Luby–Nisan (cited, as in round 2; not read by me) gives logspace-uniform circuits of depth $\mathrm{poly}(|V|/\varepsilon)$ and size $2^{O(|V|)}$. Borodin's depth-first evaluation recomputes input bits on demand; each recomputation is a PSPACE subroutine, so the total space is polynomial.
* *The bound on $\kappa$.* Greedy set cover gives $\kappa\le H(\Delta)\kappa_f$ with $\Delta\le\#\text{cells}\le2^{|V|}$, so $H(\Delta)\le1+|V|\ln2$ (Lovász/Chvátal). $\square$

## 4. Corollary B (the barrier for cell-certified soundness)

Let $L$ be a language and $x\mapsto(F_x,A_x)$ a poly-time map to SSO filters or SEP instances, with YES: $x\in L\Rightarrow\min(F_x)\le A_x$.

* **(B1)** Suppose NO: $x\notin L\Rightarrow\kappa(F_x)>g\cdot A_x$, with $g\ge(1+\varepsilon)(1+|V_x|\ln2)$. Then $L\in$ PSPACE.
  * Run P and accept iff $\tilde\kappa_f\le(1+\varepsilon)A_x$.
  * YES gives $\kappa_f\le\kappa\le\min\le A_x$, so $\tilde\kappa_f\le(1+\varepsilon)A_x$.
  * NO gives $\tilde\kappa_f\ge\kappa_f\ge\kappa/(1+|V|\ln2)>(1+\varepsilon)A_x$.
* **(B2)** Suppose NO: $\kappa_f(F_x)>(1+\delta)A_x$ with $\delta\ge1/\mathrm{poly}$. Then $L\in$ PSPACE, by the same test with $\varepsilon=\delta/2$.
* **(B3, elementary)** Suppose there are a polynomial $r$ and a poly-time map $\rho\mapsto w_x(\rho)$ from $\{0,1\}^{r}$ to words such that NO implies
  $$\text{for every independent } U:\quad \Pr_\rho[S(w_x(\rho))\subseteq U]<1/A_x .$$
  Then $L\in$ PSPACE.
  * *YES.* The $\le A_x$ members of a cover catch all cells, so one member has mass $\ge1/A_x$.
  * *NO.* No member does.
  * *Algorithm.* Enumerate the $2^{|V|}$ sets $U$ (checking independence in poly time) and the $2^r$ seeds with counters, simulating the NFA to get each cell. Polynomial space; no LP theorem is used.
  * A weighted version holds with a common poly-bit denominator, as in round 2.

**Consequences.** Assume NEXP ≠ PSPACE, and consider a NEXP-hard multiplicative gap for SSO/SEP.
1. If its NO side is certified by a bound on $\kappa$, its ratio is below $(1+\varepsilon)(1+|V|\ln2)$, so it is $O(|V|)$. A ratio of $2^{n^c}$ needs a soundness proof that does not go through $\kappa$.
2. If its NO side is certified by a bound on $\kappa$ with ratio $c>1$:
   * **infinitely many** NO instances must have $\kappa_f\le(1+o(1))A$ (corrected quantifier: negating B2 does not constrain all NO instances, only infinitely many). On those instances $\kappa/\kappa_f\ge c(1-o(1))$: an integrality gap $\chi/\chi_f$ of the cell-conflict graph, i.e. of a subcube-disjointness graph;
   * the NO certificate cannot be a weighting of the B3 kind.
3. Its thresholds are superpolynomial. With $k$ in unary SSO is in NP (pfdm.tex `cor:sso`), and for SUBCUBE with poly thresholds round-2 Prop S gives $\Sigma_2^p$.

Every PCP-based colouring soundness proof I know certifies NO by small independence number, which is a B3 certificate (when the vertex set is uniformly samplable).

**Amplification remark (corrected; the earlier version was broken).** The known NEXP-hard gaps are $K$ vs $K+1$ with $K=2^{\Theta(n)}$. Consider a **threshold-independent** value transform: a map whose output optimum is $g(\text{input optimum})$ for one fixed monotone $g$, independent of the instance's threshold, with $g(m+1)\ge c\,g(m)$ for all $m$ in an interval $[K_0,2^{p(n)}]$ containing the thresholds. Then $g(2^{p(n)})\ge c^{2^{p(n)}-K_0}g(K_0)$. This exceeds every bound of the form $\min\le2^{\mathrm{poly}}$ unless the interval has polynomial length, which is the regime of Prop S / `cor:sso`. Product powering (round-2 T2) is such a transform, so **product powering cannot turn the additive gaps into a constant ratio.**

The argument does **not** cover reductions that depend on the instance's threshold $K$, e.g. a step-like transform at $K$. Such a reduction is exactly a gap-creating reduction, and whether one exists is the open question. The earlier claim that "a constant gap cannot come from amplifying the additive gaps by any value-function map" is withdrawn.

## 5. The two suggested routes

### 5.1 Succinct Pitt–Warmuth / CLN

I read CLN (arXiv:1408.0828, §§1–2, 5; `lit/cln.txt`, a local text copy, not kept). The reduction is $P=\{\langle u\rangle1\langle u\rangle^R\}$, $N=\{\langle u\rangle1\langle v\rangle^R:uv\in E\}$. The lexicographic-power version $R_k[G^k]$ uses $\mathrm{pos}(\vec u,i)=\langle\vec u\rangle1\langle u_1\rangle\cdots\langle u_i\rangle$.

Pitt–Warmuth (JACM 1993) was **not obtained** (publisher blocked; Semantic Scholar 429). I use only CLN's description of it as a colouring-based reduction and make no claim about its internal details. The conclusions below concern CLN-type soundness proofs, not PW93's actual reduction.

**(a) Not presentable.** Any NFA accepting a language $L\supseteq\{\langle u\rangle1\langle u\rangle^R:u\in\{0,1\}^n\}$ with $\langle u\rangle1\langle v\rangle^R\notin L$ for $u\ne v$ has $\ge2^n$ states, because the pairs $(\langle u\rangle,1\langle u\rangle^R)$ form a fooling set. The same holds for $\mathrm{pos}(\vec u,i)$, which tests equality of $\langle u_1\rangle\dots\langle u_i\rangle$ with a prefix. So the samples cannot be NFA-presented with polynomially many states, and a succinct version needs new samples.

**(b) What is excluded.**
* *Hypotheses.*
  - (H-sound) The reduction's **entire** NO-side lower bound is CLN's argument. The states after vertex prefixes $\langle u\rangle$ properly colour $G$ (CLN Lemma 5.2/Cor. 5.3, Lemma 5.8), i.e. cells $S(\langle u\rangle)$, $S(\langle v\rangle)$ conflict for $uv\in E$, and soundness is $\min\ge\chi(G)>A_x$ via $\chi(G)\ge|V(G)|/\alpha(G)$.
  - (H-source) The source is a succinct NEXP-hard colouring gap whose NO side is $\alpha(G)\le|V(G)|/B$ with $B>A_x$ (exponential FGLSS/Zuckerman-type, as in the approx track's Theorem A).
  - (H-sample) The vertex set of $G$ is uniformly samplable in polynomial time (for example, all of $\{0,1\}^m$), and $u\mapsto\langle u\rangle$ is poly-time.
* *Claim.* Then the uniform distribution on vertex prefixes is a B3 certificate, so the gap problem is in PSPACE. Unless NEXP = PSPACE, no such reduction exists, at any ratio.
* *Proof.* For independent $U$, the vertices $u$ with $S(\langle u\rangle)\subseteq U$ are pairwise non-adjacent in $G$, so they number at most $\alpha(G)$. Their mass is therefore $\le\alpha/|V(G)|<1/A_x$. $\square$
* *Caveat (refuter 2).* If a variant's NO lower bound were $\chi(G)+M$ with $M$ extra forced states outside the vertex prefixes, the B3 threshold would be $1/(A+M)$. The distribution would then have to mix vertex prefixes with samplable prefixes for those extra states. (H-sound) excludes this case.
* *What is not excluded.* NO sides certified otherwise: $\chi$ vs $\chi_f$ gaps, Kneser/topological bounds, or any closure-based argument. For κ-certified versions of these, B1 still caps the ratio at $O(|V|)$.

CLN's lexicographic powering $R_k$ amplifies a fractional (α-type) gap, so the B2/B3 test catches it too.

### 5.2 Label cover → set cover (Lund–Yannakakis): the Helly collapse

**Proposition H (flag relaxation).**
* *Setting.* Let $\mathcal F\subseteq\{0,1,*\}^m$ be a family and $\Pi\subseteq\{0,1\}^m$ a set of "legit" points. Let $G_{co}$ join $p,q\in\mathcal F$ iff no $\pi\in\Pi$ lies in $p\cap q$.
* *Claim.* $h(\mathcal F)\le\chi(G_{co})$.
* *Proof.* A colour class of $G_{co}$ is pairwise intersecting, so by Helly for subcubes it has a common point (Lean `points_of_coloring`).

So inside SUBCUBE-HIT, and therefore inside any cell cover (Theorem K), a set-cover gadget is worth only the clique cover number of its co-coverage graph, not its set-cover number.

**Proposition H1 (pure hypercube LY families collapse).**
* *Setting.* A label-cover instance $(U,W,E,\{\pi_e\})$ with balanced projections ($|\pi_e^{-1}(c)|=L_U/L_W$) and $L_W$ odd. A subcube family consisting **only** of patterns $p_{e,b}$ ($e\in E$, $b\in\{0,1\}^{L_W}$), together with legit points $\sigma(u,a)$, $\sigma(w,c)$, such that $p_{e,b}\ni\sigma(u,a)$ whenever $b_{\pi_e(a)}=1$ and $p_{e,b}\ni\sigma(w,c)$ whenever $b_c=0$ (LY's covering relation, any subcube encoding).
* *Claim.* $h\le|U|+|W|$, the YES value, on every instance, satisfiable or not.

*Proof.*
* *Left vertices.* Fix $u$ and let $\mathcal P_u=\{p_{e,b}:e\ni u,\ |b|>L_W/2\}$. For two members, the label sets $\pi_e^{-1}(\mathrm{supp}\,b)$, $\pi_{e'}^{-1}(\mathrm{supp}\,b')$ have size $|b|L_U/L_W>L_U/2$, so they share a label $a$, and $\sigma(u,a)$ lies in both patterns. By Helly, one point $\rho_u$ hits all of $\mathcal P_u$.
* *Right vertices.* Symmetrically, $\mathcal P_w=\{p_{e,b}:e\ni w,\ |b|<L_W/2\}$ have zero-sets of size $>L_W/2$ that pairwise meet, so one point $\rho_w$ hits $\mathcal P_w$.
* *Every pattern is hit.* Since $L_W$ is odd, every $p_{e,b}$ lies in some $\mathcal P_u$ or $\mathcal P_w$. $\square$

**Scope (corrected).**
- H1 is about **pure** LY pattern families. An encoding that adds auxiliary patterns (consistency, tagging or closure gadgets) is outside H1; for it only the general bound $h\le\chi(G_{co})$ applies, and $\chi(G_{co})$ may grow on NO instances.
- H1 covers only the 2-part hypercube system. Feige's $k$-part partition systems ($k>2$) do not have the majority-intersection property used above and are covered only by the general Prop. H.
- "Rules out" means: rules out κ-certified soundness for such reductions. Closure (Theorem Q′) could in principle rescue an LY-type reduction.
- The Lean file covers only the Helly/colouring step, not the majority-intersection step.

*Data.* `code/ly_collapse.py` and `code/ly_contrast.py` use $L=3$, random bijections, and the natural encoding (side bit | vertex id | one-hot labels, patterns = spanned subcubes), with exact SAT for $h$ over all $2^m$ points. On every NO instance the subcube $h$ equals $|U|+|W|$: 6 NO instances on $2\times2$ and 4 on $3\times3$ (`run_ly_collapse.txt`), and 6 more on $2\times2$ (`run_ly_contrast.txt`), where the genuine LY set-cover number is $5>4$. These are tiny instances; the claim rests on the proof.

**What a κ-sound LY-type gadget would need (analysis, not a theorem).** The label-side families must be Helly with no spurious subcube intersections. Thermometer codes for labels on a line achieve this for interval families: spans of $\{1^a0^{L-a}:a\in[s,t]\}$ intersect iff the intervals do. But then every projection must map intervals to intervals for a common order, which is a majority-polymorphism (bounded-width, tractable) structure. Even then, "betweenness" covers cheat: two left labels whose images straddle the right label. I expect, but did not prove, that no Helly-compatible LY gadget has constant soundness.

## 6. Theorem Q′: closure beats every cell argument by a linear factor

The compact family below is due to refuter 2 (`refute2/compact.py`). I re-implemented it with this round's own code (`code/compactfam.py`) and added the exact upper bound and a full proof.

**Family $Y_n$ (SEP).**
* *Alphabet.* $z_{k,b}$ ($k\in[n]$, $b\in\{0,1\}$, meaning "bit $k$ is $b$"); index letters $y_1..y_n$; $\#$; and $s_{k_1,b_1,k_2,b_2}$ for $k_1\ne k_2$, $b_2=1-b_1$.
* *States* ($|V|=4n+3$): $\mathrm{init}$, $(k,b)$, $(k,b)'$, ACC $\in F_1$, REJ $\in F_0$.
* *Transitions.*
  * $\mathrm{init}\xrightarrow{z_{k,b}}\mathrm{init}$ and $\mathrm{init}\xrightarrow{z_{k,b}}(k,b)$;
  * $(k,b)\xrightarrow{z_{k',b'}}(k,b)$ for $k'\ne k$ only;
  * $(k,b)\xrightarrow{\#}\mathrm{ACC}$; $(k,b)\xrightarrow{y_k}(k,b)'$; $(k,b)'\xrightarrow{\#}\mathrm{REJ}$;
  * $s_{k_1,b_1,k_2,b_2}$: $(k_1,b_1)'\to\mathrm{ACC}$ and $(k_2,b_2)'\to\mathrm{REJ}$.
* *Cells.* After a $z$-word, the cell is $\{\mathrm{init}\}\cup\{(k,b)\}$ over the letters $z_{k,b}$ after which no letter with index $k$ occurs. In particular no cell contains both $(k,0)$ and $(k,1)$. For $\iota\in\{0,1\}^n$ write $\bar\iota=z_{1,\iota_1}\cdots z_{n,\iota_n}$; then $S(\bar\iota)=\{\mathrm{init}\}\cup\{(k,\iota_k):k\}$, so there are $\ge2^n$ cells.
* *Disjointness.* ACC is reached by $w\#$ ($w$ a $z$-word with nonempty $(\cdot,\cdot)$ part) or $w\,y_k\,s_{k,b,\cdot,\cdot}$ with $(k,b)\in S(w)$. REJ is reached by $w\,y_k\#$ or $w\,y_k\,s_{\cdot,\cdot,k,b}$ with $(k,b)\in S(w)$. A common word would need $w\,y_k\,s_{k,b,k,b'}$, which does not exist because $k_1\ne k_2$; and $\#$-words differ in whether $y$ occurs.

**Theorem Q′.** $\kappa(Y_n)=3$ and $\min_{sep}(Y_n)=n+1$, for every $n\ge2$.

*Proof.*

*$\kappa\le3$.* Use $G_1=\{\mathrm{init},(k,b)\ \forall k,b,\ \mathrm{ACC}\}$, $G_2=\{(k,0)'\ \forall k,\ \mathrm{REJ}\}$, $G_3=\{(k,1)'\ \forall k\}$. Every cell lies in one of them: $z$-word cells and $\{\mathrm{ACC}\}$ in $G_1$; after $y_k$ the cell is the singleton $\{(k,b)'\}$; $\{\mathrm{REJ}\}$ in $G_2$. Independence:
* In $G_1$: from $\mathrm{init}$ and $(k,b)$, $\#$ leads only to ACC. After $y_j$, only the states $(j,\cdot)$ survive, going to $(j,\cdot)'$, and no $s$-letter separates $(j,0)'$ from $(j,1)'$, because $k_1\ne k_2$. Further $z$-letters keep us inside $G_1$. ACC has no out-edges and is not in $F_0$.
* In $G_2$, $G_3$: $s$ requires $b_1\ne b_2$; $\#$ sends all $(k,b)'$ to REJ. REJ has no out-edges.

*$\kappa\ge3$.* The cells $S(\bar\iota)$, $\{(1,0)'\}$, $\{(2,1)'\}$ pairwise conflict: via $\#$ (ACC vs REJ) for the first two pairs, and via $s_{1,0,2,1}$ for the last pair.

*$\min_{sep}\ge n+1$.* Let $D$ be a separating DFA, $c(\iota)=\delta_D(q_0,\bar\iota)$, $d(q,k)=\delta_D(q,y_k)$.
* (h1) $c(\iota)\ne d(c(\iota'),k)$, since $\bar\iota\#\in L(F_1)$ and $\bar\iota'y_k\#\in L(F_0)$.
* (h2) If $k\ne k'$ and $\iota_k\ne\iota'_{k'}$, then $d(c(\iota),k)\ne d(c(\iota'),k')$, since the letter $s=s_{k,\iota_k,k',\iota'_{k'}}$ exists and $\bar\iota y_k s\in L(F_1)$, $\bar\iota' y_{k'} s\in L(F_0)$.
* Lean `Index.lower` proves: for any finite state type and any functions $c,d$ satisfying (h1), (h2), $\#\text{states}\ge n+1$. In outline: take a largest fibre $A$ of $c$ and its non-constant coordinates $F$; then $|A|\le2^{|F|}$, the states $d(q,k)$, $k\in F$, are pairwise distinct and distinct from all $c$-values, and $2^n\le t\cdot2^{|F|}$ forces $t+|F|\ge n+1$.

*$\min_{sep}\le n+1$.* The DFA has states $q$ (initial, accepting) and $p_1..p_n$ (rejecting), with
$q\xrightarrow{z,\#}q$, $q\xrightarrow{y_k}p_k$; $p_j\xrightarrow{s_{k_1,\cdot,k_2,\cdot}}q$ if $j=k_1$; and every other letter loops on $p_j$.
* Words of $L(F_1)$: $w\#$ ends in $q$, which accepts; $w\,y_k\,s_{k,\cdot,\cdot,\cdot}$ goes $q\to p_k\to q$, which accepts.
* Words of $L(F_0)$: $w\,y_k\#$ ends in $p_k$, which rejects; $w\,y_k\,s_{k_1,\cdot,k,\cdot}$ with $k\ne k_1$ stays at $p_k$, which rejects. $\square$

The code checks this explicit DFA by exact product reachability.

**Evidence.**
- `python3 compactfam.py 6` (`run_compactfam.txt`): for $n=2..6$, $|V|=11..27$, up to 743 cells, $\kappa=3$ by SAT colouring, no $n$-state separator (SAT), and the explicit $(n+1)$-state DFA separates.
- `python3 compactfam_big.py 2 9` (`run_compactfam_big.txt`): for $n\le9$ (19703 cells), the 3-class cover is independent and covers all cells, and the explicit DFA separates.
- Refuter 2's independent implementation agrees for $n=2..6$ (`refute2/run_compact.txt`).

**SSO.** Theorem C(ii) of sso-upper gives a 2-colour SSO filter with $\min=\min_{sep}+1=n+2$ and $\kappa\le4$ (add the member $\{o_1\}$; $o_0$ joins $G_2$), on $4n+O(1)$ vertices. So $\min/\kappa\ge(n+2)/4=\Omega(|V|)$.

**Older witnesses (kept, superseded).**
* *Index family $X_n$* ($\Theta(n^2)$ states, $\kappa=3$, $n+1\le\min\le n+3$; SAT gives $n+1$ for $n\le6$; `indexfam.py`). Refuters 1 and 3 reproduced it independently.
* *Swap family* (explicit samples: $\kappa=3$, $\min\ge2\sqrt N$, Lean `Swap.four_mul_le_sq`; ratio $\Omega(|V|^{1/4})$).
* *Random instances* (`tests_random.py`, 700 acyclic; refuter 2 added 542 cyclic): $\kappa\le\min$ always; $(\kappa,\min)=(2,4)$ occurs.

**Meaning, and limits (corrected).**
* Theorem P approximates $\kappa$, not $\min$. Closure-based soundness is invisible to the B-barrier, and Q′ shows it can be worth a linear factor.
* **Q′ does not show closure escaping B1 quantitatively.** Its ratio is $\approx|V|/12$ for SEP ($|V|/16$ for SSO), below the B1 threshold $(1+\varepsilon)(1+|V|\ln2)\approx0.69|V|$. It shows closure beats $\kappa$ and $\kappa_f$ by more than any constant, which is the relevant regime for B2/B3 and for constant-gap reductions.
* Closure is one of **two** remaining routes. The other is κ-certified soundness with a $\chi/\chi_f$ integrality gap and no B3 certificate.
* Prior work: that minimum closed covers exceed minimum compatible covers is classical in ISFSM theory, and that consistency-graph colouring underestimates minimum DFA size is why DFA-identification SAT encodings carry parent clauses. What may be new is the quantitative statement for NFA-presented instances: exponentially many cells, $\kappa=3$, and $\min$ linear in $|V|$.

**Superlinear?** Open (O(i)). In $Y_n$ the closure cost comes from $n$ index letters, each needing an NFA state pair. Earlier attempts to make the number of index columns exponential (on the weaker $X_n$) failed the same way each time: conflicts are ORs of vertex-pair conflicts, so forcing many distinct merged classes tends to create cell conflicts, which raises $\kappa$. I have no proof that $\min/\kappa=O(|V|)$ in general. The only general upper bound I know is $\min\le\#\text{cells}\le2^{|V|}$. Note that the states $\delta(U,w)$ reachable from an independent $U$ stay independent, but there can be exponentially many of them, so no poly-size closed cover follows from a small cover.

## 7. Necessary conditions on soundness proofs (corrected)

Assume NEXP ≠ PSPACE. These are conditions on **soundness proofs of the analysed templates**, not on reductions. A reduction can be correct while its natural proof is cell-certified, if its true lower bound comes from closure. A constant-factor NEXP-hard gap for SSO/SEP needs:
1. YES threshold $A$ superpolynomial (§4, consequence 3).
2. A NO-side proof that is either
   * **(closure)** not routed through $\kappa$, using that merged prefixes stay merged under every continuation, as Theorem Q′ does; or
   * **(integrality)** routed through $\kappa$ but with $\chi/\chi_f\ge c(1-o(1))$ for the cell-conflict graphs of infinitely many NO instances, $\chi_f\approx A$ there, and no B3-type certificate.
3. If set-cover-like and κ-certified: sound for the flag relaxation (Prop. H). In particular a pure LY hypercube family is excluded (H1).

(Former condition 4, "not by amplifying the additive gaps", is withdrawn. Only threshold-independent value transforms such as product powering are excluded; §4.)

A concrete next attempt:
- start from a succinct label cover;
- encode each label as a closure commitment: the state after $\langle u\rangle$ is forced to carry the label because later letters query it, as $y_k$ does in $Y_n$;
- prove soundness by a quotient argument like `Index.lower`;
- check that the cell graph alone has bounded $\chi/\chi_f$, so that the barrier is really bypassed.

I did not get such a gadget to work. In every attempt, the label information carried by a merged state either created cell conflicts (bringing back B) or was polynomially bounded (as in $X_n$, $Y_n$).

## 8. Evidence (exact commands; all from scratch)

```
cd supplement/exact-spec-cell-barrier/code
python3 tests_random.py 1 200                 > run_rand_small.txt  # {(1,1):171,(2,2):28,(2,3):1}
python3 tests_random.py 2 300 3 5 3 6 2       > run_rand_mid.txt    # {(1,1):234,(2,2):56,(2,3):8,(2,4):2}
python3 tests_random.py 3 200 3 4 3 5 3       > run_rand_s3.txt     # {(1,1):130,(2,2):55,(2,3):15}
   # each ends: "all checks passed: kappa == MIS-cover number, kappa_f <= kappa <= minsep"
python3 compactfam.py 6                       > run_compactfam.txt     # Y_n, n=2..6: kappa=3, no n-state sep, explicit (n+1) DFA ok
python3 compactfam_big.py 2 9                 > run_compactfam_big.txt # Y_n, n<=9: 3-cover valid, explicit DFA ok
python3 indexfam.py 6                         > run_indexfam.txt    # X_n, n=2..6: kappa=3, minsep=n+1
python3 swapfam.py 7                          > run_swapfam.txt     # N=2..7: kappa=3, minsep=min_t(t+ceil(N/t))
python3 ly_collapse.py 5 6 2 2 no; python3 ly_collapse.py 7 4 3 3 no   # run_ly_collapse.txt: h=|U|+|W| on all NO
python3 ly_contrast.py 11 6                   > run_ly_contrast.txt # genuine set cover 5, subcube h 4
```

`compactfam.py` imports this round's `cellcover.py`, not the refuter's `sep.py`, so the $Y_n$ numbers come from two independent implementations.

How `cellcover.py` works:
- cells come from the subset construction;
- Bad is the backward closure on the pair graph;
- $\kappa$ is computed by exact SAT colouring of the cell-conflict graph, and cross-checked against an independent SAT set cover by maximal independent sets (Bron–Kerbosch);
- $\kappa_f$ is the LP over maximal independent sets (HiGHS);
- $\min_{sep}$ uses the reachable-pair SAT encoding of a complete $k$-state DFA (variables $r(q,i)$, $d(i,a,j)$, $acc(i)$), increasing $k$. The closure clauses force $r\supseteq$ the true reachable pairs, and the true pairs satisfy every clause.

Independent cross-checks by the refuters:
- `refute1/rand_bruteforce.py`: brute-force DFAs, 150 instances;
- `refute1/indep_check.py`: closed-cover SAT for $X_n$;
- `refute2/sep.py`, `rand.py`: 542 cyclic instances;
- `refute2/compact.py`, `idx.py`;
- `refute3/idx3.py`: APTA-based SAT for $X_n$.

All agree.

## 9. Lean

`lean/CellCover.lean`, checked with `lake env lean` from `lean` (lean-4.38.0-rc2 + repo Mathlib): exit 0, 0 errors, no `sorry` (re-run after this revision: `lean/lean_output_r3fix.txt`; only deprecation warnings).

| Theorem | Content | Axioms |
|---|---|---|
| `Sep.compatible_of_separates`, `Sep.cellCover_of_separator` | K(1) for separation, from first principles | none |
| `Subcube.helly` | Helly for subcubes | std 3 |
| `Subcube.indep_mem_pat`, `Subcube.union_indep` | the two pointwise lemmas behind K(2), over an arbitrary relation on `Fin m` | std 3 |
| `Subcube.points_of_coloring`, `two_points_of_bipartite` | Prop. H (general form) | std 3 |
| `Index.lower` | abstract lower bound $n+1$ from (h1), (h2); used for $X_n$ and $Y_n$ | std 3 |
| `Swap.four_mul_le_sq` | swap-family bound $4N\le\#^2$ | std 3 |

Not in Lean:
- the numeric identities K(2)–K(4) and the SSO version of K;
- Theorem P and B1/B2;
- H1's majority-intersection step;
- the derivation of (h1)/(h2) from the concrete NFA languages (a few lines each, §6);
- the $Y_n$ upper bound (hand proof, plus a code check for $n\le9$).

## 10. Literature

* **CLN, arXiv:1408.0828.** Read §§1–2 and 5. Its lower bounds (Lemma 5.2, Cor. 5.3, Lemma 5.8) are colouring arguments over vertex prefixes, i.e. κ-certified. Its hardness source is Zuckerman's $\chi$ hardness. Notes in `lit/notes.md`.
* **Pitt–Warmuth 1993, Gold 1978.** Not obtained; known only via CLN and the Ulyantsev et al. bibliography. No claims about their internal arguments.
* **DFA identification as graph colouring.** Heule–Verwer, "Exact DFA identification using SAT solvers", ICGI 2010 (verified via arXiv:1602.05028, §§2–3): consistency-graph colouring plus parent-relation clauses, with clique lower bounds. Coste–Nicolas 1997, "Regular inference as a graph coloring problem" (cited from memory, not fetched). These are prior art for Theorem K in the explicit-sample case and for the qualitative phenomenon behind Q′.
* **ISFSM minimisation.** Paull–Unger, Grasselli–Luccio: compatibility/incompatibility graphs; minimum closed cover vs minimum cover. Cited from general knowledge, not re-read. Kohavi was not checked.
* **Round-2 work.** T3/C3/W (barrier for the SUBCUBE route); Luby–Nisan / Young / Jain–Yao (NC positive LPs; Luby–Nisan unread); Fortnow–Impagliazzo–Kabanets–Umans (succinct zero-sum games). Theorems P and B are those results transported along Theorem K.
* **arXiv search.** Queries on "consistent DFA", "separating DFA", "DFA identification", "succinct … inapproximability NEXP" found no work on approximation hardness for NFA-presented samples. Applied minimal-separating-DFA tools exist (DFAMiner arXiv:2405.18871).

## 11. Hostile self-review (after revision)

1. **K is easy and partly known.** It is the cell lemma minus closure, together with the observation that the resulting colouring is SUBCUBE-HIT on the instance's own states. For explicit samples it is the classical consistency-graph relaxation. Its value is only in transporting round 2's barrier to every pairwise-conflict soundness proof for NFA-presented instances.
2. **B constrains proofs, not reductions.** A correct reduction whose true lower bound comes from closure is untouched. This limitation is real, and Q′ shows it is not vacuous.
3. **B1/B2 rest on Luby–Nisan (unread).** B3, and hence the CLN item, does not.
4. **The CLN item is narrow.** It assumes (H-sound), (H-source) and (H-sample). It is essentially the observation that a poly-size state set has only $2^{\mathrm{poly}}$ independent sets, so α-based colouring soundness is PSPACE-checkable. Non-α NO certificates and closure-based proofs are not covered.
5. **H1 is narrow.** Pure LY patterns only, 2-part hypercube only. Auxiliary patterns or $k$-part systems fall back to the weaker Prop. H. The interval/thermometer discussion is heuristic.
6. **Q′ is linear, not exponential, and below the B1 constant.** It does not show that closure can carry a NEXP-hard multiplicative gap, or even exceed the polynomial ratio that B1 tolerates. The strengthening from $\sqrt{|V|}$ to $|V|$ is due to refuter 2. I contributed the exact upper bound, the proof write-up, and an independent re-verification.
7. **The data is small** (NFAs up to ~150 states; LY at $2\times2$, $3\times3$). The asymptotic claims rest on proofs.
8. **The withdrawn claims were real errors**: the broken amplification remark, the quantifier slip, the overstated scope of K and H1, and the "only remaining place" claim. None affects B1–B3, K, H, or the Q′ bounds.
9. **Nothing here lowers an existing grade.** Round 2's additive-gap NEXP-completeness is untouched. The multiplicative question remains open. My estimate (opinion, not a result) is below 15% that another round settles it positively without a new idea for closure-based soundness.
