# Closing the intermediate regime: PFDM-DEC is NTIME(2^Θ(m))-complete when the nondeterminism is m

> **Superseded first-pass write-up.** The authoritative statement is `README.md`. This file is kept only
> because `README.md` cites its proofs. `README.md` §0 lists the corrections: the admissible examples, the
> padding (|C| = 5 literally), rational c in Corollary 1.3, the dependence on |Y| = Θ(N) (removed by
> Theorem 3), and the dropped claim that Theorem 4 "justifies the practical pipeline".

Track: *intermediate*. Companion to §6.6 of the earlier report `pfdm.tex` (not included in this repository) (Theorems 6.6–6.8, "restricted
nondeterminism", "the intermediate regime") and its note `open5_restricted.md` (not included; §7, Theorem 7.1,
Corollary 7.2). All code is in this folder; commands and outputs are in §8.

## 0. Results in one page

Notation of `open5_restricted.md` §1: instance size n = |V|+|Y|+|C|+|τ|+⌈log₂(k+1)⌉ (k in binary);
D(F) = number of information states (reachable non-empty V_F(s)); w(F) width; a(F) ambiguity;
𝒲[f], 𝒜[f], ℋ[f] (transition-deterministic with ≤ f initial vertices), 𝒰[f] (unions of ≤ f DFAs),
𝒟[f] (acyclic, depth ≤ f), 𝒮[f] (D(F) ≤ 2^{f(n)}). "PFDM-DEC on 𝒦" = {(F,k) : F ∈ 𝒦, min(F) ≤ k}.

For a function m let

  **𝒩_m := ⋃_{t≥1} NTIME(2^{m(n^t)})**,

the closure of NTIME(2^{m(n)}) under polynomial-time many-one reductions (Lemma 1.2). Examples:
𝒩_{log n} = NP; 𝒩_{log^c n} = NTIME(2^{O(log^c n)}) for c ≥ 1; 𝒩_{n^ε} = NEXP.

Call m **admissible** if it is nondecreasing, computable from 1^n in time poly(n),
log₂ n ≤ m(n) ≤ n^{O(1)}, and **expanding**: there is s ≥ 2 with m(n^s) ≥ 2m(n) for all n ≥ 2.
(log n, log^c n (c ≥ 1), log n·log log n, 2^{√log n}, n^ε are admissible.)

**Theorem A (information states).** For every admissible m, PFDM-DEC on 𝒮[m] = {F : log₂ D(F) ≤ m(n)}
is 𝒩_m-complete under polynomial-time many-one reductions. Hardness holds already for acyclic
unions of DFAs with 5 colours.

**Theorem B (width, ambiguity, initial vertices, number of DFAs, horizon).** Let g be nondecreasing,
computable from 1^n in time poly(n), with 1 ≤ g(n) ≤ n, and 𝒦 ∈ {𝒲, 𝒜, ℋ, 𝒰, 𝒟}.
 (i) PFDM-DEC on 𝒦[g] ∈ NTIME(2^{c₀·g(n)·log₂ n}) for an absolute constant c₀.
 (ii) Every L ∈ NTIME(N^{g(N)}) reduces in polynomial time to PFDM-DEC on 𝒰[30g] ∩ 𝒟[30g]
   (acyclic unions of at most 30·g(n) DFAs of depth at most 30·g(n)), hence to each 𝒦[30g].
 (iii) If g is expanding, PFDM-DEC on 𝒦[g] is 𝒩_{g·log}-complete, for each of the five 𝒦.

**Corollary C (the polylogarithmic classes; answers the first half of open question 4).**
For every real c > 0 and 𝒦 ∈ {𝒲,𝒜,ℋ,𝒰,𝒟}, PFDM-DEC on 𝒦[log^c n] is complete for
NTIME(2^{O(log^{c+1} n)}); for every c ≥ 1, PFDM-DEC on 𝒮[log^c n] is complete for NTIME(2^{O(log^c n)}).
Consequently, unconditionally: none of these problems with exponent > 1 (i.e. 𝒦[log^c], c > 0, and
𝒮[log^c], c > 1) is in NP; none is NEXP-hard; for exponents 1 < e < e′ the e′-problem does not
reduce to the e-problem (an infinite strict hierarchy of degrees between NP and NEXP); and each is
in PSPACE iff NTIME(2^{O(log^{e} n)}) ⊆ PSPACE for its exponent e. This replaces the threshold
"c > c₀" of Theorem 6.8 / open5 Theorem 7.1(iv) by "every c > 0", and the bounds "NP-hard, in
NTIME(2^{polylog})" by exact completeness.

**Corollary D (the exponent of the determinize-and-search algorithm is optimal, unconditionally).**
PFDM-DEC is decidable in nondeterministic time poly(n)·D(F)² (open5 Theorem 2.1), hence in
poly(n)·(n+1)^{2w(F)}. But for every polynomial p:
 (a) no nondeterministic algorithm decides PFDM-DEC within p(n)·D(F)^{1/17} steps;
 (b) none within p(n)·n^{w(F)/50} steps, and the same with w(F) replaced by a(F), |V₀| for TD
   filters, or the number of DFAs of a union; (c) none within p(n)·n^{depth(F)/34} steps on acyclic
   filters.
No complexity assumption is used (only the nondeterministic time hierarchy theorem).

Status of the Θ-claim for arbitrary (non-expanding) functions: for every m with log n ≤ m ≤ poly,
nondecreasing and poly-time computable, PFDM-DEC on 𝒮[m] is in NTIME(poly(n)·2^{2m(n)}) and
PFDM-DEC on 𝒮[12m] is NTIME(2^{m(N)})-hard (proof of Theorem A); likewise 𝒦[g] ∈ NTIME(n^{c₀g}) and
𝒦[30g] is NTIME(N^{g})-hard. So the nondeterministic time is 2^{Θ(m)} in this two-sided sense for
every such m; exact completeness for a closed class needs expansion (§5.3 explains why).

What is new compared with `pfdm.tex`/open5: (1) a *scaled* hardness reduction whose instances have
log D, width, ambiguity, number of DFAs and depth all within a constant factor of the optimum
(the paper's padding argument loses a polynomial in the exponent, which is why it only gets
"c > c₀"); (2) the **block-address tiling filter** (§3), which stores log n address bits per
vertex, so that width·log n, not width, matches log D; (3) the h/v-split of claims, which removes
the quadratic number of monitor products of the paper's F¹ (Lemma 3.3 of the appendix of pfdm.tex
uses (N+2)² products; we use 4β+4 monitors). Everything else (tiling as source, rigid address trie,
fooling set) is the paper's technique, reproved here for the new filter.

Honest weighting. Theorem A and Corollary D(a) need only b = 1, i.e. essentially the paper's
tiling filter F¹ fed with a *scaled* tiling instance (tile set containing x) and a careful count
of D; a referee could fairly call them a re-accounting of pfdm.tex §5.2. The genuinely new
ingredient is the block filter, which is what makes Theorem B, Corollary C for 𝒲/𝒜/ℋ/𝒰/𝒟 and
Corollary D(b)(c) possible: with bit addresses the width is Θ(n) while log D = Θ(n), so
width·log n overshoots log D by a log factor, and the paper's F¹ even has width Θ(n²).

---

## 1. Preliminaries

### 1.1 Facts used

* **Fact 1.1 (normal form, rule ★; open5 Fact 1.3).** If a deterministic F′ output-simulates F, so
  does any F′ with colour sets shrunk to single colours. For deterministic F′, if δ′(s) = δ′(t) and
  δ′(sz), δ′(tz) are defined then δ′(sz) = δ′(tz).
* **Fact 1.2 (fooling pairs).** If s, t, sz, tz ∈ L_I(F) and C(F,sz) ∩ C(F,tz) = ∅, then
  δ′(s) ≠ δ′(t) in every deterministic simulator F′ (by ★ and (OS)). A set R of strings, any two of
  which form a fooling pair, forces |V(F′)| ≥ |R|.
* **Fact 1.3 (determinize and search; open5 Thm 2.1).** min(F) ≤ D(F), and PFDM-DEC is decided by a
  nondeterministic algorithm in time poly(n)·D(F)²: build Det(F); accept if k ≥ D(F); otherwise
  guess F′ with ≤ k states and check (OS) on the at most D(F)·k pairs (V_F(s), δ′(s)).
* **Fact 1.4 (counting; open5 Lemma 1.5).** D(F) ≤ (|V|+1)^{w(F)}; w ≤ a; a ≤ |V₀| for TD filters;
  a ≤ r for a union of r DFAs; D(F) ≤ |L_I(F)| ≤ (|Y|+1)^{depth} for acyclic F.
* **Fact 1.5 (padding; open5 Lemma 6.1).** Adding P unused colours to C changes neither L_I(F),
  nor any C(F,s), nor min(F), nor any parameter, and increases n by exactly P.
* **Nondeterministic time hierarchy [Seiferas–Fischer–Meyer 1978; Žák 1983].** If f, h are
  time-constructible and f(n+1) = o(h(n)), then NTIME(f) ⊊ NTIME(h).

### 1.2 The classes 𝒩_m

**Lemma 1.2.** Let m be admissible. (a) 𝒩_m is closed under polynomial-time many-one reductions.
(b) NP ⊆ 𝒩_m. (c) For every constant a ≥ 1, NTIME(2^{a·m(n)}·n^a) ⊆ 𝒩_m. (d) If moreover
m(n²) = O(m(n)), then 𝒩_m = NTIME(2^{O(m(n))}).

*Proof.* By expansion, m(n^{s^j}) ≥ 2^j m(n). (c) Since m(n) ≥ log₂ n, 2^{a m(n)} n^a ≤ 2^{2a m(n)} ≤
2^{m(n^{s^j})} for 2^j ≥ 2a. (b) n^a ≤ 2^{a m(n)}, use (c). (a) If A ≤_p B via f with |f(x)| ≤ |x|^a
and B ∈ NTIME(2^{m(n^t)}), then A ∈ NTIME(|x|^a + 2^{m(|x|^{at})}) (m nondecreasing). As
|x|^a ≤ 2^{a m(|x|)} ≤ 2^{m(|x|^{s^j})} for 2^j ≥ a, the bound is at most 2·2^{m(|x|^{t′})} with
t′ := max(at, s^j), so A ∈ 𝒩_m. (d) m(n^t) ≤ C^{⌈log₂ t⌉} m(n) = O_t(m(n)), and
conversely 2^{a m(n)} ≤ 2^{m(n^{s^j})}. ∎

Examples: m = log₂ n gives NP; m = log^c n (c ≥ 1) gives NTIME(2^{O(log^c n)}) by (d); m = n^ε gives
⋃_t NTIME(2^{n^{tε}}) = NEXP.

---

## 2. The source problem: tiling a 2^n × 2^n square, scaled

An instance of square tiling is (T, R_h, R_v, t₀) and a number n; a **tiling** is a map
ϑ : [2^n]² → T ([W] = {0,…,W−1}) with ϑ(0,0) = t₀, (ϑ(x,y), ϑ(x+1,y)) ∈ R_h and
(ϑ(x,y), ϑ(x,y+1)) ∈ R_v whenever both cells exist. (This is the problem Exp-Tiling of pfdm.tex
§5.2, with n not necessarily linked to |T|.)

**Normal form of machines.** A one-tape NTM M has tape alphabet Γ ⊇ {0,1,▷,␣}, states Q with
distinguished q_s, q₀, q_a, q_r, and δ : Q×Γ → 2^{Q×Γ×{L,R,S}}. The initial configuration on
x ∈ {0,1}^N is: state q_s, head on cell 0, tape ▷ x ␣␣…. We require: δ(q_s,▷) = {(q₀,▷,R)} and q_s
occurs in no other transition; every move on ▷ writes ▷ and has direction R (or S, only for q_a);
no move on a symbol ≠ ▷ writes ▷; δ(q_a,σ) = {(q_a,σ,S)}; δ(q_r,σ) = ∅; and on inputs of length N
every computation path enters {q_a, q_r} within τ(N) steps. For every L ∈ NTIME(t) with t(N) ≥ N
there is such an M with τ(N) ≤ c_L·t(N)² (the textbook one-tape simulation of a multitape machine,
e.g. Sipser Thm 7.8, applies verbatim to nondeterministic machines; the end marker and the
start/accept conventions cost O(1) per step).

**Lemma 2.1 (machine → tiles).** Let M be in normal form. From x ∈ {0,1}^N one computes in time
poly(N) a tile system 𝒯_x = (T_x, R_h, R_v, t₀) with |T_x| ≤ c_M(N+3) such that for every n with
W := 2^n ≥ 2τ(N) + N + 2:  M accepts x ⟺ 𝒯_x tiles the W×W square.

*Construction.* A tile is (σ, h, α, μ, λ): σ ∈ Γ; h ∈ Q ∪ {−} (head and its state); α ∈ δ(h,σ)
if h ≠ − and α = − otherwise; a mark μ ∈ {−} ∪ ({L,R}×Q); a label λ ∈ {−, 0, 1, …, N, B}; subject
to: λ = 0 ⇒ (σ,h) = (▷,q_s); 1 ≤ λ ≤ N ⇒ (σ,h) = (x_λ, −); λ = B ⇒ (σ,h) = (␣,−); λ = − ⇒ h ≠ q_s;
σ = ▷ ⇒ μ ∉ {L}×Q. Let t₀ := (▷, q_s, (q₀,▷,R), −, 0). R_h(l, r) holds iff
 (H1) μ_r = (L,q) for some q ⟺ h_l ≠ − and α_l has direction R; and then α_l enters q;
 (H2) μ_l = (R,q) for some q ⟺ h_r ≠ − and α_r has direction L; and then α_r enters q;
 (H3) λ_r = succ(λ_l), where succ(−) = −, succ(j) = j+1 (j < N), succ(N) = B, succ(B) = B.
R_v(d, u) (u above d) holds iff λ_u = −; σ_u = (the symbol written by α_d if h_d ≠ −, else σ_d);
and h_u = q′ if h_d ≠ − and α_d = (q′,·,S), else h_u = q′ if μ_d = (·,q′), else h_u = −.

*(⇐)* Let C₀ ⊢ C₁ ⊢ … ⊢ C_T be an accepting path (T ≤ τ), extended by C_{r+1} := C_r for r ≥ T (the
loop (q_a,σ,S)). Give cell (c,r) the tile whose (σ,h) is cell c of C_r, whose α is the transition
used at step r if the head of C_r is on c, whose μ is (L,q′) if the head of C_r is on c−1 and moves
R into q′, (R,q′) if it is on c+1 and moves L into q′, and − otherwise, and whose λ is c (c ≤ N), B
(c > N) in row 0 and − above. The head of C_r is on a column ≤ r, so a move R in a row r ≤ W−2
lands inside the grid, and moves L never happen on ▷ (column 0); hence every tile used exists
(▷-tiles never get an L-mark: an L-mark at c needs a head at c−1 ≥ 0, and ▷ is only on column 0),
H1–H3 hold for every horizontal pair, and R_v holds for every vertical pair by construction.

*(⇒)* Let ϑ be a tiling. Put S_r := {c : c ≤ W−2−r}. We show by induction on r ≤ τ: there is a
computation path C₀ ⊢ … ⊢ C_r of M on x such that, for every c ∈ S_r, the pair (σ,h) of ϑ(c,r)
is (content, head-state-or-−) of cell c in C_r, and the head of C_r is on a column ≤ r (so in S_r,
as r ≤ τ ≤ (W−2)/2). Consequently, for every r ≤ τ, the tile on the head cell of C_r has h = the
state q of C_r and carries some α = (q′,σ′,D) ∈ δ(q,σ); in particular **q ≠ q_r** (δ(q_r,·) = ∅).
*r = 0:* H3 and t₀ force λ(c,0) = c for c ≤ N and B for c > N, and the label conditions force
(σ,h) to be C₀. *r → r+1 (r < τ):* let C_{r+1} be the successor of C_r by the α of its head tile
(D = L implies σ ≠ ▷, so the head is not on column 0). Let c ∈ S_{r+1}. Then c+1 ∈ S_r and, if
c ≥ 1, c−1 ∈ S_r, so both horizontal pairs around c exist and their (σ,h) agree with C_r; by H1/H2
the mark of ϑ(c,r) is (L,q′) iff the head of C_r is on c−1 and moves R, and (R,q′) iff it is on c+1
and moves L; for c = 0 an L-mark is excluded because cell 0 holds ▷. As C_r has one head, R_v
gives that (σ,h) of ϑ(c,r+1) is cell c of C_{r+1}. The head column grows by at most one. — So
C₀ ⊢ … ⊢ C_τ is a computation path none of whose configurations C_0,…,C_τ is in q_r. Every path enters {q_a,q_r} within τ
steps, so this one enters q_a: M accepts x. (Cells outside S_r — near the right border, where a
mark μ = (R,·) on column W−1 is not checked by any pair — may contain spurious heads; the cone
S_r shows that they cannot influence the computation before step τ.)

Size: |T_x| ≤ |Γ|(|Q|+1)(d+1)(2|Q|+1)(N+3) with d the maximal |δ(q,σ)|; R_h, R_v are computed by
testing all pairs. ∎

The lemma is the standard machine-to-tiling encoding (Lewis 1978, Fürer 1984, van Emde Boas 1997
"The convenience of tilings"); it is written out because the border handling is the usual pitfall,
and it is tested in §8.2.

---

## 3. The block-address tiling filter

### 3.1 Specification

Fix integers b ≥ 1 (block length), β ≥ 1, B := 2β, n := bβ (the grid is 2^n × 2^n), and a tile system
(T, R_h, R_v, t₀). Σ := {0,1}^b is the **block alphabet**; for w ∈ Σ* let w[i] be its i-th bit
(blocks concatenated, most significant bit first). An **address** u ∈ Σ^B has x(u) := u₁…u_β and
y(u) := u_{β+1}…u_{2β}; read in base 2^b, cell(u) := (val x(u), val y(u)) is a bijection
Σ^B → [2^n]² sending 0^B (all-zero blocks) to (0,0). Hadj(u,u′) :⟺ val y(u′) = val y(u) and
val x(u′) = val x(u)+1; Vadj(u,u′) :⟺ val x(u′) = val x(u) and val y(u′) = val y(u)+1.

Observations: Y := Σ ∪ {♯} ∪ T ∪ {π_c : c ∈ T} ∪ {?_i : 1 ≤ i ≤ 2n} ∪ {h, v}. Colours:
C := {I, TILE, BAD, B0, B1}; B_ξ (ξ ∈ {0,1}) means B0 or B1. Let w range over Σ^{≤B}, u,u′ over Σ^B, a,a′,c,d
over T. The language L and the required outputs S(s):

| row | string s | S(s) |
|---|---|---|
| (A) | w | {I} |
| (Q) | w ?_i | {B_{w[i]}} if i ≤ b·\|w\|, {BAD} otherwise |
| (P) | ♯; π_c; π_c c; π_c d (d ≠ c); π_c c ?_1; h; v | {BAD}; {TILE}; {I}; {BAD}; {BAD}; {I}; {I} |
| (K) | u♯ | {TILE} |
|  | u♯a | {BAD} if u = 0^B and a ≠ t₀, otherwise C |
|  | u♯a w (1 ≤ \|w\| ≤ B); u♯a u′♯; u♯a u′♯a′ | C |
|  | u♯a u′♯a′ h | {BAD} if Hadj(u,u′) and (a,a′) ∉ R_h, otherwise C |
|  | u♯a u′♯a′ v | {BAD} if Vadj(u,u′) and (a,a′) ∉ R_v, otherwise C |

L is prefix-closed and every string lies in exactly one row (rows are told apart by the first
non-block symbol and its position). Threshold: **k₀ := |Σ^{≤B}| + |T| + 3 = (2^{b(B+1)}−1)/(2^b−1) + |T| + 3.**

Compared with pfdm.tex Appendix A.1 (the filter F¹): blocks instead of bits; a complete claim
u♯au′♯a′ is now free, and the test is moved to one extra symbol h or v which says *which*
adjacency is being claimed.

### 3.2 Realization by a union of 6β+6 DFAs

**Block increment criterion.** For z ∈ Σ^β and j ∈ [β] let g_j(z) := 1 iff z_{j′} = 1^b for all
j < j′ ≤ β. Then val z′ = val z + 1 ⟺ z ≠ (1^b)^β and z′_j = (z_j + g_j(z)) mod 2^b for all j.
*Proof.* If z ≠ (1^b)^β, let r be the last index with z_r ≠ 1^b; then z + 1 = z₁…z_{r−1}(z_r+1)(0^b)^{β−r},
and g_j(z) = 1 iff j ≥ r, so the right-hand side describes exactly this string (z_r + 1 < 2^b, and
1^b + 1 ≡ 0^b). If z = (1^b)^β both sides are false. ∎

**Events** of a claim (u,a,u′,a′): Diff_j: u_j ≠ u′_j (j ∈ [B]); Ones_X: x(u) = (1^b)^β; Ones_Y:
y(u) = (1^b)^β; IncX_j: u′_j ≠ (u_j + g_j(x(u))) mod 2^b; IncY_j: u′_{β+j} ≠ (u_{β+j} + g_j(y(u))) mod 2^b
(j ∈ [β]); Top_h: (a,a′) ∈ R_h; Top_v: (a,a′) ∈ R_v. Let

 E_h := {Diff_j : β < j ≤ 2β} ∪ {IncX_j : j ∈ [β]} ∪ {Ones_X, Top_h},
 E_v := {Diff_j : j ≤ β} ∪ {IncY_j : j ∈ [β]} ∪ {Ones_Y, Top_v},

each of size 2β+2. By the criterion, ¬Hadj(u,u′) holds iff some event of E_h ∖ {Top_h} holds, so

 (★h) ¬[Hadj(u,u′) ∧ (a,a′) ∉ R_h] ⟺ ∃ e ∈ E_h : e(u,a,u′,a′),

and likewise (★v) with E_v.

**Construction 3.1 (the filter F = F_{b,β}(T,R_h,R_v,t₀)).** F is the disjoint union of the
following deterministic acyclic components; each has one initial vertex without incoming
transitions, and V₀(F) is the set of these initial vertices.

* **P:** p₀ (I, initial), p_♯ (BAD), p_c (TILE, c ∈ T), p₊ (I), p₋ (BAD), p_? (BAD), p_hv (I);
  p₀ –♯→ p_♯, p₀ –π_c→ p_c, p_c –c→ p₊, p_c –d→ p₋ (d ≠ c), p₊ –?₁→ p_?, p₀ –h→ p_hv, p₀ –v→ p_hv.
* **Q_j (j ∈ [B]):** vertices q^j_d (0 ≤ d < j) and q^j_{d,σ} (j ≤ d ≤ B, σ ∈ Σ), all coloured I, and
  sinks s^j_0 (B0), s^j_1 (B1), s^j_⊥ (BAD). On a block symbol, q^j_d → q^j_{d+1} (d+1 < j),
  q^j_{j−1} –σ→ q^j_{j,σ}, q^j_{d,σ} → q^j_{d+1,σ} (d < B). For every i in block j
  (b(j−1) < i ≤ bj, ι := i − b(j−1)): q^j_d –?_i→ s^j_⊥ and q^j_{d,σ} –?_i→ s^j_{σ[ι]}.
* **K (claim skeleton):** κ_{d,z} (I; 0 ≤ d ≤ B; z ∈ {0,1} records "all blocks so far are 0^b";
  initial κ_{0,1}); λ_z (TILE); ν⁰_bad (BAD), ν⁰_ok (C); ν_d (C, 1 ≤ d ≤ B); θ (C); ρ (C); ζ (BAD).
  κ_{d,z} –σ→ κ_{d+1, z∧[σ=0^b]}; κ_{B,z} –♯→ λ_z; λ_1 –t₀→ ν⁰_ok, λ_1 –a→ ν⁰_bad (a ≠ t₀),
  λ_0 –a→ ν⁰_ok; ν⁰_{ok/bad} –σ→ ν₁; ν_d –σ→ ν_{d+1} (d < B); ν_B –♯→ θ; θ –a′→ ρ; ρ –h→ ζ; ρ –v→ ζ.
* **W_e (e ∈ E_h ⊔ E_v, a tagged disjoint union, 4β+4 components):** the product of K with a
  finite *monitor* of e, which reads the symbols K reads and knows from K's state which block of
  which address, or which tile, is being read: for Diff_j it stores u_j and then compares u′_j;
  for Ones it keeps a conjunction flag over the blocks of x(u) (resp. y(u)); for IncX_j it stores
  u_j and the flag g_j(x(u)) (updated on the later blocks of x(u)) and then compares u′_j with
  (u_j + g_j) mod 2^b (IncY_j likewise); for Top it stores a and then tests (a,a′). W_e copies
  every transition of K except ρ –h→ ζ and ρ –v→ ζ, colours (κ, m) like κ, and, if e ∈ E_h
  (resp. E_v), has a transition (ρ, m) –h→ ω_e (resp. –v→) to a new vertex ω_e coloured C exactly
  when the monitor's final value says that e holds. Monitors have at most 2^{b+1}+4 or |T|+3
  values.

**Lemma 3.2 (realization).** L_I(F) = L and C(F,s) = S(s) for every s ∈ L.

*Proof.* F is a union of DFAs, so V_F(s) is the set of states of the components alive after s and
C(F,s) is the union of their colours. Languages: L(P) = {ε, ♯, π_c, π_c c, π_c d, π_c c ?₁, h, v};
L(Q_j) = Σ^{≤B} ∪ {w ?_i : i in block j}; L(K) = Σ^{≤B} ∪ all (K)-strings; L(W_e) ⊆ L(K) and
L(W_e) ⊇ L(K) minus the complete claims followed by h/v. So L_I(F) = L. Outputs, row by row:
ε: all components alive, all initial colours are I. (A) with |w| ≥ 1: P is dead (p₀ has no
block transitions); all Q_j, K, W_e are alive with colour I. (Q): only Q_{⌈i/b⌉} is alive (K, W_e
and P at p₀ have no ?-transitions; p₊ is reached only after π_c c); it ends in s_{w[i]} iff
|w| ≥ ⌈i/b⌉ ⟺ i ≤ b|w|, and in s_⊥ otherwise. (P): only P is alive (♯ is read elsewhere only after
B ≥ 2 blocks; π_c, h, v only in P); its colours are row (P). (K) except complete claims + h/v: P
and all Q_j are dead (no ♯-transitions), K and every W_e are alive and have K's colour, which is
the entry of row (K) (the flag z makes u♯a BAD exactly when u = 0^B and a ≠ t₀). Complete claim +
h: K is in ζ (BAD), the W_e with e ∈ E_v are dead (no h-transition), and W_e with e ∈ E_h is alive
(in ω_e, colour C) iff e holds. By (★h) the union is C if ¬[Hadj ∧ (a,a′) ∉ R_h] and {BAD}
otherwise. The same for v with (★v). ∎

### 3.3 Rigidity and correctness

**Lemma 3.3 (fooling set).** R := Σ^{≤B} ∪ {π_c : c ∈ T} ∪ {♯, 0^b ?₁, (10^{b−1}) ?₁} ⊆ L has |R| = k₀,
every member has a singleton output, and any two members r ≠ r′ have a suffix z (z = ε or a single
symbol) with rz, r′z ∈ L and distinct singleton outputs. Hence min(F) ≥ k₀.

*Proof.* Outputs: I on Σ^{≤B}, TILE on π_c, BAD on ♯, B0 and B1 on the last two. Different colours:
z = ε. w ≠ w′ ∈ Σ^{≤B}: if |w| = |w′|, pick a bit i ≤ b|w| where they differ, z = ?_i gives B_{w[i]}
vs B_{w′[i]}; if |w| < |w′|, take i := b|w′|, z = ?_i gives BAD vs B_{w′[i]}. π_c vs π_d (c ≠ d):
z = c gives I vs BAD. Fact 1.2. ∎

**Lemma 3.4 (correctness).** min(F) ≤ k₀ iff (T,R_h,R_v,t₀) tiles the 2^n×2^n square; then min(F) = k₀.

*Proof.* (⇐) Let t : Σ^B → T, t(u) := ϑ(cell(u)), for a tiling ϑ. The deterministic F′_t has the
states n_w (w ∈ Σ^{≤B}; I), A_c (c ∈ T; TILE), ⊥ (BAD), z₀ (B0), z₁ (B1) — k₀ states — initial n_ε and
the total transition function: n_w –σ→ n_{wσ} (|w| < B); n_w –?_i→ z_{w[i]} if i ≤ b|w| and ⊥
otherwise; n_ε –π_c→ A_c; n_u –♯→ A_{t(u)} (|u| = B); A_c –c→ n_ε; n_ε –h→ n_ε; n_ε –v→ n_ε; every other
pair → ⊥. F′_t is complete, so L ⊆ L(F′_t). Non-free strings: (A), (Q) reach n_w, z_{w[i]} or ⊥ as
required. (P): ♯ → ⊥ (n_ε is not a leaf as B ≥ 1); π_c → A_c; π_c c → n_ε; π_c d → ⊥;
π_c c ?₁ → ⊥ (1 > b·0); h, v → n_ε. (K): u♯ → A_{t(u)}; 0^B♯a with a ≠ t₀ → δ(A_{t₀},a) = ⊥. A
complete claim with Hadj(u,u′) and (a,a′) ∉ R_h followed by h: if a ≠ t(u) the run is in ⊥ after u♯a
and stays there; if a = t(u) it is in n_ε, then in A_{t(u′)} after u′♯, and a′ = t(u′) is impossible
because (t(u), t(u′)) = (ϑ(cell u), ϑ(cell u′)) ∈ R_h for horizontally adjacent cells; so a′ ≠ t(u′)
leads to ⊥ and h keeps ⊥. Same for v. So F′_t output-simulates F.

(⇒) Let F′ be a deterministic simulator with ≤ k₀ states, single-output with colour map χ (Fact
1.1), initial state q₀. By Lemma 3.3 it has exactly k₀ states, namely δ′(r), r ∈ R, pairwise
distinct. If s ∈ L has S(s) = {μ}, then χ(δ′(s)) = μ and δ′(s) = δ′(r) for an r ∈ R of colour μ.
*Return to the root:* S(π_c c) = {I}, so δ′(π_c c) = δ′(w), w ∈ Σ^{≤B}. If |w| ≥ 1 then, by ★,
δ′(w ?₁) = δ′(π_c c ?₁), but S(w ?₁) = {B_{w[1]}} and S(π_c c ?₁) = {BAD}. So δ′(π_c c) = q₀.
*The table:* S(u♯) = {TILE}, so δ′(u♯) = δ′(π_c) for a unique c =: t(u), and by ★
δ′(u♯ t(u)) = δ′(π_{t(u)} t(u)) = q₀. *Origin:* if t(0^B) = a ≠ t₀ then δ′(0^B♯a) = q₀ has colour
χ(q₀) = I (S(ε) = {I}) but S(0^B♯a) = {BAD}. *Adjacency:* if Hadj(u,u′) and (t(u),t(u′)) ∉ R_h, then
by ★ twice δ′(u♯t(u) u′♯t(u′)) = q₀, and by ★ once more δ′(u♯t(u)u′♯t(u′) h) = δ′(h), whose colour is
I (S(h) = {I}); but the required output is {BAD}. Same for v. So ϑ(cell u) := t(u) is a tiling. ∎

### 3.4 Parameters

**Lemma 3.5.** F = F_{b,β}(T, …) is an acyclic union of exactly 6β+6 DFAs (so it is TD with
|V₀| = 6β+6, and w(F) ≤ a(F) ≤ 6β+6); depth(F) = 4β+5; and

 log₂ D(F) ≤ 4n + 2 log₂|T| + log₂(n+8),  D(F) ≥ k₀ ≥ 2^{2n}.

Its size is n_F = O(β²(2^b+|T|)·(2^b+|T|+bβ)), and F is computable in time poly(n_F).

*Proof.* Components: 1 + B + 1 + |E_h| + |E_v| = 2 + 2β + 2(2β+2) = 6β+6. Longest string:
u♯au′♯a′h, of length 2B+5. D(F) ≤ |L|. With U := 2^{bB} = 2^{2n} and |Σ^{≤B}| ≤ 2U: (A) ≤ 2U;
(Q) ≤ 2n·2U; (P) = 3 + 2|T| + |T|² ≤ 6|T|²; (K) ≤ U(1 + |T|(1 + 2U + U(1+3|T|))) (the strings
u♯, u♯a, u♯aw, u♯au′♯, and u♯au′♯a′ with its two extensions). Summing and using U ≥ 4, |T| ≥ 1:
|L| ≤ (4n/U + 7.4)|T|²U² ≤ (n+8)|T|²U². Lower bound: D(F) ≥ min(F) ≥ k₀ by Facts 1.3 and
Lemma 3.3. Size: |V(P)| = |T|+6, |V(Q_j)| ≤ (B+1)2^b + B + 3, |V(K)| = 3B+9, |V(W_e)| ≤
(3B+9)(2^{b+1}+|T|+4) + 1; |Y| = 2^b + 2|T| + 2n + 3; |τ| ≤ |V|·|Y|; ⌈log₂(k₀+1)⌉ ≤ 2n + b + 2. ∎

(The exact D(F), components, width and depth were also computed for 12 small instances, §8.1.)

---

## 4. Upper bounds

**Lemma 4.1 (recognition).** For f computable in time poly(n), membership of F in 𝒲[f], 𝒜[f] and
𝒮[f] is decidable in deterministic time poly(n)·(n+1)^{f(n)}, poly(n)·(n+1)^{f(n)} and
poly(n)·2^{f(n)} respectively; membership in ℋ[f], 𝒰[f], 𝒟[f] in time poly(n).

*Proof.* 𝒮: subset construction, stopped after 2^{f(n)}+1 sets. 𝒲: subset construction, stopped
as soon as a set of size > f(n) appears; before that, all sets have size ≤ f, so there are at most
(|V|+1)^f of them. 𝒜: explore the reachable **run-count vectors** N_s : V → ℕ (N_s(v) = number of
runs on s ending in v; N_ε = 1_{V₀}, N_{sy}(v′) = Σ_{v : y ∈ τ(v,v′)} N_s(v)), stopping when a vector
with Σ_v N_s(v) > f appears; a(F) = sup_s Σ_v N_s(v), and the vectors explored before stopping are
multisets of size ≤ f over V, at most (|V|+1)^f of them. (This improves the n^{O(f)}2^{O(f²)} of
open5 Lemma 1.6.) ℋ, 𝒰: graph searches. 𝒟: acyclicity of the reachable part and a longest path. ∎

**Proposition 4.2.** (a) For f as above, PFDM-DEC on 𝒮[f] ∈ NTIME(poly(n)·2^{2f(n)}).
(b) For 𝒦 ∈ {𝒲,𝒜,ℋ,𝒰,𝒟} and f ≥ 1 as above, PFDM-DEC on 𝒦[f] ∈ NTIME(poly(n)·(n+1)^{2f(n)})
⊆ NTIME(2^{c₀ f(n) log₂ n}) for an absolute constant c₀.

*Proof.* Lemma 4.1, then Fact 1.3, using D ≤ 2^f on 𝒮[f], and D ≤ (n+1)^f on the other classes
(Fact 1.4; for 𝒟, |Y| ≤ n). The polynomial factor is n^e = 2^{e log n} ≤ 2^{e f log n}. ∎

---

## 5. The main theorems

### 5.1 The reduction

Let L ∈ NTIME(t), t(N) ≥ N, M its normal-form machine (§2) with τ(N) ≤ c_L t(N)², and fix a block
length rule b = b(N) ∈ {1, ⌈log₂ N⌉}. On input x (|x| = N ≥ 2):

1. n₁ := ⌈log₂(2τ(N) + N + 2)⌉, β := ⌈n₁/b⌉, n := bβ ≥ n₁ (so W = 2^n ≥ 2τ+N+2).
2. 𝒯_x := Lemma 2.1; F_x := F_{b,β}(𝒯_x) (Construction 3.1); k := k₀.
3. Output (F_x, k₀), padded with P unused colours (Fact 1.5) to a prescribed size.

By Lemmas 2.1 and 3.4, x ∈ L ⟺ min(F_x) ≤ k₀. Step 1 needs τ(N), or any value between c_L t(N)² and
a constant multiple of it; for the t used below (2^{m(N^t)}, N^{g(N)}) this is computable in
poly(N) time because m and g are.

### 5.2 Proof of Theorem A

*Membership.* Proposition 4.2(a) with f = m and Lemma 1.2(c).

*Hardness.* Let L ∈ 𝒩_m, say L ∈ NTIME(2^{m(N^t)}). Use §5.1 with b = 1, t(N) := 2^{m(N^t)}. Then
n = n₁ ≤ 2m(N^t) + log₂ c_L + 3 and |T_x| ≤ c_M(N+3), so by Lemma 3.5

 log₂ D(F_x) ≤ 12 m(N^t)   for N ≥ N_L

(precisely: 4n ≤ 8m(N^t) + O_L(1), 2log₂|T_x| ≤ 2log₂ N + O_L(1) ≤ 2m(N^t) + O_L(1), and
log₂(n+8) = O(log m(N^t)); so log₂ D(F_x) ≤ 10 m(N^t) + o(m(N^t)) ≤ 12 m(N^t) for N ≥ N_L), and
n_{F_x} ≤ N^{e_L} for a constant e_L (n ≤ poly(N) because m(n) ≤ n^{O(1)}). Choose j with 2^j ≥ 12 and
N^{t s^j} ≥ N^{e_L}, and pad to size n′ := N^{t s^j}. Then m(n′) ≥ 2^j m(N^t) ≥ 12 m(N^t) ≥ log₂ D(F_x), i.e. the padded instance lies in 𝒮[m]. For the finitely
many x with N < N_L output a fixed YES instance (the one-vertex filter with k = 1) or NO instance
(the same with k = 0). The map is polynomial-time. The hard instances are acyclic unions of DFAs
with 5 colours. ∎

### 5.3 Proof of Theorem B

(i) is Proposition 4.2(b).

(ii) Let L ∈ NTIME(N^{g(N)}). Use §5.1 with t(N) := N^{g(N)} and b := ⌈log₂ N⌉. Then
n₁ ≤ 2g(N) log₂ N + log₂ c_L + 4 and β ≤ n₁/log₂ N + 1 ≤ 2g(N) + 2 for N ≥ N_L := 16c_L. By Lemma 3.5,
F_x is an acyclic union of 6β+6 ≤ 12g(N)+18 ≤ 30g(N) DFAs of depth 4β+5 ≤ 8g(N)+13 ≤ 21g(N). Since
n_{F_x} ≥ N and g is nondecreasing, F_x ∈ 𝒰[30g] ∩ 𝒟[30g]. Small N: fixed instances as before. Also
2^b ≤ 2N and |T_x| = O(N), so n_{F_x} = O(g(N)²N²) — polynomial.

(iii) Let m_g(n) := g(n) log₂ n; it is admissible (expanding: m_g(n^s) = s g(n^s) log n ≥ 2 m_g(n)).
Membership: by (i), PFDM-DEC on 𝒦[g] ∈ NTIME(2^{c₀ g(n) log n}) ⊆ NTIME(2^{m_g(n^{c₀})}) ⊆ 𝒩_{m_g}.
Hardness: let L ∈ NTIME(2^{m_g(N^t)}) = NTIME(N^{t·g(N^t)}). Apply (ii) to g′(N) := t·g(N^t)
(nondecreasing, poly-time, ≥ 1; the proof of (ii) uses g′ ≤ poly only): L reduces to instances in
𝒰[30g′] ∩ 𝒟[30g′], where the bound 30g′(N) is in terms of N = |x| (proof of (ii)). Pad to size
n′ := N^{t s^j} with 2^j ≥ 30t and n′ ≥ n_{F_x}: then g(n′) ≥ 2^j g(N^t) ≥ 30t·g(N^t) = 30g′(N), so the
padded instance is in 𝒰[g] ∩ 𝒟[g] ⊆ 𝒦[g] for each 𝒦 (𝒰 ⊆ ℋ ⊆ 𝒜 ⊆ 𝒲, Fact 1.4). ∎

*Why expansion is needed for exact completeness.* Padding is the only way to move an instance into
a class defined by a bound in terms of n, and for the five parameters of Theorem B it multiplies
the bound g(n) only through g, while it multiplies the parameter's natural scale log n. For
slowly growing g (g = log log n, say) no polynomial padding absorbs the constant 30 of (ii); the
two-sided Θ-statement of §0 is then all we claim.

### 5.4 Corollary C

For c > 0 put g := ⌈log₂^c n⌉: nondecreasing, poly-time, ≥ 1 for n ≥ 2, expanding (with s ≥ 4^{1/c},
⌈s^c x⌉ ≥ 4x ≥ 2⌈x⌉ for x ≥ 1), and m_g(n²) = O(m_g(n)), so 𝒩_{m_g} = NTIME(2^{O(log^{c+1} n)}) by
Lemma 1.2(d). Theorem B(iii) gives completeness. For 𝒮[log^c n] (c ≥ 1), m = ⌈log^c n⌉ is
admissible with m(n²) = O(m(n)); Theorem A. Consequences, for exponent e > 1 (e = c+1, resp. c):

* *Not in NP.* If the problem were in NTIME(n^a), every L ∈ NTIME(2^{log^e n}) would be in
  NTIME(n^{a′}) ⊆ NTIME(2^{log^{(1+e)/2} n}), contradicting the hierarchy theorem.
* *Not NEXP-hard.* NEXP ⊆ NTIME(2^{O(log^e n)}) would contradict the hierarchy theorem.
* *Strict hierarchy.* For 1 < e < e′, a reduction from the e′-problem to the e-problem would give
  NTIME(2^{log^{e′} n}) ⊆ NTIME(2^{O(log^e n)}).
* *PSPACE.* PSPACE is closed under ≤_p; so the problem is in PSPACE iff its complete class
  NTIME(2^{O(log^e n)}) is contained in PSPACE (whether NTIME(2^{log² n}) ⊆ PSPACE is open).

### 5.5 Corollary D

(a) Suppose A decides PFDM-DEC in nondeterministic time p(n)·D(F)^{1/17}. Let m(N) := ⌈log₂² N⌉ and,
by the hierarchy theorem, L ∈ NTIME(2^{m(N)}) ∖ NTIME(2^{m(N)/2}). Run the reduction of §5.2 *without
padding* (b = 1): n_{F_x} ≤ N^{e_L} and log₂ D(F_x) ≤ 4n + O_L(log N) ≤ 8m(N) + O_L(log N). Then
"compute F_x, run A" decides L in time poly(N) + p(N^{e_L})·2^{(8m(N)+O_L(log N))/17} =
O(2^{(8/17)m(N) + O_L(log N)}) = o(2^{m(N)/2}), a contradiction.

(b) Suppose A runs in time p(n)·n^{w(F)/50}. Take g(N) := ⌈log₂ N⌉, L ∈ NTIME(N^{g(N)}) ∖
NTIME(N^{g(N)/2}), and the reduction of Theorem B(ii) without padding: w(F_x) ≤ 6β+6 ≤ 12g(N)+18 and
n_{F_x} = O_L(g(N)² N²), so log₂ n_{F_x} ≤ 2log₂ N + O_L(log log N). The time is
poly(N)·2^{(12g+18)(2 log N + O(log log N))/50} = 2^{(24/50+o(1)) log² N} = o(2^{(1/2)log² N}) = o(N^{g/2}).
Contradiction. The same computation applies to a(F) and |V₀| (both ≤ 6β+6 on F_x) and to the number
of DFAs; for the depth (≤ 4β+5 ≤ 8g+13), 16/34 < 1/2 gives (c). ∎

(The constants 1/17, 1/50, 1/34 are artefacts of the one-tape simulation and of the 6β+6
components; they are not optimized.)

---

## 6. Relation to the paper, and what this does and does not settle

* pfdm.tex Theorem 6.6 (constant bounds: NP-complete) is the case g = O(1) of Theorem B (i)+(ii)
  together with the known NP-hardness for w = a = 1; Theorem 6.7 (bounds n^ε: NEXP-complete) is
  the case g = n^ε of Theorem B(iii) (𝒩_{n^ε log n} = NEXP). Theorem 6.8 is superseded by
  Corollary C. So the classification of the paper becomes a single statement: *on each of the six
  parameter classes, the complexity of PFDM-DEC is the nondeterministic time class determined by
  log D (resp. parameter·log n), from NP (constant) through every NTIME(2^{O(log^c n)}) to NEXP (n^ε).*
* Open question 4 of pfdm.tex: "Are the polylogarithmic classes in NP for small c?" — **No, for
  every c > 0** (Corollary C), unconditionally. "Are they in PSPACE?" — **iff NTIME(2^{polylog})
  ⊆ PSPACE** for the respective exponent; this is a standard open problem, so no unconditional
  answer can be expected from filter-specific arguments. "No natural class on which binary-k
  PFDM-DEC is PSPACE-complete": not settled; Theorems A/B show that none of the parameter-defined
  classes considered here can be, unless some 𝒩_m equals PSPACE.
* Not settled: the forest class and the "eventual width" class are polynomial-D classes and are
  covered by Theorem 6.6; the unary-k variants (open5 §8) are not treated here — with unary k the
  instance size is ≥ k₀ ≥ 2^{2n} and the picture is different. Exact constants in the exponent
  (between 1/17 and 2 for D) are not determined.

## 7. On the SAT check (soundness of the encoding and of the symmetry fixing)

`minsat.py` decides "∃ deterministic F′ with K states output-simulating F" from Det(F) (all
strings of L_I(F) enumerated). Variables: d[q,y,q′] (exactly one q′ per (q,y): WLOG complete, since
adding transitions never changes δ′ on defined strings), one colour per state (Fact 1.1), and
r[X,q]. Clauses r[X₀,0], r[X,q] → ¬col[q,c] (c ∉ C(X)), r[X,q] ∧ d[q,y,q′] → r[Xy,q′]. If F′
simulates F, setting r to the set of reachable pairs satisfies all clauses; conversely in any model
the reachable pairs are forced true by induction, so (OS) holds. Mode `fixed` adds the unit clauses
d[i(r′), y, i(r′y)] for r′, r′y ∈ R, where i is an enumeration of the fooling set R: in a simulator
with K = k₀ = |R| states the states δ′(r) are pairwise distinct (Lemma 3.3, which the script
re-checks by brute force for each instance) and exhaust the state set, so renaming state δ′(r) to
i(r) is WLOG, and then δ′(r′y) = δ′(r) forces these transitions. Every model found is
re-checked string by string by `check_simulator`, independently of the encoding.

## 8. Computational evidence (own code, this folder)

All runs: Python 3, python-sat (CaDiCaL 1.5.3).

### 8.1 Realization lemma and parameters — `check_realization.py`

`python3 check_realization.py 1` builds F_{b,β} for random tile systems with (b,β,|T|) ∈
{(1,1,2),(1,1,3),(2,1,2),(1,2,2),(3,1,2),(2,2,1)}, enumerates L_I(F) with V_F(s) for every string,
and asserts L_I(F) = L and C(F,s) = S(s) against the table of §3.1 generated independently
(`Inst.spec`). Output (abridged; all 12 instances pass):

```
b=1 beta=1 |T|=2: OK realization; comps 12, width 12, D 207, depth 9, V 202, Y 11, k0 12, |L| 316
b=1 beta=1 |T|=3: OK realization; comps 12, width 12, D 252, depth 9, V 213, Y 13, k0 13, |L| 607
b=2 beta=1 |T|=2: OK realization; comps 12, width 12, D 413, depth 9, V 241, Y 15, k0 26, |L| 4388
b=1 beta=2 |T|=2: OK realization; comps 18, width 18, D 1521, depth 13, V 447, Y 13, k0 36, |L| 4758
b=3 beta=1 |T|=2: OK realization; comps 12, width 12, D 613, depth 9, V 315, Y 21, k0 78, |L| 67274
b=2 beta=2 |T|=1: OK realization; comps 18, width 18, D 3037, depth 13, V 557, Y 17, k0 345, |L| 352771
```
(components = width = 6β+6 and depth = 4β+5 exactly, as in Lemma 3.5.)

### 8.2 Machine → tiling — `ntm2tiling.py`

`python3 ntm2tiling.py` builds 𝒯_x (Lemma 2.1, with the column-0 rule and W ≥ 2τ+N+2) for two toy
machines — `exists-one` (nondeterministic: guess a cell, accept iff it holds 1) and `last=first`
(deterministic, walks right then back left, exercising L-moves and the end marker) — for all
inputs of length ≤ 3, decides tileability of the W×W square by SAT, and compares with direct
simulation of the machine. Output: `ntm2tiling.out`. At the time of writing 24 of the 30 cases
had finished (all 15 of `exists-one`, N ≤ 3; 9 of `last=first`, N ≤ 3 partially; grids 8×8 to
32×32, |T| up to ~520), with **0 disagreements**; NO instances on the 32×32 grid take several
minutes of SAT each, and the run may be cut by its 3000 s timeout before the last cases. (An
earlier run, with the weaker grid bound W ≥ τ+2 and without the column-0 rule, also agreed on all
30 cases; the final rules are the ones the proof needs.)

### 8.3 min(F) ≤ k₀ ⟺ tiling — `test_min.py`, `test_curated.py`

For each instance: (1) the fooling set R of Lemma 3.3 is verified pair by pair (⇒ min ≥ k₀);
(2) tileability is decided by brute force (`tiling.py`); (3) SAT decides min(F) ≤ k₀ (`fixed` mode,
§7); (4) for YES instances, both the SAT model and the explicit simulator F′_t of Lemma 3.4 are
checked on every string of L_I(F).

```
python3 test_min.py 3 60 1 1 fixed  ->  b=1 beta=1: {'yes': 35, 'no': 25}; ... min<=k0 iff tiling in all trials
python3 test_min.py 4 12 2 1 fixed  ->  b=2 beta=1: {'yes': 7, 'no': 5};  ... min<=k0 iff tiling in all trials
python3 test_min.py 5 12 1 2 fixed  ->  b=1 beta=2: {'yes': 4, 'no': 8};  ... min<=k0 iff tiling in all trials
python3 test_curated.py 2 1 / 1 2   ->  4x4 grid, curated systems (row chains of length 3 = NO, of length 4 = YES,
                                        checkerboard, shift, an Rh/Rv interplay NO instance): all agree
```
(Files `out_min_*.txt`, `out_cur_*.txt`.) In mode `full` (no symmetry fixing) YES instances with
b = β = 1 are confirmed quickly; NO instances time out (12! symmetric states), which is why the
fixed mode, justified in §7, is used.

What the experiments do **not** check: the asymptotic counting of Lemma 3.5 beyond these sizes, and
the complexity-theoretic arguments of §§4–5, which are proofs, not computations.

## 9. Literature search

Searched (arXiv API, Dec 2026): "filter minimization combinatorial" (finds Zhang–Shell 2020 cover
filters, Zhang–Shell 2022 "a general class of combinatorial filters that can be minimized
efficiently" (arXiv:2209.04567), Rahmani–O'Kane SAT-based reduction, and the ICRA paper
arXiv:2107.07111 — none studies parametrized nondeterministic minimization); "NTIME polylog
complete" (nothing relevant). Semantic Scholar was rate-limited. Known background used: tiling
encodings of NTIME (Lewis 1978; Fürer 1984; van Emde Boas 1997), scaled-down succinct problems
(the general principle that a 2^{m}-size tableau addressed by O(m) bits gives NTIME(2^{O(m)})
hardness is folklore; e.g. Papadimitriou–Yannakakis 1986 for m = poly), the nondeterministic
hierarchy theorem (Seiferas–Fischer–Meyer 1978, Žák 1983). I found no prior statement of
Theorems A/B or Corollaries C/D; the *technique* is standard, the filter (block addresses with
h/v-split claims) and the matching parameter bounds are, as far as I can tell, new.

## 10. Hostile self-review

1. *Is D(F) the right count?* D counts the reachable non-empty information states; Lemma 3.5
   bounds it by |L_I(F)|, which is safe. The lower bound D ≥ k₀ shows the instances are not
   accidentally easier than claimed.
2. *Padding.* Unused colours do not appear on any vertex, so "C" as a vertex colour set in
   Construction 3.1 is the original 5-colour set and outputs are unchanged; but S(s) = C for free
   strings now means "all 5 original colours", which is what the simulator is allowed — free
   strings impose nothing either way. The padded instance has the same min(F) and parameters.
3. *Recognizability in the class definitions.* "PFDM-DEC on 𝒦" requires deciding F ∈ 𝒦; Lemma 4.1
   does this within the time bounds (for 𝒜 with a new run-count argument). If one prefers promise
   problems, nothing changes.
4. *Lemma 2.1 border.* The tile system cannot see the right border, and a spurious R-mark on column
   W−1 can create a second head. The cone argument handles it, using W ≥ 2τ+N+2. An earlier draft
   of the code lacked the "no L-mark on ▷" rule; it was added before the final runs (it is needed
   for the proof, column 0 has no left neighbour).
5. *One-tape cost.* The square in τ = c t² only changes constants (the factor 2 in n₁ ≤ 2m + O(1)
   and 2g + 2 in β), absorbed by expansion in Theorems A/B(iii) and accounted for in Corollary D.
6. *Expansion hypothesis.* Theorem A for m = log n gives NP-completeness of 𝒮[log n] (D ≤ n) — this
   uses padding to size N^{s^j}, legitimate since m(n^s) = s m(n).
7. *Theorem B(iii) applies (ii) to g′ = t·g(N^t)*, which may exceed N; the proof of (ii) only needs
   g′ ≤ poly(N) (for the unary n₁ and polynomial size), true as g(n) ≤ n.
8. *Corollary D(b).* The size bound n_{F_x} = O(g²N²) matters (log n enters the exponent); it holds
   because b = ⌈log N⌉ gives 2^b ≤ 2N, |T_x| = O(N), |Y| = O(N), |V| = O(β²N), |τ| ≤ |V||Y|.
9. *What is not claimed:* nothing about unary k, about SSO/intersection semantics, or about
   deterministic input (where D ≤ |V| and the problem is NP-complete).
