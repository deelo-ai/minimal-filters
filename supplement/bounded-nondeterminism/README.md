# Bounded nondeterminism: PFDM-DEC costs n^Θ(g)

> **Supports:** theory paper Thm 10.2 (§10.2).
>
> **Read the paper first;** this is the working report behind it, written during the research rounds
> (see [`docs/PROCESS.md`](../../docs/PROCESS.md)). The `refute*/` subfolders hold the checking agents' reports.
>
> **Internal labels used below:** Theorems 1, 3, 4 = Thm 10.2.
>
> `pfdm.tex` is the project's earlier report, which is not included; its labels map to the theory paper as in [`../INDEX.md`](../INDEX.md#labels-of-the-earlier-report-pfdmtex).

*Original title of the working report:* PFDM-DEC with limited nondeterminism: an exact classification

Track: *intermediate* (deepened version). This file is self-contained. It supersedes
`proof.md` in this folder, which it reuses (§§2–3 there are reproduced here with fixes).
Companion to §6.6 of the earlier report `pfdm.tex` (not included in this repository) (Theorems 6.6–6.8: `thm:np-classes`, `thm:nexp-classes`,
`thm:intermediate`), its open question 4 ("the intermediate regime"), and its note
`open5_restricted.md` (not included either).

All code is in `supplement/bounded-nondeterminism`. The commands and
their outputs are in §9. The Lean files are in `lean/`.

---

## 0. Summary

**Setting.** PFDM-DEC asks, for a filter F and a number k given in binary, whether some
deterministic filter with at most k states output-simulates F. The instance size is
n = |V|+|Y|+|C|+|τ|+⌈log₂(k+1)⌉. D(F) is the number of reachable non-empty information states.
The paper uses six parameter classes, each with a bound f:

| class | condition on F |
|---|---|
| 𝒲[f] | width w(F) ≤ f(n) |
| 𝒜[f] | ambiguity a(F) ≤ f(n) |
| ℋ[f] | transition-deterministic with ≤ f(n) initial vertices |
| 𝒰[f] | a union of ≤ f(n) DFAs |
| 𝒟[f] | acyclic of depth ≤ f(n) |
| 𝒮[f] | log₂ D(F) ≤ f(n) |

For a function m let **𝒩_m := ⋃_{t≥1} NTIME(2^{m(n^t)})**.

**Main results.**

**Theorem 1 (classification, no growth condition).** Let g be nondecreasing with
1 ≤ g(n) ≤ n, such that ⌊g(n)⌋ is computable from 1^n in polynomial time. Let
𝒦 ∈ {𝒲, 𝒜, ℋ, 𝒰}. Then PFDM-DEC on 𝒦[g] is complete for 𝒩_{g·log} = ⋃_t NTIME(n^{t·g(n^t)})
under polynomial-time many-one reductions. The same holds for 𝒦 = 𝒟 if g ≥ 2 eventually.

Unconditional dichotomy: PFDM-DEC on 𝒦[g] is in NP if g is bounded, and it is NP-complete
then. If g is unbounded it is not in NP.

Examples:

| bound g | complete for |
|---|---|
| log log n | NTIME(n^{O(log log n)}) |
| log* n | NTIME(n^{O(log* n)}) |
| log^c n (c > 0 rational) | NTIME(2^{O(log^{c+1} n)}) |
| n^ε | NEXP |

**Theorem 2 (information states).** Let m be nondecreasing with log₂ n ≤ m(n) ≤ n^{O(1)},
computable in polynomial time, and such that m(n)/log₂ n is nondecreasing (more generally,
expanding: m(n^s) ≥ 2m(n) for some s). Then PFDM-DEC on 𝒮[m] is 𝒩_m-complete. It is in NP if
and only if m = O(log n), unconditionally.

**Theorem 3 (two observations).** All hardness statements of Theorems 1 and 2 for
𝒲, 𝒜, ℋ, 𝒰 and 𝒮 hold already for filters over the observation alphabet {a, b}. The hard
instances are unions of DFAs whose vertices carry 5 colours in total.

**Theorem 4 (fine-grained, unconditional).** PFDM-DEC is decidable in *nondeterministic*
time poly(n)·D(F)². For every ε < 1/8 and every polynomial p, no nondeterministic algorithm
decides it in time p(n)·D(F)^ε. No nondeterministic algorithm decides it in time
p(n)·n^{w(F)/50}; the same holds with w replaced by a, by |V₀| on TD filters, or by the number
of DFAs. On acyclic filters, none decides it in time p(n)·n^{depth(F)/34}.

**Lemma 5 (D is the tableau area).** Let F be the block-address tiling filter of §3 with block
length b ≥ 2 on the 2^n × 2^n grid with tile set T. Then

  2^{2n} ≤ k₀ ≤ D(F) ≤ |T|·(4n+30)·2^{2n}.

**Lean.** The combinatorial core of the block filter is machine-checked in Lean 4 + Mathlib
(`lean/BlockInc.lean`). This covers the block-increment criterion with carry, its
digit-by-digit form (the events IncX_j), and the event characterization (★h) of
non-adjacency. There is no `sorry` and no axiom beyond the standard three.

**Changes from the first version of this track.**

1. *Expansion is gone from Theorem B.* The first version needed g(n^s) ≥ 2g(n), so it gave
   only a two-sided Θ statement for g = log log n. Theorem 1 holds for every g. The new idea
   is to take block length b = c·⌈log₂ N⌉ with a constant c that depends on the reduction
   exponent t. The number of components then drops to about 12g/c + 18, while the instance
   stays polynomial: the alphabet has size N^c. The additive constant is absorbed because g
   is unbounded. The bounded case is the paper's NP side.
2. *Dichotomies.* For every unbounded g the problem is not in NP, unconditionally. The
   reduction has a fixed polynomial degree independent of the source language (§5.4). The
   first version had this only for polylogarithmic g.
3. *Two observations* (Theorem 3), by checking that the paper's exact binarization Bin,
   applied componentwise, preserves the number of DFAs, the width, the ambiguity and log D up
   to +O(log n). This answers the refuter's remark that the first version needed
   |Y| = Θ(N).
4. *D is the tableau area* (Lemma 5, new, b ≥ 2). It improves the exponent in Theorem 4(a)
   from 1/17 to any ε < 1/8.
5. *Refuter fixes.*
   - The admissible examples are corrected (§1.2).
   - The padding uses unreachable vertices, so |C| = 5 literally (Fact 1.5).
   - c is restricted to rationals in Corollary 1.3.
   - "nondeterministic" is stated explicitly in Theorem 4, and the claim that it "justifies
     the practical pipeline" is dropped.
   - The literature on limited nondeterminism is cited.

**How much is new (honest weighting).** The source technique is standard: a scaled-down
succinct tiling of an NTIME tableau (Lewis 1978; Fürer 1984; Papadimitriou–Yannakakis 1986;
Balcázar–Lozano–Torán 1992; van Emde Boas 1997). The rigid address trie and the fooling-set
argument are the paper's own (pfdm.tex §5.2, Appendix A.1). What is new:

- the block-address filter with h/v-split claims;
- the parameter accounting that makes every measure of nondeterminism tight up to constants;
- the trick of growing the alphabet with the reduction exponent, which removes all growth
  conditions;
- the area lemma;
- the parameter-preservation check for Bin.

The result is a complete and exact answer to the first half of the paper's open question 4,
and an exact classification of the whole "restricted nondeterminism" section. It is not a new
proof technique.

---

## 1. Preliminaries

### 1.1 Facts used

* **Fact 1.1 (normal form, rule ★).** If a deterministic F′ output-simulates F, then so does
  any F′ whose colour sets are shrunk to single colours. In a deterministic F′, if
  δ′(s) = δ′(t) and δ′(sz), δ′(tz) are defined, then δ′(sz) = δ′(tz).
* **Fact 1.2 (fooling pairs).** Suppose s, t, sz, tz ∈ L_I(F) and C(F,sz) ∩ C(F,tz) = ∅.
  Then δ′(s) ≠ δ′(t) in every deterministic simulator F′. A set R of strings in which every
  two members form a fooling pair forces |V(F′)| ≥ |R|.
* **Fact 1.3 (determinize and search; pfdm.tex §6.6, open5 Thm 2.1).** min(F) ≤ D(F).
  PFDM-DEC is decided by a nondeterministic algorithm in time poly(n)·D(F)²:
  1. Build Det(F).
  2. Accept if k ≥ D(F).
  3. Otherwise guess F′ with at most k < D(F) states, and check (OS) on the at most D(F)·k
     reachable pairs (V_F(s), δ′(s)).
* **Fact 1.4 (counting).** D(F) ≤ (|V|+1)^{w(F)}. Also w ≤ a; a ≤ |V₀| for TD filters; a ≤ r
  for a union of r DFAs; and D(F) ≤ (|Y|+1)^{depth} for acyclic F. Moreover 𝒰[f] ⊆ ℋ[f] ⊆
  𝒜[f] ⊆ 𝒲[f].
* **Fact 1.5 (padding by unreachable vertices).** Add P new vertices with colour I and no
  transitions to the vertex set of one DFA component, not as initial vertices. This changes
  none of the following:
  - L_I(F), any C(F,s), or min(F);
  - D, w, a, |V₀|, the number of DFAs, acyclicity or depth;
  - the colour set C.

  It increases n by exactly P. (The first version padded with unused colours. That also
  works, but the colour set then grows. This version keeps |C| = 5.)
* **Nondeterministic time hierarchy (Seiferas–Fischer–Meyer 1978; Žák 1983).** If h is
  time-constructible and f(n+1) = o(h(n)), then NTIME(f) ⊊ NTIME(h).

### 1.2 The classes 𝒩_m

**Lemma 1.1.** Let m be nondecreasing with m(n) ≥ log₂ n. Suppose that either
(E) m is expanding: m(n^s) ≥ 2m(n) for some s ≥ 2 and all n ≥ 2; or
(G) m = g·log₂ n with g ≥ 1 nondecreasing.
Then:
(a) 𝒩_m is closed under polynomial-time many-one reductions;
(b) NP ⊆ 𝒩_m;
(c) under (E), NTIME(2^{a·m(n)}·n^a) ⊆ 𝒩_m for every constant a;
(d) under (E) and m(n²) = O(m(n)), 𝒩_m = NTIME(2^{O(m(n))}).

*Proof.* Let A ≤_p B via f with |f(x)| ≤ |x|^a, and let B ∈ NTIME(2^{m(n^t)}). Then
A ∈ NTIME(|x|^a + 2^{m(|x|^{at})}), because m is nondecreasing. It remains to absorb the term
|x|^a:
- Under (G), m(n^{t′}) = g(n^{t′})·t′ log n ≥ t′ log n, so |x|^a ≤ 2^{m(|x|^a)}. With
  t′ := at, A ∈ NTIME(2·2^{m(|x|^{t′})}).
- Under (E), |x|^a ≤ 2^{a m(|x|)} ≤ 2^{m(|x|^{s^j})} for 2^j ≥ a.

This proves (a). (b) follows since n^a ≤ 2^{m(n^a)}. For (c), 2^{a m(n)} n^a ≤ 2^{2a m(n)}
≤ 2^{m(n^{s^j})} for 2^j ≥ 2a. For (d), m(n^t) = O_t(m(n)), and conversely (c) holds. ∎

*Sufficient condition for (E).* If m(n)/log n is nondecreasing, then
m(n²) = 2 log n·(m(n²)/log n²) ≥ 2m(n). Examples (all satisfy (E)):
- log n, log^c n (c ≥ 1), log n·log log n (for n ≥ 4), and n^ε;
- max(log₂ n, 2^{√log₂ n}), with s = 4: 2^{2√x} ≥ 2·2^{√x} for x ≥ 1.

This corrects the first version, which listed the bare 2^{√log n} and log n·log log n.
Those fall below log₂ n for some small n.

**Corollary 1.2 (class identities).**

| m | 𝒩_m |
|---|---|
| log n | NP |
| log^c n, c ≥ 1 | NTIME(2^{O(log^c n)}) |
| n^ε | NEXP |
| g·log n with g bounded | NP |
| g = log log n | NTIME(n^{O(log log n)}) |
| g = ⌈log^c n⌉ | NTIME(2^{O(log^{c+1} n)}) |

**Corollary 1.3 (polylogarithmic exponents).** Use g = ⌈log₂^c n⌉ with c > 0 rational (so that
g is polynomial-time computable).

---

## 2. Source problem: scaled square tiling (Lemma 2.1)

An instance of square tiling is a tile system (T, R_h, R_v, t₀) together with n. A **tiling**
is a map ϑ : [2^n]² → T with ϑ(0,0) = t₀ such that (ϑ(x,y), ϑ(x+1,y)) ∈ R_h and
(ϑ(x,y), ϑ(x,y+1)) ∈ R_v whenever both cells exist.

**Normal form of machines.**
- M is a one-tape NTM with tape alphabet Γ ⊇ {0,1,▷,␣}, states Q with distinguished
  q_s, q₀, q_a, q_r, and transition relation δ : Q×Γ → 2^{Q×Γ×{L,R,S}}.
- The initial configuration on x ∈ {0,1}^N is: state q_s, head on cell 0, tape ▷x␣␣….
- δ(q_s,▷) = {(q₀,▷,R)}, and q_s occurs in no other transition.
- Every move on ▷ writes ▷ and has direction R (or S, only for q_a). No move on a symbol
  other than ▷ writes ▷.
- δ(q_a,σ) = {(q_a,σ,S)} and δ(q_r,σ) = ∅.
- Every computation path enters {q_a, q_r} within τ(N) steps.

For L ∈ NTIME(t) with t(N) ≥ N such an M exists with τ ≤ c_L·t². This is the textbook
one-tape simulation, which also applies to nondeterministic machines.

**Lemma 2.1.** Let M be in normal form. From x one computes in time poly(N) a tile system
𝒯_x with |T_x| ≤ c_M(N+3) such that, for every n with W := 2^n ≥ 2τ(N)+N+2,
M accepts x ⟺ 𝒯_x tiles the W×W square.

*Construction.*
- A tile is (σ, h, α, μ, λ), where σ ∈ Γ and h ∈ Q ∪ {−}.
- α ∈ δ(h,σ) if h ≠ −, and α = − otherwise.
- μ ∈ {−} ∪ ({L,R}×Q).
- λ ∈ {−, 0, …, N, B}.

The tiles must satisfy:
- λ = 0 ⇒ (σ,h) = (▷,q_s);
- 1 ≤ λ ≤ N ⇒ (σ,h) = (x_λ,−);
- λ = B ⇒ (σ,h) = (␣,−);
- λ = − ⇒ h ≠ q_s;
- σ = ▷ ⇒ μ ∉ {L}×Q.

Put t₀ := (▷, q_s, (q₀,▷,R), −, 0).

R_h(l,r) holds iff
- (H1) μ_r = (L,q) for some q ⟺ h_l ≠ − and α_l moves R; and then α_l enters q;
- (H2) μ_l = (R,q) for some q ⟺ h_r ≠ − and α_r moves L; and then α_r enters q;
- (H3) λ_r = succ(λ_l), where succ(−) = −, succ(j) = j+1 for j < N, succ(N) = B, and
  succ(B) = B.

R_v(d,u) holds iff
- λ_u = −;
- σ_u is the symbol written by α_d if h_d ≠ −, and σ_d otherwise;
- h_u = q′ if h_d ≠ − and α_d = (q′,·,S); else h_u = q′ if μ_d = (·,q′); else h_u = −.

*(⇐)* Take an accepting path, extended by the q_a self-loop. Tile row r with configuration
C_r, its marks and its labels. The head of C_r is on a column ≤ r ≤ W−2, so R-moves stay in
the grid, and L-moves never occur on ▷. All constraints hold by construction.

*(⇒)* Let S_r := {c : c ≤ W−2−r}. Claim, by induction on r ≤ τ: there is a path
C₀ ⊢ … ⊢ C_r such that (σ,h) of ϑ(c,r) agrees with cell c of C_r for every c ∈ S_r, and the
head of C_r lies on a column ≤ r.
- *Base, r = 0.* (H3) and t₀ force the labels, and the labels force C₀.
- *Step, r → r+1.* Let c ∈ S_{r+1}. Then c±1 ∈ S_r where those columns exist. By (H1)/(H2)
  the mark of ϑ(c,r) is exactly the move of the unique head of C_r into c. Column 0 cannot
  carry an L-mark, because it holds ▷. So R_v gives cell c of C_{r+1}.

The head tile on each row r ≤ τ carries some α ∈ δ(q,σ), so q ≠ q_r. Hence this path never
enters q_r, and it must enter q_a within τ steps. Spurious heads that come in from the
unchecked column W−1 never reach the cone. ∎

(The proof is tested on 30 toy cases and on about 200 random machines; see §9.)

---

## 3. The block-address tiling filter

### 3.1 Specification

**Parameters.** Fix b ≥ 1 (block length), β ≥ 1, B := 2β and n := bβ, and a tile system
(T, R_h, R_v, t₀).

**Addresses.**
- Σ := {0,1}^b is the block alphabet. For w ∈ Σ*, w[i] is its i-th bit, with the most
  significant bit first.
- An address u ∈ Σ^B has an x-part x(u) = u₁…u_β and a y-part y(u) = u_{β+1}…u_B.
- cell(u) := (val x(u), val y(u)) in base 2^b. This is a bijection Σ^B → [2^n]², and
  0^B ↦ (0,0).
- Hadj(u,u′) ⟺ val y(u′) = val y(u) and val x(u′) = val x(u)+1.
- Vadj(u,u′) ⟺ val x(u′) = val x(u) and val y(u′) = val y(u)+1.

**Observations and colours.**
- Y := Σ ∪ {♯} ∪ T ∪ {π_c : c ∈ T} ∪ {?_i : 1 ≤ i ≤ 2n} ∪ {h, v}.
- C := {I, TILE, BAD, B0, B1}.

**Language and outputs.** Below, w ∈ Σ^{≤B}; u, u′ ∈ Σ^B; and a, a′, c, d ∈ T.

| row | string s | S(s) |
|---|---|---|
| (A) | w | {I} |
| (Q) | w ?_i | {B_{w[i]}} if i ≤ b·\|w\|, else {BAD} |
| (P) | ♯; π_c; π_c c; π_c d (d≠c); π_c c ?₁; h; v | {BAD}; {TILE}; {I}; {BAD}; {BAD}; {I}; {I} |
| (K) | u♯ | {TILE} |
| | u♯a | {BAD} if u = 0^B and a ≠ t₀, else C |
| | u♯a w (1 ≤ \|w\| ≤ B); u♯a u′♯; u♯a u′♯a′ | C |
| | u♯a u′♯a′ h | {BAD} if Hadj(u,u′) and (a,a′) ∉ R_h, else C |
| | u♯a u′♯a′ v | {BAD} if Vadj(u,u′) and (a,a′) ∉ R_v, else C |

**Threshold.** k₀ := |Σ^{≤B}| + |T| + 3.

### 3.2 Realization by 6β+6 DFAs

**Block-increment criterion.** For z ∈ Σ^β let g_j(z) := 1 iff z_{j′} = 1^b for all j′ > j.
Then

  val z′ = val z + 1 ⟺ z ≠ (1^b)^β and z′_j ≡ z_j + g_j(z) (mod 2^b) for all j.

This is machine-checked in `lean/BlockInc.lean` as `inc_iff` and `incOK_iff_digits`, in a
little-endian presentation with an arbitrary carry and base q ≥ 2.

**Events.** For a claim (u,a,u′,a′):
- Diff_j: u_j ≠ u′_j.
- Ones_X: x(u) = (1^b)^β. Ones_Y: y(u) = (1^b)^β.
- IncX_j: u′_j ≢ u_j + g_j(x(u)). IncY_j is the same on the y-part.
- Top_h: (a,a′) ∈ R_h. Top_v: (a,a′) ∈ R_v.

Group them as
- E_h := {Diff_j : j > β} ∪ {IncX_j} ∪ {Ones_X, Top_h},
- E_v := {Diff_j : j ≤ β} ∪ {IncY_j} ∪ {Ones_Y, Top_v}.

By the criterion, ¬Hadj(u,u′) ⟺ some event of E_h ∖ {Top_h} holds. This is
machine-checked as `not_hadj_iff`. Hence

  (★h) ¬[Hadj(u,u′) ∧ (a,a′) ∉ R_h] ⟺ ∃ e ∈ E_h : e holds,

and (★v) holds likewise.

**Construction 3.1.** F is the disjoint union of the following acyclic DFAs. V₀ is the set of
their initial vertices.

* **P:**
  - Vertices: p₀ (I, initial), p_♯ (BAD), p_c (TILE), p₊ (I), p₋ (BAD), p_? (BAD) and
    p_hv (I).
  - Transitions: p₀ –♯→ p_♯; p₀ –π_c→ p_c; p_c –c→ p₊; p_c –d→ p₋ (d ≠ c); p₊ –?₁→ p_?;
    p₀ –h,v→ p_hv.
* **Q_j (j ∈ [B]):**
  - Vertices: q^j_d for d < j, and q^j_{d,σ} for j ≤ d ≤ B (both coloured I); sinks
    s^j_0 (B0), s^j_1 (B1) and s^j_⊥ (BAD).
  - The component counts blocks and stores block j.
  - For each bit i of block j, with ι := i − b(j−1): q^j_d –?_i→ s^j_⊥ and
    q^j_{d,σ} –?_i→ s^j_{σ[ι]}.
* **K (claim skeleton):**
  - Vertices: κ_{d,z} (I, initial κ_{0,1}); λ_z (TILE); ν⁰_bad (BAD), ν⁰_ok (C);
    ν_d (C); θ (C); ρ (C); ζ (BAD).
  - Transitions: κ_{d,z} –σ→ κ_{d+1, z∧[σ=0^b]}; κ_{B,z} –♯→ λ_z.
  - λ_1 –t₀→ ν⁰_ok; λ_1 –a→ ν⁰_bad for a ≠ t₀; λ_0 –a→ ν⁰_ok.
  - ν⁰ –σ→ ν₁ → … → ν_B –♯→ θ –a′→ ρ –h,v→ ζ.
* **W_e (e ∈ E_h ⊔ E_v; 4β+4 components):**
  - W_e is the product of K with a finite monitor of e. Diff_j stores u_j. Ones keeps a flag.
    IncX_j stores u_j and the flag g_j. Top stores a. Each monitor resolves to a bit once
    u′_j (respectively a′) is read.
  - W_e copies K except the ρ –h,v→ ζ edges. It has (ρ,m) –h→ ω_e (C) when e ∈ E_h and m
    says that e holds, and –v→ in the same way for e ∈ E_v.

**Lemma 3.2 (realization).** L_I(F) = L and C(F,s) = S(s).

*Proof, row by row.* Since F is a union of DFAs, C(F,s) is the union of the colours of the
live components.
- (A): Q_j, K and all W_e are alive with colour I, and P is dead.
- (Q): only Q_{⌈i/b⌉} is alive, and its output is correct.
- (P): only P is alive.
- (K) without the final symbol: K and all W_e are alive with K's colour. The flag z handles
  the origin.
- A complete claim followed by h: K is in ζ (BAD), the W_e with e ∈ E_v are dead, and W_e
  with e ∈ E_h is alive (colour C) iff e holds. By (★h) the output is C or {BAD} exactly as
  specified. The case of v is the same. ∎

### 3.3 Rigidity and correctness

**Lemma 3.3 (fooling set).** Let R := Σ^{≤B} ∪ {π_c} ∪ {♯, 0^b?₁, (10^{b−1})?₁}. Then
|R| = k₀, and any two members of R are separated by z = ε or by a single symbol. Hence
min(F) ≥ k₀.

*Proof.*
- Members with different colours are separated by z = ε.
- Let w ≠ w′ ∈ Σ^{≤B}. If |w| = |w′|, use ?_i at a bit where they differ. If |w| < |w′|, use
  ?_{b|w′|}: the outputs are BAD and B_{w′[·]}.
- For π_c vs π_d, use the suffix c: the outputs are I and BAD.

Apply Fact 1.2. ∎

**Lemma 3.4 (correctness).** min(F) ≤ k₀ iff 𝒯 tiles the 2^n × 2^n square. In that case
min(F) = k₀.

*Proof.*

(⇐) Let t(u) := ϑ(cell u). F′_t has the states n_w (I), A_c (TILE), ⊥ (BAD), z₀ (B0) and
z₁ (B1). Its transitions are:
- n_w –σ→ n_{wσ};
- n_w –?_i→ z_{w[i]} or ⊥, according to the table;
- n_ε –π_c→ A_c;
- n_u –♯→ A_{t(u)};
- A_c –c→ n_ε;
- n_ε –h,v→ n_ε;
- everything else → ⊥.

F′_t is complete. It meets every non-free row; for the adjacency rows this uses the
compatibility of the tiling.

(⇒) Let F′ be a simulator with at most k₀ states, in single-output form. By Lemma 3.3 its
states are exactly the δ′(r), r ∈ R.
1. *Return to the root.* δ′(π_c c) = q₀. Otherwise ★ with ?₁ separates it from every n_w
   with |w| ≥ 1.
2. *The table.* δ′(u♯) = δ′(π_{t(u)}) defines t(u), and δ′(u♯t(u)) = q₀.
3. *Origin.* t(0^B) = t₀, since otherwise 0^B♯a would have colour I.
4. *Adjacency.* If Hadj(u,u′) and (t(u),t(u′)) ∉ R_h, then δ′(u♯t(u)u′♯t(u′)h) = δ′(h) has
   colour I, but BAD is required. The vertical case is the same.

So t is a tiling. ∎

### 3.4 Parameters

**Lemma 3.5.** F is an acyclic union of exactly 6β+6 DFAs. Hence it is TD with
|V₀| = 6β+6, and w ≤ a ≤ 6β+6. Moreover depth(F) = 4β+5, and

  log₂ D(F) ≤ 4n + 2 log₂|T| + log₂(n+8).

The size is n_F = O(β²(2^b+|T|)(2^b+|T|+bβ)), and F is computable in time poly(n_F).

*Proof.* There are 1 + B + 1 + 2(2β+2) components. The longest string is u♯au′♯a′h. D ≤ |L|,
and |L| is counted as in proof.md §3.4. ∎

**Lemma 3.6 (= Lemma 5: D is the tableau area).** If b ≥ 2, then
2^{2n} ≤ k₀ ≤ D(F) ≤ |T|(4n+30)·2^{2n}.

*Proof.* The lower bound is Lemma 3.3 together with Fact 1.3. For the upper bound, we bound
the number of distinct information states V_F(s) by the data that determines them, grouped by
the row of s.

* ε and (A), s = w: every component's state is a function of w. That gives
  ≤ |Σ^{≤B}| ≤ (4/3)·2^{2n} states.
* (Q) and (P): singletons. There are ≤ 3B + |T| + 5 of them.
* u♯ and u♯a: K is at λ_z or ν⁰_·, and every monitor state is a function of u (and of a).
  That gives ≤ 2^{2n}(1+|T|).
* u♯a w with |w| = i ∈ [1,B]: K is at ν_i, and the monitor states are as follows.
  - Diff_j and IncX_j/IncY_j with j ≤ i have resolved to one bit each, so 2 bits per
    position.
  - Diff_j with j > i stores u_j.
  - IncX_j with j > i stores (u_j, g_j). Here g_j depends only on u_{j+1},…,u_β, which are
    stored, because every block index j has a Diff_j monitor in E_h or E_v.
  - Ones_X and Ones_Y are 2 bits.
  - Top stores a.

  So V_F(s) is a function of (i, a, u_{i+1..B}, 2i bits, 2 bits). That gives
  ≤ 4|T|·2^{b(B−i)}·4^i ≤ 4|T|·2^{2n} for each i, because b ≥ 2. Summed over i, this is
  ≤ 4|T|B·2^{2n} ≤ 4|T|n·2^{2n}.
* u♯a u′♯: everything is resolved except Top, which stores a. That gives
  ≤ |T|·2^{2B+2} ≤ 4|T|·2^{2n}, since 2B = 4β ≤ 2n for b ≥ 2.
* u♯a u′♯ a′: at most 2^{2B+3} ≤ 8·2^{2n}.
* A complete claim followed by h or v: the state is ζ together with a set of ω_e's, so there
  are at most 2·2^{2β+2} ≤ 8·2^{2n}.

Summing, D ≤ 2^{2n}[4/3 + 1 + |T| + 4|T|n + 4|T| + 16] + 3n + |T| + 5 ≤ |T|(4n+30)·2^{2n}. ∎

*Check.* `dcount.py` computes D exactly by BFS over subsets, for ten instances with b ∈ {2,…,5}
and n up to 6. All lie within the bound, and log₂D − 2n stays between 2.5 and 5.4 (§9.3).
For b = 1 the proof gives only 4n. The measured values with b = 1 also stay close to 2n
(log₂D − 2n = 5.6, 6.6, 7.4, 7.9 for n = 1..4), but we claim nothing for b = 1.

---

## 4. Upper bounds

**Lemma 4.1 (recognition).** Let f be polynomial-time computable.
- Membership in 𝒲[f] and in 𝒜[f] is decidable in time poly(n)·(n+1)^{f(n)}.
- Membership in 𝒮[f] is decidable in time poly(n)·2^{f(n)}.
- Membership in ℋ[f], 𝒰[f] and 𝒟[f] is decidable in polynomial time.

*Proof.*
- 𝒮: the subset construction, stopped after 2^f + 1 sets.
- 𝒲: the subset construction, stopped at the first set of size > f.
- 𝒜: explore the reachable *run-count vectors* N_s ∈ ℕ^V, and stop at the first vector with
  sum > f. Such a vector, if reachable, is first reached from a vector with sum ≤ f, and there
  are ≤ (|V|+1)^f of those.
- ℋ, 𝒰, 𝒟: graph searches. ∎

(The refuter checked the run-count test against brute-force ambiguity on 3200 tests with 0
mismatches; see §9.)

**Proposition 4.2.**
(a) PFDM-DEC on 𝒮[f] is in NTIME(poly(n)·2^{2f(n)}).
(b) For 𝒦 ∈ {𝒲,𝒜,ℋ,𝒰,𝒟}, PFDM-DEC on 𝒦[f] is in NTIME(poly(n)(n+1)^{2f(n)}) ⊆
NTIME(2^{c₀ f(n) log n}).

*Proof.* Lemma 4.1, then Fact 1.3. Use D ≤ 2^f, respectively D ≤ (n+1)^f by Fact 1.4 (for 𝒟,
use |Y| ≤ n). ∎

---

## 5. Theorem 1 (classification, no growth condition)

### 5.1 The reduction R_{t,c}

Fix L ∈ NTIME(N^{t·g(N^t)}), its normal-form machine M with τ ≤ c_L N^{2t g(N^t)}, and an
integer c ≥ 1. On input x with |x| = N:

1. Let n₁ := ⌈log₂(2τ+N+2)⌉ ≤ 2t·g(N^t)·log₂N + log₂c_L + 3.
2. Let b := c·⌈log₂N⌉ and β := ⌈n₁/b⌉, so n := bβ ≥ n₁.
3. Build 𝒯_x by Lemma 2.1, F_x := F_{b,β}(𝒯_x) by Construction 3.1, and k := k₀.
4. Pad F_x by unreachable vertices (Fact 1.5) to size n′ := max(n_{F_x}, N^t).

By Lemmas 2.1 and 3.4, x ∈ L ⟺ min(F_x) ≤ k₀. Step 1 needs only ⌊g(N^t)⌋, which is computable
in poly(N^t) time.

*Parameters.* β ≤ n₁/(c log₂N) + 1 ≤ 2t·g(N^t)/c + 2 for N ≥ N_L.
- By Lemma 3.5, F_x is a union of 6β+6 ≤ 12t·g(N^t)/c + 18 DFAs.
- Its depth is 4β+5 ≤ 8t·g(N^t)/c + 13.
- *Size.* 2^b ≤ (2N)^c, |T_x| = O_L(N) and β ≤ poly(N), so
  n_{F_x} = O_L(β²·(2N)^{2c}·N) = N^{2c+O(1)}. The degree depends only on c and on the
  polynomial bounding g, not on L.

### 5.2 Proof of Theorem 1

**Membership.** By Proposition 4.2(b), PFDM-DEC on 𝒦[g] lies in NTIME(2^{c₀ g(n) log n}).
This class is contained in NTIME(2^{g(n^{c₀})·log n^{c₀}}) ⊆ 𝒩_{g·log}, because g is
nondecreasing.

**Hardness, g unbounded.** Let L ∈ 𝒩_{g·log}, that is, L ∈ NTIME(2^{g(N^t) log N^t}) =
NTIME(N^{t g(N^t)}) for some t. Use R_{t,c} with c := 48t. Then:
- the number of components is ≤ g(N^t)/4 + 18;
- the depth is ≤ g(N^t)/6 + 13.

Both are ≤ g(N^t) once g(N^t) ≥ 24. That holds for all N ≥ N′ because g is unbounded and
nondecreasing. Since n′ ≥ N^t, we have g(n′) ≥ g(N^t). So the padded instance lies in
𝒰[g] ∩ 𝒟[g] ⊆ 𝒦[g] for each of the five classes (Fact 1.4). For the finitely many
N < max(N_L, N′), output a fixed YES or NO instance in 𝒰[1] ∩ 𝒟[1]: the one-vertex filter with
k = 1, respectively k = 0. The map runs in polynomial time.

**Hardness, g bounded.** ⌊g⌋ is eventually a constant G ≥ 1, so 𝒩_{g·log} = NP. NP-hardness of
𝒦[1] for 𝒦 ∈ {𝒲,𝒜,ℋ,𝒰}, and of 𝒟[2], is the deterministic depth-2 tree F_G of
pfdm.tex Theorem `thm:np-classes` (graph colouring, from O'Kane–Shell 2017). Pad it to the
required size; this only raises g(n). Membership in NP is Proposition 4.2. (𝒟[1] is the
star / vertex-cover reduction, which is only sketched in pfdm.tex and given in full in open5
§3. We do not re-verify it, so for 𝒟 we state Theorem 1 for g ≥ 2 eventually.)

**Not in NP for unbounded g (unconditional).** Suppose PFDM-DEC on 𝒦[g] ∈ NTIME(n^κ). Take
any L ∈ NTIME(N^{g(N)}), so t = 1 and c = 48. By §5.1, x ↦ R_{1,48}(x) runs in time N^{e} and
produces instances of size ≤ N^{a₀}, where e and a₀ depend only on g (the constants c_L only
change N_L). Hence NTIME(N^{g(N)}) ⊆ NTIME(N^{max(e, a₀κ)}). Since g is unbounded,
(N+1)^{max(e,a₀κ)} = o(N^{⌊g(N)⌋}), and N^{⌊g(N)⌋} is time-constructible for large N
(compute ⌊g(N)⌋ in poly time, then count). This contradicts the hierarchy theorem. ∎

**Theorem 1(ii) (explicit trade-off, all g).** For every ε > 0, every L ∈ NTIME(N^{g(N)})
reduces in time N^{O(1/ε)} to PFDM-DEC on acyclic unions of at most εg(N) + 18 DFAs of depth
at most εg(N) + 13. Take t = 1 and c = ⌈12/ε⌉ in §5.1.

*Remark (why the number of components is not the "true" parameter).* The product
components × log n_F ≈ (12g/c)·(2c log N) = 24·g·log N does not depend on c. The invariant
quantity is (parameter)·log n, which is what log D measures. This is why Theorem 1 needs no
growth condition: padding multiplies the natural scale log n, while the parameter bound only
needs g(n′) ≥ g(N^t). For 𝒮, in contrast, the bound log D ≥ 2n is intrinsic (Lemma 3.6), so
Theorem 2 needs constant-factor expansion of m.

### 5.3 Corollaries

**Corollary 1.3 (polylog; answers the first half of open question 4).** For rational c > 0,
PFDM-DEC on 𝒦[log^c n] is NTIME(2^{O(log^{c+1} n)})-complete, for 𝒦 ∈ {𝒲,𝒜,ℋ,𝒰,𝒟}. This
holds unconditionally:
- *Not in NP*, for every c > 0. Theorem 6.8 of pfdm.tex had this only for c > c₀.
- *Not NEXP-hard*, by the hierarchy theorem.
- *Strict hierarchy*: for c < c′ there is no reduction from the c′-problem to the c-problem.
- *In PSPACE iff NTIME(2^{O(log^{c+1} n)}) ⊆ PSPACE.* This is an immediate restatement of
  completeness, since PSPACE is closed under ≤_p. It is equivalent to a standard open
  problem; it is not progress on the second half of question 4.

---

## 6. Theorem 2 (information states)

**Theorem 2.** Let m be nondecreasing and polynomial-time computable with
log₂n ≤ m ≤ n^{O(1)}, and expanding (for instance, m/log n nondecreasing). Then PFDM-DEC on
𝒮[m] is 𝒩_m-complete. It is in NP iff m = O(log n). The hard instances are acyclic unions of
DFAs with 5 colours.

*Proof.*

*Membership.* Proposition 4.2(a) and Lemma 1.1(c).

*Hardness.* Let L ∈ NTIME(2^{m(N^t)}). Use §5.1 with t(N) = 2^{m(N^t)} and b = 2 (constant).
Then n ≤ n₁ + 1 ≤ 2m(N^t) + O_L(1) and |T_x| ≤ c_M(N+3). By Lemma 3.6,

  log₂D(F_x) ≤ 2n + log₂|T_x| + log₂(4n+30) ≤ 4m(N^t) + log₂N + log₂(8m(N^t)+40) + O_L(1) ≤ 6m(N^t)

for N ≥ N_L, using log₂N ≤ m(N^t) and log₂(8m+40) ≤ m/2 for m ≥ 16. Pad (Fact 1.5) to n′ = N^{t s^3}. Then m(n′) ≥ 8m(N^t) ≥ log₂D(F_x), so
the padded instance lies in 𝒮[m]. Small N get fixed instances. The first version used b = 1
and the constant 12.

*In NP iff m = O(log n), assuming m(n)/log n is nondecreasing.*
- If m ≤ C log n, then D ≤ n^C and the problem is in NP by Proposition 4.2(a).
- Otherwise m/log n → ∞. Let L ∈ NTIME(2^{m(N)}), the case t = 1. The reduction above, padded
  to N^{s^3}, has running time and output size N^{a₀}, with a₀ independent of L (the constants
  of L only affect N_L). If 𝒮[m] ∈ NTIME(n^κ), then NTIME(2^{m(N)}) ⊆ NTIME(N^{a₀κ}). This
  contradicts the hierarchy theorem, because (N+1)^{a₀κ} = o(2^{m(N)}) when m/log N → ∞, and
  2^{m(N)} is time-constructible since m is polynomial-time computable. ∎

Non-expanding m (artificial staircase functions with long flat stretches) are not covered.
For them only the two-sided bounds remain: 𝒮[m] ∈ NTIME(poly·2^{2m}), and 𝒮[6m] is
NTIME(2^m)-hard.

---

## 7. Theorem 3 (two observations)

**Bin_sep.** Let G be a union of r DFAs G₁,…,G_r over Y = {y₀,…,y_{m−2}}, with m = |Y|+1. Let
Bin_sep(G) be the binarization `con:bin` of pfdm.tex (Construction 5.x, Theorem `thm:B`) applied
to each component separately, each with its own copies X_i, X′_i. The paper notes that this
changes neither the language nor any output, so the identity of `thm:B` holds:

  min(Bin_sep(G)) = (|Y|+1)·min(G) + 1.

**Lemma 7.1 (Bin_sep preserves the parameters).** Bin_sep(G) is a union of exactly r DFAs over
{a,b}, with the colours of G. Hence w, a and |V₀| are all ≤ r. Further,

  D(Bin_sep G) ≤ (2|Y|+4)·D(G),

and n(Bin_sep G) ≥ n(G).

*Proof.*
- *Determinism.* In component i the transitions are (B1) a: [v,ι,j] → [v,ι,j+1];
  (B2) a: [v,ι,m−1] → X_i → X′_i; (B3) b: [v,ι,j] → [δ_i(v,y_j),0,0]; and (B4)
  b: [v,0,m−1] → [v,1,0]. Each (vertex, letter) pair has at most one successor, and there is
  one initial vertex [init_i,0,0]. So each component is a DFA, and the components are
  disjoint.
- *Information states.* By pfdm.tex Lemma `lem:bin-reach`, every reachable information state is
  {[v,ι,j] : v ∈ S}, {X_i : i alive in S} or {X′_i : i alive in S}, for some information state
  S of G, some ι ∈ {0,1} and some j < m. That gives ≤ (2m+2)·D(G).
- *Size.* Bin_sep(G) has 2m|V| + 2r vertices, which is ≥ |V| + |Y|, and its (B3) transitions
  number 2|τ| ≥ |τ|. Also k′ = (|Y|+1)k + 1. ∎

**Proof of Theorem 3.** Compose the reductions of §§5–6 with x ↦ (Bin_sep(F_x), (|Y|+1)k₀+1),
then pad.
- 𝒲, 𝒜, ℋ, 𝒰: the number of DFAs is unchanged, and g(n(Bin)) ≥ g(n(F)).
- 𝒮: log D increases by at most log₂(2|Y|+4). Here |Y| = 2^b + 2|T| + 2n + 3 = O_L(N + m), so
  this term is ≤ m(N^t) + O_L(1). Hence log D ≤ 7m(N^t) for large N, and padding by s³
  (factor 8) still suffices.
- The bounded-g NP-hardness also transfers, since Bin_sep(F_G) is deterministic.
- The vertex colours remain the 5 colours of F_x (γ₀ := BAD, γ₁ := TILE).

𝒟 is *not* covered: Bin multiplies the depth by about |Y|+1. Over {a,b}, depth bounds behave
like bounds on log D. ∎

---

## 8. Theorem 4 (fine-grained, unconditional)

The upper bound is Fact 1.3. It is a *nondeterministic* bound. The practical
determinize-then-SAT pipeline is deterministic, and nothing here bounds it.

(a) Suppose some algorithm runs in time p(n)·D^ε with ε < 1/8. Let m := ⌈log₂²N⌉, and take
L ∈ NTIME(2^m) ∖ NTIME(2^{m/2}). Apply §6 without padding, with b = 2. Then n_F ≤ N^{e_L} and
log₂D ≤ 4m + O_L(log N), so L would be decided in time
poly(N) + 2^{4εm + O(log N)} = o(2^{m/2}), because 4ε < 1/2. This is a contradiction.

(b) and (c) are unchanged from proof.md §5.5, with b = ⌈log₂N⌉ (c = 1):
- w ≤ 12g + 18 and log₂n_F ≤ 2log₂N + O(log log N) give the exponent
  (24/50 + o(1))·log²N < (1/2)·log²N;
- depth ≤ 8g + 13 gives 16/34 < 1/2. ∎

The gap between the exponent 1/8 and the upper bound 2 is a factor of 16. Two sources of loss
are visible: the one-tape squaring τ = O(t²), and the factor 2 between D and the grid side.
A multi-track tiling of multitape machines would plausibly give 1/4, but this is not claimed.

---

## 9. Computational evidence

All code is my own or the refuters' own, written from scratch in Python 3 with python-sat
(CaDiCaL 1.5.3). Run each command from the track folder.

### 9.1 Realization, fooling set, min ⟺ tiling (from the first version, still valid)

* `python3 check_realization.py 1`: 12 instances, (b,β) ∈ {(1,1),(2,1),(1,2),(3,1),(2,2)}.
  L_I(F) = L and C(F,s) = S(s) exactly; components = width = 6β+6; depth = 4β+5.
* `python3 test_min.py 3 60 1 1 fixed` gives {'yes': 35, 'no': 25}.
  `test_min.py 4 12 2 1 fixed` gives {'yes': 7, 'no': 5}.
  `test_min.py 5 12 1 2 fixed` gives {'yes': 4, 'no': 8}.
  `test_curated.py 2 1` and `test_curated.py 1 2` give "all agree". In every case
  min ≤ k₀ ⟺ tiling.
* **New:** `python3 test_min.py 11 8 3 1 fixed` (block length 3, alphabet of 8 symbols, 8×8
  grid, k₀ = 77 to 78) gives `{'yes': 5, 'no': 3}`, with the fooling set verified each time and
  min ≤ k₀ iff tiling in all trials (`out_min_b3_beta1.txt`, 30 to 70 s per trial). This is the
  large-block regime that Theorem 1 uses.
* `python3 ntm2tiling.py` gives "all 30 cases agree" (`ntm2tiling.out`).
* Refuters' independent checks, in folders `refute1`–`refute3`:
  - `refute1/rf.py`: 40 + 8 instances agree.
  - `refute2/ntm_tiling_rand.py`: about 200 random NTMs with "disagreements 0". With a grid
    below the bound of Lemma 2.1 there are 3 disagreements, which shows the bound is needed.
  - `refute2/events_check.py`: an exhaustive check of (★h)/(★v) for b ≤ 3, with "violations 0".
  - `refute2/amb_check.py`: "tests 3200 mismatches 0".
  - `refute3/spec_min.py`: 30 + 8 + 6 instances agree.

### 9.2 Bin_sep preserves the parameters and the identity (new)

`python3 bincheck.py 1 60` and `python3 bincheck.py 2 60` (`bincheck_1.out`, `bincheck_2.out`)
use random acyclic unions of 1 to 3 DFAs over 2 or 3 letters with 3 colours. For each one the
script:
- computes min(G) by SAT;
- builds Bin_sep(G) with its own code;
- checks that it is a union of r DFAs with width ≤ r, ambiguity ≤ r (by counting runs on every
  string) and D(Bin) ≤ (2|Y|+4)D(G);
- when the predicted value (|Y|+1)min(G)+1 is ≤ 8, verifies by SAT that the value is achievable
  and that one state fewer is impossible.

Output: `all trials agree: {'ok': 31, 'skipped_sat': 29}` in each of the two runs. That is 62
exact identity checks, plus 120 structural checks.

`python3 binblock.py` (`binblock.out`) applies Bin_sep to the block filter itself, with
(b,β) ∈ {(1,1),(2,1),(1,2),(3,1)}. The components are 12/12/18/12 = 6β+6 before and after, the
width is likewise unchanged, D(Bin) ≤ (2|Y|+4)D(F), and n(Bin) ≥ n(F). For example:
`b=1 beta=2: comps F=18 Bin=18; width F=18 Bin=18; D F=1521 Bin=42858 <= 45630`.

### 9.3 Lemma 3.6 (D is the area) (new)

`python3 dcount.py 1` (`dcount.out`) computes D exactly by BFS over subsets:

```
b=2 beta=1 n=2 |T|=2: D=449    log2D-2n=4.811  bound=1216
b=2 beta=1 n=2 |T|=4: D=675    log2D-2n=5.399  bound=2432
b=3 beta=1 n=3 |T|=2: D=657    log2D-2n=3.360  bound=5376
b=3 beta=1 n=3 |T|=5: D=1248   log2D-2n=4.285  bound=13440
b=4 beta=1 n=4 |T|=2: D=1486   log2D-2n=2.537  bound=23552
b=2 beta=2 n=4 |T|=2: D=5902   log2D-2n=4.527  bound=23552
b=2 beta=2 n=4 |T|=3: D=8262   log2D-2n=5.012  bound=35328
b=3 beta=2 n=6 |T|=2: D=25818  log2D-2n=2.656  bound=442368
b=2 beta=3 n=6 |T|=2: D=73910  log2D-2n=4.173  bound=442368
b=5 beta=1 n=5 |T|=3: D=6098   log2D-2n=2.574  bound=153600
all within bounds
```

(Each line also checks k₀ ≤ D.) `python3 dcount_b1.py` (`dcount_b1.out`) gives the b = 1
contrast reported in §3.4.

### 9.4 Lean 4 (new)

Run `lake env lean <path>/lean/Audit.lean` from `lean`,
with the toolchain `tc/lean-4.38.0-rc2-linux/bin` on PATH. The file `lean/BlockInc.lean` builds
with no errors, no warnings and no `sorry`. The output is in `lean/audit.out`:

```
'BlockInc.inc_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'BlockInc.not_hadj_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'BlockInc.incOK_iff_digits' depends on axioms: [propext, Classical.choice, Quot.sound]
'BlockInc.val_inj' depends on axioms: [propext, Classical.choice, Quot.sound]
```

Formalized statements, for base q ≥ 2 and little-endian digit lists with all digits < q:

- `inc_iff`: val z′ = val z + [c] ⟺ ¬(c ∧ allMax z) ∧ incOK c z z′. This is the
  block-increment criterion with carry. incOK is the digitwise test.
- `incOK_iff_digits`: incOK c z z′ ⟺ |z| = |z′| and, for all j,
  z′_j = (z_j + [c ∧ ∀ i < j, z_i = q−1]) mod q. These are exactly the events IncX_j.
- `val_inj`: on equal-length digit lists, the value is injective.
- `not_hadj_iff`: ¬Hadj ⟺ y′ ≠ y ∨ allMax x ∨ ¬incOK true x x′. This is (★h) without Top;
  (★v) is symmetric.

*Not formalized:* the filter itself, Lemmas 3.2–3.6, Lemma 2.1, and all complexity theory.

---

## 10. Prior work and searches

- **arXiv API (Dec 2026).** The query `all:combinatorial AND all:filter AND all:minimization`
  returned 25 results. The relevant ones are:
  - Zhang–Shell, cover filters (2002.07153);
  - Zhang–Shell, efficiently minimizable classes (2209.04567);
  - Zhang–Shell, the ICRA nondeterminism paper (2107.07111);
  - Rahmani–O'Kane, constraints (2011.03471);
  - Zhang–Shell, *A fixed-parameter tractable algorithm for combinatorial filter reduction*
    (2309.06664), which parametrizes *deterministic* filter reduction, not nondeterminism;
  - Zhang–Shell, *Nondeterminism subject to output commitment* (2204.00184; ZS22b, SSO);
  - Saberifar et al., improper filter reduction (1703.00812).

  None classifies the complexity of nondeterministic-input minimization by any measure of
  nondeterminism. Phrase queries on "limited nondeterminism" and "measures of nondeterminism"
  returned empty pages (rate-limited). Semantic Scholar returned 429 and dblp was bot-walled.
- **Background, cited from knowledge.**
  - Scaled succinct/tiling hardness: Lewis 1978; Fürer 1984; Papadimitriou–Yannakakis 1986;
    Balcázar–Lozano–Torán 1992; van Emde Boas 1997.
  - Nondeterministic hierarchy: Seiferas–Fischer–Meyer 1978; Žák 1983.
  - Limited nondeterminism: Kintala–Fischer 1980; Díaz–Torán 1990; Goldsmith–Levy–Mundhenk
    1996. These classes bound the *number of guessed bits* of a polynomial-time machine. Ours
    are time classes 2^{Θ(g log n)}, a different axis.
  - Measures of nondeterminism in finite automata (ambiguity, tree width, branching):
    Goldstine–Kintala–Wotschke 1990; Hromkovič et al. 2002; Palioudakis–Salomaa–Akl 2012.
    These study descriptional complexity, not the complexity of minimal-DFA simulation.

  I know of no statement of Theorems 1–4 or of Lemma 3.6.
- **The binarization** is the paper's own (`thm:B`). What is new here is only that it
  preserves the number of DFAs, the width, the ambiguity and log D (Lemma 7.1).

---

## 11. Hostile self-review

1. **Theorem 1 for slowly growing g.** Is the choice c = 48t legitimate when t depends on L?
   Yes. Completeness needs, for each L, *some* polynomial-time reduction, and c is a constant
   for each fixed L. The "not in NP" argument needs a reduction degree independent of L. It
   uses only t = 1 (L ∈ NTIME(N^{g(N)}), which suffices to leave NP), and then c = 48 is
   fixed.
2. **Size with b = c log N.** The block alphabet has size 2^b ≤ (2N)^c. The Q_j components
   have (B+1)2^b + B + 3 vertices; the W_e monitors have ≤ (3B+9)(2^{b+1}+|T|+4) + 1 vertices;
   and |τ| ≤ |V||Y| with |Y| = 2^b + 2|T| + 2n + 3. Everything is polynomial for constant c.
   The test with b = 3, β = 1 (8 block symbols) confirms the large-block regime on small grids.
3. **β = 1.** With large b the hard instances often have β = 1, that is B = 2, one x-block and
   one y-block. Construction 3.1 and the event logic apply unchanged. This is tested
   (b ∈ {2,3}, β = 1), and the Lean lemma covers lists of length 1.
4. **Bounded g and 𝒟.** NP-hardness of 𝒟[1] relies on the paper's depth-1 star, which pfdm.tex
   only sketches. I therefore restrict the 𝒟 statement to g ≥ 2 eventually. The depth-2 tree
   F_G is fully proved in pfdm.tex.
5. **Time-constructibility in the "not in NP" argument.** h(N) = N^{⌊g(N)⌋}. Computing ⌊g(N)⌋
   takes poly(N) time, and then the count takes time O(h). Since g is unbounded,
   h ≥ poly eventually, so h is time-constructible on all but finitely many N, which is
   harmless. The condition f(N+1) = o(h(N)) holds for a fixed polynomial f.
6. **Theorem 2 constant.** log₂D ≤ 4m + log₂N + log₂(8m+40) + O_L(1) ≤ 6m, with m = m(N^t) ≥ log₂N.
   Padding by s³ gives the factor 8 ≥ 6. The O_L(1) terms are absorbed for N ≥ N_L. A first
   draft asserted the factor 5, which can fail when m = Θ(log n); the fix is the factor 6
   with padding by s³.
7. **Bin and padding order.** Pad *after* Bin. Padding vertices are unreachable and are added
   inside one DFA component.
8. **Lemma 3.6 uses the specific monitors.** It counts the monitors of Construction 3.1 as
   implemented. A different monitor implementation (for example, one storing more history)
   could have more information states. The count is verified against the implementation on
   ten instances.
9. **What is not claimed.**
   - unary k;
   - SSO or intersection semantics;
   - 𝒟 over {a,b};
   - non-expanding m for 𝒮;
   - optimal constants in Theorem 4;
   - any statement about deterministic algorithms (that would need assumptions such as NETH);
   - PSPACE membership, which is equivalent to open NTIME-versus-PSPACE questions.

---

## 12. Honest significance

*For automata and complexity theory.* This is the first exact classification of
minimal-DFA output simulation of NFAs (union semantics, output relations) under every standard
measure of nondeterminism: width, ambiguity, number of initial states, number of DFAs and
depth. Each bound g gives exactly the class 𝒩_{g·log n}, and the problem lies in NP exactly
when g is bounded, unconditionally. The lesson is that every one of these measures acts like
log D / log n, the number of simultaneous hypotheses. The technique, scaled succinct tilings,
is standard. The contribution is the tight parameter accounting and the alphabet-growth trick
that removes every growth condition.

*For the robotics filter community.* The number of information states D (the derived
I-space) governs worst-case exact minimization:
- it is in nondeterministic time D²;
- nothing nondeterministic runs in time D^{1/8};
- bounding the number of simultaneous hypotheses (localization hypotheses, DFAs in a union) by
  g gives exactly n^{Θ(g)} nondeterministic time.

All of this holds already with two sensor symbols. These are worst-case statements about
artificial tiling instances. They are not evidence about practical solvers, and they come with
no robot model.
