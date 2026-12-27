# fm(df → smo) of Zhang–Shell (WAFR 2022) under the literal reading R2

> **Supports:** robotics paper Obs 3.1, Lemma 3.2, Thm 3.3.
>
> **Read the paper first;** this is the working report behind it, written during the research rounds
> (see [`docs/PROCESS.md`](../../docs/PROCESS.md)). The `refute*/` subfolders hold the checking agents' reports.
>
> **Internal labels used below:** Lemma S = Lemma 3.2; result P = Thm 3.3.
>
> **Quick check** (from the repository root): `(cd supplement/wafr22-smo-literal && python3 -B v2/r2red.py 1 60)`
>
> `pfdm.tex` is the project's earlier report, which is not included; its labels map to the theory paper as in [`../INDEX.md`](../INDEX.md#labels-of-the-earlier-report-pfdmtex).

*Original title of the working report:* Track "semantics" — final write-up (deepened)

All files are in `supplement/wafr22-smo-literal`; new material is in `v2/` and `lean/`.


## 0. What this track establishes, and how strongly

| # | Statement | Status |
|---|---|---|
| **P** | *New.* Nondeterministic minimization of a **deterministic** filter, fm(df→smo) of Zhang–Shell (WAFR 2022, "ZS22b"), under the **literal** output-simulation definition of ZS22b (Def. 3: C(F',s) ⊆ C(F,s) for *every* string s, which forces L(F') = L(F)) is **PSPACE-complete**. It is hard already when the YES-minimum is \|V(F)\|−2, so deciding whether two states can be saved is PSPACE-hard. | proved; key lemma machine-checked in Lean; reduction checked exhaustively on 360 random instances |
| P′ | The same reduction **fails** under the relaxed reading R1 (compatibility only for s ∈ L(F), which is the convention of `pfdm.tex` and O'Kane–Shell). All 21 NO instances among 60 collapse, and min ≤ k there. Under R1 the problem is NP-hard, in PSPACE, and \|V\|^{1−ε}-inapproximable (Prop. 10). PSPACE-hardness under R1 remains **open**; §2.4 records an identified structural obstacle. | proved / open, honestly separated |
| G | A grid family of deterministic, vertex-single-output filters G_n, with 3n²+1 vertices. Its nondeterministic minimum is ≤ 4n under R1 (≤ 4n+1 under R2), and the minimizer can be SSO. Its deterministic minimum is exactly n²+2n. | proved; verified n=2..5 |
| 1 | SSO PFDM-DEC with binary k is NEXP-complete, already for vertex-single-output SSO unions of N+1 partial DFAs, with an exact gap. | proved (survived 3 refuters); see the overlap note in §9′ |
| 2 | (a) Intersection semantics is NEXP-complete. (b) 2 colours (Lemma 6); with 2 colours and 2 observations, conditional on the paper's Thm. B. (c) Minimal separating DFA for disjoint NFA languages is NEXP-complete. (d) It is in PSPACE iff PSPACE = NEXP. | proved |
| 7/8 | Fibre characterization of intersection-semantics simulators; existence of a simulator is in P for O(1) colours and PSPACE-complete in general. The refuted corollary "compatible iff the union is consistent" is **withdrawn** and replaced by a correct one-way statement. | corrected |
| 9/10 | Prop. 9: PSPACE-complete at k=1 for nondeterministic input (immediate from Prop. k1). Prop. 10: a direct transfer of the O'Kane–Shell / Saberifar et al. bound to nondeterministic minimizers of deterministic input. | proved; presented as remarks |

**The two readings of "output simulates".** ZS22b Def. 3 states: F' output simulates F if (1) L(F) ⊆ L(F') and (2) C(F',s) ⊆ C(F,s).
* **R2 (literal reading).** The quantifier in (2) ranges over every string. For s ∉ L(F) we have C(F,s) = ∅. Every vertex has a non-empty colour set (ZS22b Def. 1), so (2) then forces s ∉ L(F'). Hence R2 means L(F') = L(F) plus pointwise compatibility.
* **R1 (relaxed reading).** (2) is required only for s ∈ L(F). This is the convention of `pfdm.tex` and of O'Kane–Shell / Saberifar et al.

ZS22b's Theorem 2 claims PSPACE-completeness of fm(df→smo) and fm(df→sso). Its Lemma 9, however, only proves that *checking a given candidate* is PSPACE-hard (`lit/zs22b.txt`, a local text copy of arXiv:2204.00184 that is not committed, Lemma 9; `pfdm.tex` sec:open makes the same observation). Theorem P gives a correct proof for smo under the literal reading R2. The sso case is still open under both readings, and smo is still open under R1.

## 1. Saturation: nondeterministic simulators of deterministic filters are families of sets

Let F = (Q, q_0, Y, δ, C, c) be deterministic, with δ partial and c(q) ≠ ∅. Let F' be any filter that output simulates F. For a vertex u of F', put
Q(u) = {δ(s) : s ∈ L(F), u ∈ V_{F'}(s)}.

**Lemma S (saturation).** Let 𝒰 be a finite family of subsets of Q. Define the NFA-filter N_𝒰 as follows:
* its vertices are the members of 𝒰;
* its initial vertices are the members containing q_0;
* the output of U is any colour in ∩_{q∈U} c(q);
* it has an edge U --a--> W iff U·a ⊆ W and U·a ≠ ∅, where U·a := {δ(q,a) : q ∈ U, δ(q,a) defined}. Under R2 we additionally require that δ(q,a) be defined for every q ∈ U.

Then:
(i) If F' simulates F (R1, resp. R2), then 𝒰 = {Q(u)} is colour-consistent and N_𝒰 simulates F (R1, resp. R2). Moreover |𝒰| ≤ |V(F')|.
(ii) If 𝒰 is colour-consistent and N_𝒰 survives on L(F), meaning V_{N}(s) ≠ ∅ for all s ∈ L(F), then N_𝒰 simulates F.
Hence min_nd(F) is the least size of a colour-consistent family whose saturated NFA survives on L(F).

*Proof.* (ii) By induction on s, if U ∈ V_N(s) then δ(s) is defined and lies in U. The base is the initial members. For the step, take U --a--> W with δ(s) ∈ U; then δ(sa) ∈ U·a ⊆ W. So the output of U lies in c(δ(s)) = C(F,s), which is compatibility. Under R2 every edge out of U needs δ(q,a) defined for all q ∈ U, in particular for q = δ(s). So L(N) ⊆ L(F).
(i) c'(u) ⊆ ∩_{q∈Q(u)} c(q), so Q(u) is consistent. Every edge u --a--> w of F' satisfies Q(u)·a ⊆ Q(w), and under R2 also the all-defined condition. So N_𝒰 has at least the edges of F' (after identifying vertices with equal Q-sets), its language contains L(F') ⊇ L(F), and (ii) applies. ∎

Deterministic simulators correspond to *closed* families: every U with U·a ≠ ∅ has U·a inside a single member. The code `v2/ndgap.py` and `v2/ndgap2.py` computes both minima exactly from this characterization.

## 2. Theorem P: fm(df→smo) is PSPACE-complete under the literal definition

**Source problem (UNION-UNIV).** Given partial DFAs D_1, …, D_m over Σ, each with initial state init_i, write L(D_i) = {w : δ_i(init_i, w) is defined}. Is ∪_i L(D_i) = Σ*?

**Lemma U.** UNION-UNIV is PSPACE-complete.
*Proof.* Membership: guess a string letter by letter, keeping the tuple of current states (NPSPACE = PSPACE). Hardness is from DFA intersection non-emptiness (Kozen 1977). Let B_1, …, B_m be complete DFAs over Γ with final sets. Let Σ = Γ ∪ {$}, and let D_i be B_i plus a new state u_i with self-loops on all of Σ. From each non-final state of B_i the symbol $ leads to u_i; from each final state $ is undefined. Then L(D_i) = Γ* ∪ {w$v : w ∉ L(B_i), v ∈ Σ*}. So ∪L(D_i) = Σ* iff every w ∈ Γ* is rejected by some B_i, i.e. iff ∩L(B_i) = ∅. ∎

**Construction.** Let S_i be the state set of D_i. The deterministic filter F = F(D_1..D_m) has the following parts.
* **States:** q_0, z_0, z_*, and r_{i,p} for i ≤ m, p ∈ S_i.
* **Observations:** Σ, #, and ν_{i,p} for each (i,p).
* **Transitions:**
  * q_0 --#--> z_0;
  * q_0 --ν_{i,p}--> r_{i,p};
  * z_0 --a--> z_* and z_* --a--> z_* for every a ∈ Σ;
  * r_{i,p} --a--> r_{i,δ_i(p,a)} whenever δ_i(p,a) is defined.
* **Colours** (one colour ρ_0 and one colour ρ_{i,p} per pair):
  * c(q_0) = {ρ_0};
  * c(r_{i,p}) = {ρ_{i,p}};
  * c(z_*) = {ρ_{i,p} : all i,p};
  * c(z_0) = {ρ_{i,init_i} : i ≤ m}.

Set **k := 1 + Σ_i |S_i|**, the number of *rigid* states q_0 and r_{i,p}. Note that |V(F)| = k + 2. The construction is polynomial.

**Theorem P.** Under R2, F has a (nondeterministic) output simulator with ≤ k vertices iff ∪L(D_i) = Σ*. Every simulator has ≥ k vertices. Hence fm(df→smo) under the literal Def. 3 is PSPACE-complete. Hardness holds already for the question "min ≤ |V(F)| − 2", for deterministic input with |C| colours, and with a polynomial alphabet.

*Membership.* If k ≥ |V(F)|, F itself is a simulator. Otherwise, guess F' with k < |V(F)| vertices. Then check L(F) ⊆ L(F') in PSPACE (DFA-into-NFA inclusion), and check L(F') ⊆ L(F) plus compatibility in polynomial time on the product F × F'.

*Lower bound (≥ k), for any F'.* Every rigid state r is reached by an F-string (ε for q_0; ν_{i,p} for r_{i,p}). That string is in L(F') and reaches some vertex u. So r ∈ Q(u), and then c'(u) ⊆ c(r). Rigid colour sets are pairwise disjoint singletons and c'(u) ≠ ∅, so each vertex has at most one rigid state in its Q-set (Lean: `rigid_unique`). Hence |V(F')| ≥ k.

*Exactly k vertices ⇒ rigid labelling.* If |V(F')| = k, the injection rigid ↦ vertex is a bijection (Lean: `rigid_exists`). So every vertex u carries exactly one rigid state ρ(u) ∈ Q(u).

*NO ⇒ min > k.* Suppose F' simulates F under R2 with ≤ k, hence exactly k, vertices, and w ∉ ∪L(D_i). Since #w ∈ L(F) ⊆ L(F'), there is a path v_0 --#--> v_1 --w--> v'' in F'.
* **Step lemma** (Lean: `step`). If u --a--> u' in F' and q ∈ Q(u), then δ(q,a) is defined and lies in Q(u'). Indeed, take s with δ(s)=q and u ∈ V'(s). Then sa ∈ L(F') ⊆ L(F) (this is where R2 is used), and u' ∈ V'(sa).
* Hence z_0 = δ(q_0,#) ∈ Q(v_1). Since c'(v_1) ⊆ c(z_0) ∩ c(ρ(v_1)) ≠ ∅, we get ρ(v_1) = r_{i,init_i} for some i.
* The non-q_0 rigid states only step to rigid states. By the **track lemma** (Lean: `track`, the step lemma iterated along the path), δ_i(init_i, w) is defined, i.e. w ∈ L(D_i). This is a contradiction.

*YES ⇒ min ≤ k.* Take the family I = {q_0} and T_{i,p} = {r_{i,p}, z_*} ∪ ({z_0} if p = init_i). Consistency holds: ρ_{i,p} lies in every colour set of T_{i,p}. In the saturated R2-NFA:
* I --#--> T_{i,init_i} for all i, since I·# = {z_0};
* I --ν_{i,p}--> T_{i,p};
* T_{i,p} --a--> T_{i,δ_i(p,a)} exactly when δ_i(p,a) is defined. All of z_0, z_*, r_{i,p} must be defined on a, and the image {z_*, r_{i,δ_i(p,a)}} lies only in T_{i,δ_i(p,a)}.

So V_N(ν_{i,p}w) = {T_{i,δ_i(p,w)}}, and V_N(#w) = {T_{i,δ_i(init_i,w)} : w ∈ L(D_i)}, which is non-empty for all w by universality. Lemma S(ii) applies. Its vertices are single-output. ∎

### 2.1 Evidence (own code, from scratch)
* `python3 v2/r2red.py SEED REPS` builds F from random partial DFAs (m ≤ 3, ≤ 2 states each, |Σ| = 2). It decides min ≤ k and min ≤ k−1 *exhaustively over all families* of colour-consistent subsets, which is exact by Lemma S, and compares with brute-force UNION-UNIV.
  * Seed 1: `instances 60 universal 39 agree 60`.
  * Seed 2: `150 / 96 / 150`.
  * Seed 3: `150 / 107 / 150`.
  * Total: 360/360 agree, and min ≥ k in every case. Files: `v2/r2_s2.txt`, `v2/r2_s3.txt`; the seed-1 output is reproduced by the command.
* **R1 contrast:** `python3 v2/r2red_r1.py 1 60` gives `(universal, R1 min<=k): {(True, True): 39, (False, True): 21}` (`v2/r1_same.txt`). Under R1 every NO instance also has a k-vertex simulator, so the reduction genuinely needs the literal definition.
* **Lean** (`lean/RigidTrack.lean`, 150 lines, on top of the repository formalization `lean/Pfdm/Filter.lean`). It proves `rigid_unique`, `rigid_exists` (the pigeonhole), `step` and `track`, for an arbitrary filter F' : `Pfdm.Filter V Y C` and an arbitrary deterministic partial specification. It has no `sorry`. Check with
  `cd lean && lake env lean ../supplement/wafr22-smo-literal/lean/RigidTrack.lean`
  Output (`lean/lean_output.txt`): `rigid_exists` depends on [propext, Classical.choice, Quot.sound]; `track` depends on [propext, Quot.sound].
  *Not formalized:* the specific construction F and Lemma U.

### 2.2 Grid separation (Prop. G)
G_n is deterministic and vertex-single-output:
* q_0 --z_{ij}--> cell (i,j), for i,j < n;
* (i,j) --t_1--> ℓ¹_{ij}, coloured α_i;
* (i,j) --t_2--> ℓ²_{ij}, coloured β_j;
* q_0 and the cells have colour μ.

**Prop. G.** min_det(G_n) = n²+2n under both readings. min_nd(G_n) ≤ 4n under R1 and ≤ 4n+1 under R2, attained by an SSO, vertex-single-output simulator.

*Proof.* Lower bound for deterministic simulators: the n²+2n strings z_{ij}, z_{i0}t_1 and z_{0j}t_2 are pairwise incompatible.
* Two cells in different rows clash on t_1, and two cells in different columns clash on t_2.
* Leaf states are separated from each other and from cell states by colour.

Upper bound for deterministic simulators: singletons per cell (q_0 merged into cell (0,0)) plus the 2n leaf classes. Under R1 this cover is closed.

Nondeterministic simulator: the rows R_i = {(i,·)} and columns C_j = {(·,j)} as vertices, with q_0 added to R_0 under R1 or kept separate under R2, plus the leaf classes L¹_i and L²_j. The run set of z_{ij} is {R_i, C_j}. R_i is t_1-live and C_j is t_2-live; R_i is t_2-dead and C_j is t_1-dead. All reached vertices agree in colour, so the simulator is SSO.

`python3 v2/grid.py n` for n=2..5 (`v2/grid_out.txt`): both families are valid, the fooling set has size n²+2n and is pairwise incompatible, and the deterministic cover is valid. For example n=5: 20 vs 35.

Exponential separations already follow from the companion track `statecx`: a small SSO filter G simulates its own determinization. Prop. G is included only as the simplest explicit *deterministic-input* separation, and because it explains why min_nd is a genuinely different quantity.

### 2.3 Small instances show no R1 gap
Exhaustive comparison of min_det and min_nd under R1 found **no gap** on any random deterministic filter with ≤ 6 states:
* `v2/ndgap.py`: 1,200 instances;
* `v2/ndgap2.py` (5 runs);
* `v2/ndgap3.py`: 19,995 instances with all states reachable and many don't-cares (files `v2/j*.txt`, `v2/h6*.txt`, `v2/g*.txt`).

Under R2 there are gaps already at 3 states (`v2/ndgap.py`, e.g. δ = [[1,0],[–,2],[1,1]] (rows = states, columns = letters), colour bitmasks [6,7,5]: det 3, nondet 2). The R1 gap of Prop. G needs 3n²+1 ≥ 28 states. The small-instance data is therefore *no* evidence for min_nd = min_det; it only shows that R1 gaps need size.

### 2.4 Why R1 is harder to settle (an obstacle, not a theorem)
Under R1 a member U of a saturated family can be *dead* on a letter a (no member contains U·a) only if U contains a state x with δ(x,a) defined. Every string reaching x must then survive on a through *another* member containing x. Consequences:
* A rigid state, which lies in exactly one member, can never cause a death, because its own strings would die.
* Every "killer" must be a non-rigid state that is forced into two members with complementary liveness.

In the R2 proof the killers are rigid states with *undefined* transitions. That is exactly what R1 does not allow: undefined transitions are free edges under R1. The rows/columns of Prop. G show that complementary-liveness pairs can be forced by counting. Turning this into a PSPACE-hardness proof under R1 (or into an NP upper bound) is left **open**. I did not find a proof either way.


---

# Part B. Theorem 1 and Corollary 2: SSO, intersection semantics and separating DFAs with binary k (full proofs, carried over from the earlier draft `SSO_NEXP.md`, which three refuters checked; that draft is not kept in this folder)

**Theorem 1.** PFDM-DEC with k in binary is NEXP-complete when restricted to SSO input filters. Hardness holds already for filters that are unions of N+1 partial DFAs and have only singleton colour sets. The gap is exact: min(F) = k on YES instances and min(F) ≥ k+1 on NO instances, with k = (2^{2n+1}−1) + 2^{2n}(5|T|+4) + (5|T|+10).

**Corollary 2.** (a) Intersection-semantics PFDM-DEC (binary k) is NEXP-complete. (b) SSO PFDM-DEC stays NEXP-complete with 2 colours (Lemma 6), and with 2 colours and 2 observations via the paper's Thm. B. (c) Given NFAs N_0, N_1 with disjoint languages (even unions of DFAs) and binary k, deciding whether a complete DFA with ≤ k states accepts L(N_1) and rejects L(N_0) is NEXP-complete. This strengthens pfdm.tex Cor. cor:sep, which covers overlapping languages. To keep the union-of-DFAs form, the sinks S_0 and S_1 must be duplicated per component. (d) SSO PFDM-DEC is in PSPACE iff PSPACE = NEXP.

## B1. Source problem: exponential square tiling

An instance is (T, H, V, t_0, n), with a finite tile set T, relations H, V ⊆ T×T, t_0 ∈ T and n in unary. The grid
is G_n = [2^n] × [2^n]. A *tiling* is τ : G_n → T with τ(0,0) = t_0, (τ(i,j), τ(i+1,j)) ∈ H whenever i+1 < 2^n, and
(τ(i,j), τ(i,j+1)) ∈ V whenever j+1 < 2^n.

**Fact 3.** Deciding whether a tiling exists is NEXP-complete (Fürer 1983; van Emde Boas, "The convenience of tilings",
1997, the exponential version of SQUARE TILING).

A sketch of the boundary convention used here, so that the claim does not depend on a variant: take a
nondeterministic one-tape TM M running in time and space < 2^{n} − 1 on inputs w of length ≪ 2^n (pad n). Row j
encodes configuration j, with the head and state written into the cell tiles. The tiles of row 0 are special
"row-0" tiles, and (t, t') ∉ V whenever t' is a row-0 tile, so row-0 tiles occur only in row 0. Starting from t_0 = ⟨q_0, w_1⟩, a chain of unique row-0 tiles forced by H spells w,
followed by blank row-0 tiles. V encodes one step of M. Rejecting halting configurations have no V-successor
tiles, and accepting ones repeat forever. M never moves left of cell 0 or right of cell 2^n − 1. A tiling exists
iff M accepts w. Only τ(0,0) is fixed, and the last row and column are unconstrained, exactly as above.

Cells are encoded as addresses x = (i, j) ∈ {0,1}^N with N = 2n: column i is bits 1..n (most significant first),
row j is bits n+1..2n. x +_h 1 := (i+1, j) is defined iff i ≠ 1^n, and x +_v 1 := (i, j+1) iff j ≠ 1^n. Write R_h = H
and R_v = V.

## B2. The filter F = F(T,H,V,t_0,n)

Let m = |T|, D = {h, v}, and let Ent be the set of 5m+4 *entry symbols*:
θ_t (t ∈ T); λ^d_a, κ^d_b (d ∈ D, a,b ∈ T); OL^d, OS^d (d ∈ D).
**Observations**: bits 0,1; queries σ_1..σ_N; Ent; the choice symbol ♮; moves μ_h, μ_v; tests π^d_b (d∈D, b∈T); ¿
("which side"); ? ("type"); ρ ("is-Θ"). So |Y| = N + 7m + 12.
**Colours**: d_0..d_N, e, b_0, b_1, η[Z] (Z ∈ Ent), ω_0, ω_1, β_L, β_S. So N + 5m + 12 colours.

### 2.1 The specification (language and outputs)

L(F) consists of exactly the following strings (x ∈ {0,1}^N, p ∈ {0,1}^{≤N}). Every one has a single output, listed.
The "cell" of a string is used for σ-answers.

| row | strings | output | cell |
|---|---|---|---|
| P | p | d_{|p|} | — |
| Pσ | pσ_r, r ≤ |p| | b_{p_r} | — |
| E | xZ, Z ∈ Ent | e | x |
| R5 | xθ_aμ_d, if x+_d1 defined | e | x+_d1 |
| R6 | xλ^d_aπ^d_b | e | x |
| R7 | xθ_cπ^d_b | e | x |
| A1 | x♮ | e | x |
| A2 | x♮μ_d, if x+_d1 defined | e | x+_d1 |
| A3S | x♮π^d_b | e | x |
| A3L | x♮μ_dπ^d_b, if x+_d1 defined | e | x+_d1 |
| σ | wσ_r, w any string of rows E–A3L, r ≤ N | b_{(cell of w)_r} | — |
| ? | w? for w in rows E, R5, R6, R7 | η[type(w)] | — |
| ?0 | 0^N♮? | η[θ_{t_0}] | — |
| ρ | wρ for w in rows E, R5–R7: ω_1 if type(w) = θ_t, else ω_0; and x♮ρ ↦ ω_1 | | — |
| ¿ | (A3L)¿ ↦ β_L; (A3S)¿ ↦ β_S | | — |

Here type(xZ) = Z; type(R5: xθ_aμ_d) = λ^d_a; type(R6: xλ^d_aπ^d_b) = κ^d_b if (a,b) ∉ R_d, else OL^d;
type(R7: xθ_cπ^d_b) = κ^d_b if c = b, else OS^d.
Nothing else is in L(F). In particular xκ^d_b, xOL^d, xOS^d and the R5–R7 strings have no continuations except
σ, ?, ρ, and the A-strings have none except those listed.

### 2.2 Realization as a union of DFAs (polynomial size)

All components read the same *pattern automaton* P. Its states are: the address phase (j bits read, 0 ≤ j ≤ N), then
addr, mem(Z), der5(d,a), der6(d,a,b), der7(d,c,b), arr1, arr2(d), arr3L(d,b), arr3S(d,b). Its transitions are the
non-answer steps of the table: addr --Z--> mem(Z), addr --♮--> arr1, mem(θ_c) --μ_d--> der5(d,c),
mem(θ_c) --π^d_b--> der7(d,c,b), mem(λ^d_a) --π^d_b--> der6(d,a,b), arr1 --μ_d--> arr2(d),
arr1 --π^d_b--> arr3S(d,b), arr2(d) --π^d_b--> arr3L(d,b). That is O(N + m^2) states.

* **TT** (type tracker) = P × {flags: x = 0^N; column all ones; row all ones}. The flags are updated bit by bit. TT
  dies on μ_d when the d-flag says overflow. It answers ? and ρ as in the table (?0 uses the zero flag) and ¿ from
  arr3L/arr3S. Each answer leads to a sink coloured by the answer.
* **Mem_r** (1 ≤ r ≤ N) = P × {x_r; (x+_h1)_r; (x+_v1)_r; the two overflow flags}. These are computed bit by bit:
  (x+_h1)_r = x_r ⊕ [all column bits after r are 1] for r ≤ n, and x_r for r > n; symmetrically for v. Mem_r dies on
  overflow exactly as TT does. It answers σ_r (on address prefixes of length ≥ r and on all post-address
  non-answer states) with b of the remembered bit of the current cell. The current cell is x+_d1 in der5(d,·),
  arr2(d), arr3L(d,·), and x otherwise.
* Colours: an address-phase state after j bits has d_j; addr has d_N; every other non-answer state has e; sinks have
  their answer colour.

Each component is a partial DFA with O(N(N + m^2)) states. V_0 consists of the N+1 initial states. Sinks are shared
between components; duplicating them per component changes nothing, because every answer string reaches exactly one
component.

**Lemma 4 (F realizes the table; F is SSO).** On every non-answer string of the table, all N+1 components are alive,
in the same pattern state, so V_F(s) has a single colour. On every answer string exactly one component survives.
Every other string crashes in all components. Hence L(F) and C(F,·) are as in the table, and F is SSO and
vertex-single-output.
*Proof.* All components follow P and die together: on overflow, since they all carry the overflow flags, and
whenever P has no transition. Answer symbols are accepted only by the designated component (σ_r only by Mem_r; ?,
ρ, ¿ only by TT). The answer values follow from the remembered facts and the pattern state. ∎

(Code: `tiling_red.py` builds F explicitly. `check_red.py` verifies that each (vertex, symbol) has ≤ 1 successor and
that F is SSO; see §B5.)

## B3. The fooling set and the forcing lemma

Two strings s,t ∈ L(F) are *compatible* if C(F,sw) = C(F,tw) for every w with sw, tw ∈ L(F). In any simulator D, if
δ_D(s) = δ_D(t) then s and t are compatible: δ_D(sw) = δ_D(tw) has a non-empty output inside C(F,sw) ∩ C(F,tw), and
both are singletons. (This uses only determinism of D and intersection or union semantics.)

**K** = K_P ∪ K_M ∪ K_S, where K_P = {0,1}^{≤N}; K_M = {xZ : x ∈ {0,1}^N, Z ∈ Ent}; and K_S has one string per sink
colour: 0σ_1, 1σ_1, 0^N Z ? (Z ∈ Ent), 0^Nλ^h_{t}ρ, 0^Nθ_{t}ρ, 0^N♮μ_hπ^h_t¿ and 0^N♮π^h_t¿ (fixed t; the last two
exist because n ≥ 1, so 0 +_h 1 is defined).
**k := |K| = (2^{N+1} − 1) + 2^N(5m+4) + (5m+10).** This has O(N) bits.

**Lemma 5.** (i) K is pairwise incompatible. Hence every simulator has ≥ k states. If one has ≤ k states, then
β(κ) := δ_D(κ) is a bijection K → states, and δ_D(s) = β(κ) implies that s and κ are compatible.
(ii) Forcing. In any k-state simulator D:
 (F1) δ_D(x♮) = β(xθ_t) for some t, and t = t_0 if x = 0^N;
 (F2) δ_D(xθ_aμ_d) = β(x'λ^d_a), where x' = x+_d1;
 (F3) δ_D(xλ^d_aπ^d_b) = β(xκ^d_b) if (a,b) ∉ R_d, and β(xOL^d) otherwise;
 (F4) δ_D(xθ_cπ^d_b) = β(xκ^d_b) if c = b, and β(xOS^d) otherwise.

*Proof.* (i) Members of K_P with different lengths differ in colour. Members of the same length differ in some bit r,
and σ_r separates them. K_P versus the rest: colour d_j versus e or a sink colour. Members of K_M of different cells
are separated by a σ_r. In the same cell, xZ and xZ' (Z ≠ Z') are separated by ?, since η[Z] ≠ η[Z']. Sinks have
pairwise distinct colours that differ from d_j and e. The rest is the standard fooling-set argument.
(ii) In each case s := the left-hand string has colour e, so its partner κ ∈ K_M.
(F1): σ_r forces κ's cell to be x. x♮ρ = ω_1 forces type θ_·. For x = 0^N, x♮? = η[θ_{t_0}] forces t = t_0.
(F2): σ-answers give cell x', and ? gives η[λ^d_a]. (F3), (F4): σ gives cell x, and ? gives the stated types. ∎

## B4. Correctness of the reduction

**Lemma (soundness).** If min(F) ≤ k, a tiling exists.
*Proof.* Let D have ≤ k states, so exactly k by Lemma 5(i). Define τ(x) by (F1): δ_D(x♮) = β(xθ_{τ(x)}). Then
τ(0,0) = t_0. Let x' = x+_d1 be defined and suppose (τ(x), τ(x')) ∉ R_d. Put b := τ(x').
By determinism and (F2), δ_D(x♮μ_d) = δ_D(β(xθ_{τ(x)}), μ_d) = δ_D(xθ_{τ(x)}μ_d) = β(x'λ^d_{τ(x)}).
By (F3), δ_D(x♮μ_dπ^d_b) = β(x'κ^d_b).
By (F1) and (F4), δ_D(x'♮π^d_b) = δ_D(x'θ_bπ^d_b) = β(x'κ^d_b).
So x♮μ_dπ^d_b and x'♮π^d_b reach the same state. But on ¿ they need outputs β_L and β_S respectively, which is
impossible. Hence τ is a tiling. ∎

**Lemma (completeness).** If τ is a tiling, the following deterministic D_τ with exactly k states simulates F.
States: [p] (p ∈ {0,1}^{≤N}, output d_{|p|}); [x,Z] (output e); one sink per sink colour.
Transitions: [p] --a--> [pa]; [p] --σ_r--> sink b_{p_r} (r ≤ |p|); [x] --Z--> [x,Z]; **[x] --♮--> [x,θ_{τ(x)}]**;
[x,Z] --σ_r--> b_{x_r}; [x,Z] --?--> η[Z]; [x,Z] --ρ--> ω_{[Z=θ_·]}; [x,θ_a] --μ_d--> [x+_d1, λ^d_a];
[x,λ^d_a] --π^d_b--> [x,κ^d_b] if (a,b) ∉ R_d, else [x,OL^d];
[x,θ_c] --π^d_b--> [x,κ^d_b] if c = b, else [x,OS^d];
[x,OL^d] --¿--> β_L; [x,OS^d] --¿--> β_S;
[x,κ^d_b] --¿--> β_L if x has a d-predecessor x⁻ with (τ(x⁻), b) ∉ R_d, else β_S.
*Proof.* By induction on strings, δ_τ maps each row of the table as follows:
P ↦ [p]; E ↦ [x,Z]; R5 ↦ [x',λ^d_a]; R6/R7 ↦ [x, type]; A1 ↦ [x,θ_{τ(x)}]; A2 ↦ [x', λ^d_{τ(x)}];
A3S ↦ [x, κ^d_b] if τ(x) = b, else [x,OS^d]; A3L ↦ [x',κ^d_b] if (τ(x),b) ∉ R_d, else [x',OL^d].
In every case the state's output equals the row's output (d_{|p|} or e). The cell of the state equals the cell of the
row, so σ-answers are right. For rows E, R5–R7, the state's type equals type(w), so ? and ρ are right. ?0: τ(0) = t_0.
x♮ρ: the state is [x,θ_·], so ω_1. For ¿:
* A3L reaches [x',OL^d], which gives β_L; or it reaches [x',κ^d_b] with (τ(x), b) ∉ R_d, where x is the predecessor of
  x', and the rule gives β_L.
* A3S reaches [x,OS^d], which gives β_S; or it reaches [x,κ^d_b] with τ(x) = b. Validity of τ gives
  (τ(x⁻), τ(x)) ∈ R_d for the predecessor x⁻, if it exists, so the rule gives β_S.
All transitions that are used are defined. ∎

**Proof of Theorem 1.** Membership: NEXP, by guessing a simulator with ≤ min(k, |Det(F)|) states and running the
product test (paper Thm. product; for SSO input it is exact). Hardness: the map (T,H,V,t_0,n) ↦ (F,k) is polynomial
(|V(F)| = O(N^2 + N m^2), |Y| = O(N + m), k has O(N) bits). By the two lemmas, a tiling exists iff min(F) ≤ k, and
min(F) = k on YES instances. ∎

**Corollary 2(a).** On SSO input C_∩ = C, so hardness transfers to intersection semantics. Membership: the product
test checks a candidate in polynomial time. If a simulator exists at all, Det(F) with any element of C_∩ is one, so
it suffices to guess ≤ min(k, 2^{|V|}) states. Existence itself is in PSPACE (§7′), hence in NEXP.

## B5. Computational evidence (own code, from scratch)

* `tiling_red.py`: the construction. `filtertools.py`: determinization, intersection consistency, compatibility,
  product test, exact SAT encoding of "∃ deterministic simulator with ≤ k states". The encoding has variables
  m[S,q] = "some string with info state S reaches q", t[q,y,q'] and o[q,c]; it is exact under intersection semantics,
  hence also for SSO.
* `python3 check_red.py` (n = 1, T = {1,2}). YES instance (checkerboard H = V = {(1,2),(2,1)}):
  `|V|=521 |V0|=3 |Y|=28 nondet-pairs=0 |Det|=187 SSO=True k=83 |K|=83 fooling set pairwise incompatible: True;
  D_tau simulates F (product test): True; states 83; SAT(min<=83): True`. NO instance (H = V = {(1,2)}):
  `SAT(min<=83): False`.
* `python3 unpinned.py`. This is the same SAT question with only symmetry breaking (κ_i ↦ state i, a pure renaming), so
  it does not use Lemma 5(ii): `NO k=83: False`, `YES k=83: True` (6.4M clauses, < 3 s each).
* `python3 batch.py SEED |T| n REPS`. Random tile systems; "tileable by brute force" is compared with
  "SAT(min ≤ k)". For speed the SAT is pinned by Lemma 5(i): each info state may only map to states β(κ) with κ
  compatible, and that compatibility is computed generically.
  `b_2_1.txt`: |T|=2, n=1: agree 12/12 (5 YES, 7 NO). `b_3_1.txt`: |T|=3, n=1, k=108: agree 10/10. `b_2_2.txt`:
  n=2 (4×4 grid, k=275): agree 4/4, all four NO. `n2_yes.txt`: n=2 checkerboard YES: |V|=1464, |Det|=731, SSO, K pairwise
  incompatible, D_τ (275 states) passes the product test, SAT(min≤275) True.
* `python3 twocol.py pin` and `python3 twocol.py fool`: the 2-colour version F^(2) of Lemma 6, with k+1 = 84. It is SSO
  with colours {0,1}. YES: SAT; NO: UNSAT (pinned). The fool-only version (`tc_fool.txt`, symmetry breaking only) gives YES SAT
  and NO UNSAT.
* `python3 bin_check.py 7 15`: own implementation of the paper's Bin(G). On 15 random small SSO filters,
  min(Bin(G)) = 3·min(G)+1 and Bin(G) is SSO (`bin_check.txt`, 0 violations). These are tiny instances, a sanity
  check only.

## B6. Two colours, two observations, separating DFAs

**Lemma 6 (colour reduction for SSO).** Let F be SSO and vertex-single-output, with colour set C. Fix an injective code
κ: C → {0,1}^L \ {0^L}. F^(2) has the same vertices, all coloured 0, plus sinks S_0 (colour 0) and S_1 (colour 1); it
has new observations ψ_1..ψ_L and new edges v --ψ_j--> S_{κ(c(v))_j}. Then F^(2) is SSO with colours {0,1}, and
min(F^(2)) = min(F) + 1.
*Proof.* SSO: V(sψ_j) = {S_{κ(C(F,s))_j}}, and the other strings have colour 0.
(≤) Take a single-output simulator D of F and add a state s_1 with output 1. Give every old state output 0, and add
q --ψ_j--> s_1 if κ(c'_D(q))_j = 1, else q --ψ_j--> q_0. Since c'_D(δ(s)) = C(F,s), this is correct.
(≥) Let D_2 simulate F^(2), and let Q' = {δ_2(s) : s ∈ L(F)}. For s ∈ L(F) with δ_2(s) = q, the outputs of δ_2(q,ψ_j)
spell κ(C(F,s)). So by injectivity C(F,s) depends only on q, and setting c'(q) := C(F,s) makes D_2|Q' a simulator of
F. States of Q' output 0. Some state of D_2 outputs 1, because some code has a 1 and the corresponding sψ_j is in
L(F^(2)). So |Q'| ≤ |D_2| − 1. ∎
Consequences:
* With k+1, Theorem 1 holds with 2 colours (checked: `twocol.py`).
* Applying the paper's Bin (Theorem B, min(Bin(G)) = (|Y|+1)min(G)+1, with γ_0,γ_1 = 0,1) keeps 2 colours. By
  Lemma bin-reach(c) it keeps SSO: C(B,h(s')a^j) is C(G,s'°), {γ_0} or {γ_1}. So SSO with |Y| = |C| = 2 is
  NEXP-complete. This relies on Theorem B of pfdm.tex, which I did not re-prove; I only sanity-checked it.
* **Separation (Cor. 2(c)).** For 2-colour SSO F, let N_c be F with the c-coloured vertices accepting. Then
  L(N_0) ⊔ L(N_1) = L(F) (disjoint, by SSO), and min(F) equals the least size of a complete DFA A with
  L(N_1) ⊆ L(A) and L(A) ∩ L(N_0) = ∅. To go from a simulator to A, complete its transitions using existing states
  and accept the 1-states. To go from A to a simulator, output 1 on accepting states. Each N_c is a union of DFAs.
  Membership in NEXP: if k ≥ 2^{|N_1|}, the subset DFA of N_1 separates, so the answer is yes. Otherwise guess A and
  check L(N_1) ⊆ L(A) and L(A) ∩ L(N_0) = ∅ in polynomial time.



---

# Part C. Corrected minor results, prior work, hostile re-read

## 7′. Intersection semantics: structure and existence of simulators (corrected)

**Proposition 7 (fibre characterization).** Under intersection semantics, F has a simulator with ≤ k states iff there is a family 𝒰 of ≤ k subsets of V such that:
* V_0 ⊆ some member;
* ∩_{v∈U} c(v) ≠ ∅ for every member U;
* for each U ∈ 𝒰 and y with U·y ≠ ∅, some U' ∈ 𝒰 satisfies U·y ⊆ U'.

*Proof.* (⇐) Take δ(U,y) := such a U', and as output any element of ∩c(U). By induction V(s) ⊆ U_{δ(s)}, and an intersection over a larger set is smaller. Language inclusion holds because U·y ≠ ∅ whenever V(s)y ≠ ∅.
(⇒) Discard the states not reached by L(F), and let U_q := ∪_{δ(s)=q, s∈L(F)} V(s). Then c'(q) ⊆ ∩_s C_∩(V(s)) = C_∩(U_q). Also U_q·y ≠ ∅ implies sy ∈ L(F) ⊆ L(D) for some s, so δ(q,y) is defined and U_q·y ⊆ U_{δ(q,y)}. ∎

**Correction (refuter 3).** The earlier sentence "s and t are compatible iff V(s) ∪ V(t) is consistent" is **withdrawn**. What remains true is the one-way statement: if δ_D(s) = δ_D(t) in some intersection-semantics simulator D, then every set (V(s) ∪ V(t))·w, for w ∈ Y*, has non-empty colour intersection (by Prop. 7, it lies inside a member). The converse fails. Counterexample: the chain a→b→c→d (one observation y, V_0 = {a}), with c(a) = {1,2}, c(b) = {2,3}, c(c) = {3,4}, c(d) = {4,5}, and s = y, t = ε.
* V(s) ∪ V(t) = {a,b} and all its successors {b,c}, {c,d}, {d} have non-empty intersections.
* But δ(ε) = δ(y) forces a self-loop, and the loop state would need an output in c(a) ∩ … ∩ c(d) = ∅.

The "barrier remark" of the earlier version is a heuristic and is labelled as such. Its content is that merging addresses into class states lets validity depend only on unions of vertex sets, which is a polynomial-size certificate.

**Proposition 8 (existence of an intersection simulator).**
(a) It is in P when |C| ≤ c for a constant c. F has no simulator iff, for some w, some ≤ c vertices reachable together on w have empty common colour. This is reachability in the c-fold self-product.
(b) It is PSPACE-complete in general, already for unions of complete DFAs. Colour every accepting state of D_i by C∖{γ_i} and every other state by C. Then C_∩(V(s)) = C ∖ {γ_i : s ∈ L(D_i)}, which is empty iff s ∈ ∩L(D_i) (Kozen). ∎
These are minor, routine observations.

## 8′. Nondeterministic minimizers under the relaxed reading R1, and cover filters

**Proposition 9 (remark).** For *nondeterministic* input, deciding whether some nondeterministic F' with ≤ k states output simulates F is PSPACE-complete already at k = 1, under either reading. This is immediate from `pfdm.tex` Prop. k1, because a 1-vertex filter is deterministic. Membership: if k ≥ |V|, F works; otherwise guess and check.

**Proposition 10 (remark: a direct transfer of the O'Kane–Shell / Saberifar et al. bound).** Under R1, for deterministic input (fm(df→smo) and fm(df→sso)), deciding min ≤ k is NP-hard and in PSPACE. Unless P = NP, the minimum is not approximable within |V|^{1−ε}.
*Proof.* Use the graph filter D_G (root, [u], IN, OUT; four colours, all vertex colour sets non-empty as in ZS22b Def. 1). Let F' be any nondeterministic simulator.
* A vertex reached by an L(D_G)-string has a single colour, so reached vertices fall into four disjoint classes.
* Choose h(u) ∈ V'(y_u) with h(u)·y_u ≠ ∅. If h(u) = h(x) for an edge {u,x}, then h(u)·y_u is both OUT-coloured (via y_x y_u) and IN-coloured (via y_u y_u), which is impossible.
* Hence |F'| ≥ χ(G)+3, and the deterministic SSO simulator with χ(G)+3 states matches. Zuckerman's theorem survives the additive constant. ∎
Under R2 this upper-bound simulator may extend the language, so Prop. 10 is stated for R1 only; Theorem P supersedes it for smo under R2. **Status of fm(df→smo) and fm(df→sso) under R1: open between NP-hard and PSPACE.** The status of fm(df→sso) under R2 is also open: the simulators of Theorem P are not SSO, because the run set of #w holds several tracks with distinct outputs. I found no SSO variant.

**Cover filters (Zhang–Shell, arXiv:2002.07153).** With nondeterministic input this is literally PFDM-DEC, so it is NEXP-complete by the paper's main theorem. Theorem 1 sharpens it to vertex-single-output SSO input.

## 9′. Overlap with the companion track `sso-hard`, and correct framing of Theorem 1

* **Independent overlap.** The companion track `supplement/sso-nexp-hardness/README.md` independently proves SSO PFDM-DEC NEXP-complete, with stronger restrictions: acyclic, one initial vertex, two observations and two colours without the paper's Thm. B, and the separating-DFA corollary for acyclic NFAs over {a,b}. Theorem 1 here is a different reduction. Its distinct features are hardness for *unions of N+1 partial DFAs* (a natural robotics form: N+1 independent deterministic sensor-trackers run in parallel) and an exact min = k gap. Corollary 2(b)–(c) are subsumed there, except the union-of-DFAs form.
* **Framing (refuters 1 and 3).** Theorem 1 *builds on* the paper's own per-address Exp-Tiling reduction (Prop. prop:tiling, rigid fooling set of size k_0). Its new ingredient is the choice-merge gadget: the choice symbol ♮ lands in one Θ_{x,t} state, and violations are detected by an L-arrival/S-arrival collision on ¿. This removes the free (all-of-C) outputs and makes the instance SSO. The hard instances have finite L(F), so Theorem 1 is a succinct (NFA-presented) form of Gold's minimum-consistent-DFA problem. The earlier phrase "refutes the paper's heuristic" is withdrawn. The paper's sentence concerned its own reduction.
* **Fact 3** (exponential square tiling, only the origin tile fixed, side 2^n with n in unary) is the origin-constrained exponential SQUARE TILING problem of van Emde Boas, "The convenience of tilings" (1997). NEXP-hardness is via the standard NTM simulation sketched in §B1. The pfdm paper uses the same source.
* **Lemma 4** (F realizes the table) is proved in prose. All three refuters independently re-implemented the table and compared it with the polynomial filter:
  * refute1/cmp_filter.py: n ≤ 3, up to 42,530 strings;
  * refute2/compare.py and n3.py: n ≤ 3;
  * refute3/cmp_filter.py: n ≤ 2.
  They found 0 mismatches.
* **The main SAT evidence is unpinned.** The strongest checks use no forcing lemma:
  * `unpinned.py` and refute1 `exhaust.py 1`: all 512 instances with |T|=2, n=1 agree, 214 of them YES;
  * refute2 `runsat.py`: 16/16, renaming only;
  * refute1 `run_batch.py`: fully unpinned with a greedy fooling set, 12/12.
  The pinned runs are consistency checks only.

## 10′. Prior work searched (this round)

* **arXiv API.**
  * `au:Pighizzini`: 37 entries, none on don't-care minimization.
  * `au:Zhang_Yulin`: Zhang–Shell follow-ups, by title: FPT reduction, general efficiently-minimizable class, constraints, cover filters. None revisits fm(df→smo) or fm(df→sso).
  * Combinations of `output simulation`, `filter` and `partially specified`.
* **Semantic Scholar:** HTTP 429 throughout.
* **WebSearch (extended):** Moreira–Pighizzini–Reis.
  * The journal abstract (TCS 658, 2017, doi:10.1016/j.tcs.2016.05.002) says that minimizing deterministic don't-care automata is NP-complete and the nondeterministic case is PSPACE-hard. It also gives an optimal state bound for the smallest compatible DFA. An LNCS-tagged listing says "NP-complete" for both.
  * Full text: ScienceDirect, the authors' pages (dcc.fc.up.pt, di.unimi.it), repositorio-aberto.up.pt, CORE and ResearchGate are blocked.
  * Verdict unchanged. *If* their "nondeterministic case" is "smallest DFA compatible with a dcNFA, k in binary", then Cor. 2(c) (and `sso-hard` Cor. 2) raises it to NEXP-complete. If it is "smallest compatible dcNFA", the problem is different. **Must be checked against the full text before any priority claim.**
* **Classical background for Theorem P.**
  * Kozen 1977 (DFA intersection non-emptiness).
  * Jiang–Ravikumar 1993 (minimal NFA for a DFA language is PSPACE-complete). This is related, but under existential acceptance; filter semantics is "all runs compatible + some run survives". Their result does not transfer black-box: under R1 the same idea breaks (§2.4).
  * ZS22b Lemma 9 (hardness of *checking* only).
* I found no source proving PSPACE-hardness of the *minimization* decision problem fm(df→smo) under either reading.

## 11′. Hostile re-read (this round)

1. **Theorem P depends on the reading.** It is proved for the literal Def. 3 (R2), and code shows it is false *as a reduction* under R1. Anyone using R1 (as `pfdm.tex` does) must regard fm(df→smo) as still open. I state this prominently, not as a footnote.
2. **Input form.** The deterministic input of Theorem P has two multi-output vertices (z_0, z_*), which act as don't-cares. ZS22b's df class allows this. I did not obtain a vertex-single-output version.
3. **The NO-direction** uses only: L(F') ⊆ L(F), vertex-wise compatibility, non-empty vertex colour sets, and |V(F')| ≤ k. All four are hypotheses of the Lean lemmas (`hlang`, `hcol`, `c_nonempty`, `hcard`). The facts specific to the construction are checked by hand:
   * c(z_0) meets only the colours of the r_{i,init_i};
   * rigid successors of r's are rigid;
   * every rigid state is reached.
   The track lemma is applied with the predicate "is some r_{i,p}", which is closed under δ (q_0 is excluded; it is used only in the counting).
4. **The YES-direction** relies on Lemma S(ii) and on the all-defined edge rule. The exhaustive family search in `r2red.py` is independent of the intended family and agrees on all 360 instances.
5. **Lemma U.** The $-gadget makes Γ-strings members of every L(D_i), so only strings containing $ matter. Correct.
6. **Prop. G** is only a separation example; exponential separations are already implied elsewhere.
