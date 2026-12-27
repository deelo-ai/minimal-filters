# SUBCUBE-HIT is NEXP-complete, and SSO filters are separation instances

> **Supports:** theory paper Thm 4.4, Thm 3.1, Thm 5.2, Lemmas 2.6, 2.9, 4.2, 4.3.
>
> **Read the paper first;** this is the working report behind it, written during the research rounds
> (see [`docs/PROCESS.md`](../../docs/PROCESS.md)). The `refute*/` subfolders hold the checking agents' reports.
>
> **Internal labels used below:** Theorem N1 = Thm 4.4; Theorem N2 = the SSO case of Thm 1.1; Theorem B = Thm 5.2 (not `thm:B` of `pfdm.tex`); Theorem C = Thm 3.1; Lemma N.1 = Lemma 4.2; Lemma N.2 = Lemma 4.3; Lemma 1.2 = Lemma 2.6; Lemma 2.1 = Lemma 2.9; `sso-hard` = [`../sso-nexp-hardness/`](../sso-nexp-hardness/); `semantics` = [`../wafr22-smo-literal/`](../wafr22-smo-literal/).
>
> **Quick check** (from the repository root): `(cd supplement/subcube-hit && python3 -B equiv_check.py)`
>
> `pfdm.tex` is the project's earlier report, which is not included; its labels map to the theory paper as in [`../INDEX.md`](../INDEX.md#labels-of-the-earlier-report-pfdmtex).

*Original title of the working report:* Track sso-upper (deepened): the closure-free core of SSO minimisation is already NEXP-complete

All files are in `supplement/subcube-hit`. New code for this round is in
`nexp/` and `lean/`. Older code (`core.py`, `embed.py`, ...) is unchanged. Refuter code is in `refute1/`–`refute3/`.

This file is self-contained; §§1–3 restate the surviving parts of an earlier draft, with the refuters'
corrections applied.

## 0. Results at a glance, and what changed in this round

| # | Statement | Status |
|---|---|---|
| **N1** (new) | **SUBCUBE-HIT is NEXP-complete**: given a family 𝓕 ⊆ {0,1,\*}^m of patterns (subcubes) presented by an NFA, and also when presented by a DFA, together with K in binary, decide whether K points of {0,1}^m hit every subcube in 𝓕. The reduction from Exp-Tiling is exact: h(𝓕) ≥ K always, with equality iff the tiling exists. | proved. Abstract core machine-checked in Lean 4. Geometric/automaton layer checked by code on 411 instances (n ≤ 4). |
| **N2** (new route to a known-in-this-project result) | SSO-PFDM-DEC with binary k is NEXP-complete. This holds even for acyclic filters with two observations and two colours. DISJOINT-SEP (the least complete DFA separating two disjoint languages given by acyclic NFAs) is NEXP-complete. Computing the chromatic number of the cell-compatibility graph of Det(F) for SSO F is also NEXP-hard. | proved: N1 combined with Theorems B and C and the paper's alphabet reduction. |
| B | Embedding: SUBCUBE-HIT ≤ SSO-PFDM-DEC and ≤ DISJOINT-SEP, with min(F_N) = h·T + P + 2, 1 ≤ P ≤ P_max. | proved. Refuters re-derived it and checked it in the threshold regime T > P_max + 1. |
| C | SSO (any number of colours), 2-colour SSO and DISJOINT-SEP are poly-time equivalent. | proved; corner case \|C\| = 1 fixed. |
| A | For SSO F: min(F) ≤ #MIS(Bad\|R) ≤ 3^{\|R\|/3}. | proved. Re-attributed: it extends Paull–Unger 1959 and Jirásková–Pighizzini 2011 from incompletely specified machines and self-verifying NFAs to SSO filters. |
| F | Maximal-compatible covers, quotients, ω and χ all fail as canonical forms. | explicit counterexamples. The phenomena are classical. |
| D, PSPACE-h., E | Superseded or withdrawn: DP-hardness (old D), PSPACE-hardness (refuter 1), and the "covering-array barrier" (old E). | see §6 |

**Relation to the sibling tracks.** The tracks `sso-hard` and `semantics` independently report NEXP-completeness
of SSO-PFDM-DEC and DISJOINT-SEP. Their reductions go straight from tiling to filters, and the closure (transition)
structure of the simulator carries the tiling information ("content flows by closure", sso-hard §1). Theorem N1
goes another way: it isolates a **closure-free, automaton-free** hitting problem and proves it already
NEXP-complete. Closure enters only through the fixed multiplier of Theorem B. So this track gives:
* a **third, independent proof** of N2, by a structurally different route, which cross-validates the
  sibling results;
* a strictly more "combinatorial" hard core. The difficulty of SSO minimisation lies entirely in choosing a
  minimum family of points (deterministic states) that hit a regular family of subcubes, not in the dynamics;
* new consequences that do not follow from the direct reductions as stated: NEXP-hardness of SUBCUBE-HIT itself;
  of its DFA-presented version; of the chromatic number of succinct pattern-inconsistency graphs; and of χ of
  the SSO compatibility graph.

The previous round listed as an "obstacle" (PROOFS.md §7(b)) the claim that within-point constraints cannot be
expressed. That obstacle is removed here by the **antipodal two-point bit gadget** (Lemma N.1). A bit is stored
not in one point but in *which antipodal pair* an address uses. An exact budget then forces every address to use
exactly one pair.

---

## 1. Definitions and the cell lemma

A filter F = (V, V₀, Y, τ, C, c) has transitions u →ʸ v, and S·y denotes the y-successor set of S. S(s) = V_F(s) is
the *cell* of s, and R is the set of vertices that lie in some non-empty cell. F is **SSO** if |C(F,s)| = 1 for all
s ∈ L(F). Equivalently, every vertex of R has one colour c(v) and every non-empty cell is monochromatic.

**Bad** ⊆ V×V is the least relation that contains all (u,v) with c(u) ≠ c(v) and is backward closed: if u →ʸ u′,
v →ʸ v′ and (u′,v′) ∈ Bad, then (u,v) ∈ Bad. Then (u,v) ∈ Bad iff some x has runs u →ˣ u″, v →ˣ v″ with
c(u″) ≠ c(v″). Bad is computable in polynomial time. A set is *independent* if it contains no Bad pair.

**Lemma 1.1.** If F is SSO, every non-empty cell is independent. If U ⊆ R is independent, so is U·y.
*Proof.* If u,v ∈ S(w) and x witnesses (u,v) ∈ Bad, then S(wx) is not monochromatic. For U·y, take u′,v′ ∈ U·y
with predecessors u,v ∈ U. If u ≠ v, backward closure gives (u,v) ∈ Bad. If u = v ∈ S(w), then u′,v′ ∈ S(wy). ∎

**Lemma 1.2 (cell lemma).** For SSO F, min(F) is the least k such that there are independent U₁..U_k ⊆ R with
V₀ ⊆ U₁, and for all i and y with U_i·y ≠ ∅ some j has U_i·y ⊆ U_j (a *closed independent cover*).
*Proof.* (≤) For a deterministic simulator F′ with states Q, put U_q = ⋃{S(w) : δ′(w) = q, S(w) ≠ ∅}. Then
U_q·y ⊆ U_{δ′(q,y)}. If u ∈ S(w), v ∈ S(w′) with δ′(w) = δ′(w′) and (u,v) ∈ Bad via x, then wx and w′x get the same
output from F′ but need different outputs. (≥) Let δ′(i,y) be some j with U_i·y ⊆ U_j, and let the output be the
colour of U_i. U_i is monochromatic because colour-different pairs are in Bad. By induction, S(w) ⊆ U_{δ′(w)}. ∎

(The sibling track `sso-hard` machine-checked this characterisation in Lean, as `sso_pfdmDec_iff_cover`.)

---

## 2. Theorem C: the two formulations coincide (corrected)

DISJOINT-SEP: given NFAs A₁, A₀ with L(A₁) ∩ L(A₀) = ∅ and k in binary, is there a complete DFA with ≤ k states
accepting L(A₁) and rejecting L(A₀)? W.l.o.g. this is one NFA (Q, I, δ) with disjoint final sets F₁, F₀.

**Lemma 2.1.** Let Bad_sep be the least backward-closed relation containing F₁×F₀ ∪ F₀×F₁. Then min_sep is the
least size of a Bad_sep-independent closed cover of the reachable states with I ⊆ U₁. *Proof:* as for Lemma 1.2,
with acceptance in place of colour. In (≥), let q_i accept iff U_i ∩ F₁ ≠ ∅, and complete undefined transitions
arbitrarily. ∎

**Theorem C.** (i) For SSO F with colour set C there is a poly-time separation instance with
min_sep = max(min(F), 2). (ii) For every separation instance there is a poly-time 2-colour SSO filter F′ with
min(F′) = min_sep + [L(A₁) ≠ ∅]. (iii) 2-colour SSO ≤ SSO trivially. Every transformation preserves acyclicity.

*Proof of (i).* Let **b := max(1, ⌈log₂|C|⌉)**. The refuters noted that ⌈log₂|C|⌉ alone fails when |C| = 1. The
NFA is F's graph, plus states acc₁ ∈ F₁ and acc₀ ∈ F₀ without out-edges, plus letters β_i, β̄_i (i ≤ b) with
v →^{β_i} acc_{bit_i(c(v))} and v →^{β̄_i} acc_{1−bit_i(c(v))}. The languages are disjoint: wβ_i would reach both
acc's only if S(w) contained vertices differing in bit i, which SSO forbids. On R, Bad_sep restricted to R equals
Bad_F restricted to R. A Bad_F witness x extends to xβ_i for a bit i where the end colours differ. Conversely, a
Bad_sep witness must end with a β-letter applied to vertices of different colour. The acc's conflict only with each
other. A closed cover U₁..U_k of F (k ≥ 2) becomes U₁ ∪ {acc₁}, U₂ ∪ {acc₀}, U₃, …. Each U_i is monochromatic, so
U_i·β is a single acc. Conversely, a separation cover restricted to V is an F-cover. Both acc's are reachable
(b ≥ 1) and conflict, so min_sep ≥ 2. ∎

*Proof of (ii).* F′ has vertices Q ∪ {o₀, o₁} and a letter $ with f →^$ o₁ for f ∈ F₁ and f →^$ o₀ for f ∈ F₀.
Q ∪ {o₀} gets colour 0 and o₁ gets colour 1. F′ is SSO by disjointness: the cell of w$ is {o₁}, {o₀} or ∅.
Bad_{F′} restricted to Q is Bad_sep. o₁ conflicts with everything, and o₀ conflicts only with o₁. So an optimal
F′-cover is a separation cover, with o₀ added to some member and, if o₁ is reachable, an extra member {o₁}. ∎

*Evidence.* `python3 equiv_check.py`: "Theorem C identities verified on 120 random instances". Refuter 2 ran its own
code, `refute2/testC.py 2 400`: "C(i) ok 400 C(ii) ok 214". Refuter 3: `refute3/thmC.py`, "Thm C(ii) identity ok
on 80". This is a consolidation lemma, not a headline result.

---

## 3. Theorem B: SUBCUBE-HIT embeds exactly into SSO minimisation

**SUBCUBE-HIT.** The input is an NFA N over {0,1,\*} whose language 𝓕 = L(N) ⊆ {0,1,\*}^m is a family of
patterns, together with K in binary. A point σ ∈ {0,1}^m *hits* p if σ_i = p_i whenever p_i ≠ \*. h(𝓕) is the
least size of a set of points hitting all of 𝓕. Two patterns are *consistent* if they have no position with
opposite bits. Pairwise consistent patterns have a common point (Helly), so h(𝓕) is the chromatic number of the
inconsistency graph of 𝓕.

**Construction F_N.** Fix n′ ≥ 1, T = 2^{n′+1} − 1 and P_max = (3^{m+1}−1)/2. The observations are 0, 1, \*, #,
K, q₁..q_m, ρ₁..ρ_{n′}, κ₀..κ_{n′}. All vertices get colour g, except the sinks o₀ (colour b₀) and o₁ (colour b₁).
* *Prefix phase.* A clock clk₀ → … → clk_m on each of 0, 1, \*. Then clk_m →^# λ₀ and clk_t →^K o₁. Vertices z_q
  follow N. On a ∈ {0,1}, z_q also spawns a token tok(q′, i, a) with i = level(q′). Tokens follow N, and a token in
  a final state moves on # to the literal ℓ(0,i,a). V₀ = {clk₀} ∪ {z_q : q initial}.
* *Trie phase* (depth e = 0..n′). ℓ(e,i,b) →^{0,1} ℓ(e+1,i,b) and ℓ(e,i,b) →^{q_i} o_b. Also λ_e →^c λ_{e+1}, and
  λ_e spawns reg(e+1,e+1,c) on c ∈ {0,1}. λ_e →^K o₀, λ_e →^{κ_e} o₁, and λ_e →^{κ_{e′}} o₀ for e′ ≠ e.
  reg(e,j,c) →^{0,1} reg(e+1,j,c) and reg(e,j,c) →^{ρ_j} o_c.

F_N is acyclic when N is layered. Its size is polynomial.

**Reachable cells.** S(p#v) = {λ_{|v|}} ∪ {ℓ(|v|,i,b) : (i,b) ∈ lit(p)} ∪ {reg(|v|,j,v_j)} if p ∈ 𝓕. Without
the ℓ's, this is the cell when p ∉ 𝓕. Prefix cells lie inside {clk, z, tok}, and there are at most P_max of them.
F_N is SSO: after q_i a trie cell holds only literals of one p at position i, so it maps to a single sink; ρ_j, κ and
K behave the same way.

**Theorem B.** If 𝓕 ≠ ∅, then min(F_N) = h(𝓕)·T + P + 2 with 1 ≤ P ≤ P_max. If T > P_max + 1, then
h(𝓕) ≤ K ⇔ min(F_N) ≤ K·T + P_max + 2. The separation instance (F_N's graph, F₁ = {o₁}, F₀ = {o₀}) has
min_sep ∈ [hT+1, hT+P_max+2], so the same threshold works for it. Taking n′ = ⌈log₂(P_max+3)⌉ = O(m) gives poly-size
numbers.

*Proof.* *Lower bound* (it uses only independence of members, not closure). A member containing a trie cell
contains exactly one λ_e (κ-conflicts) and, for that e, register bits of one word v (ρ-conflicts). Its literals are
pairwise non-Bad (q_i-conflicts), so the patterns whose cells it contains are jointly consistent and share a point.
So each of the T pairs (e,v) needs ≥ h members. Prefix members contain a clock vertex, which conflicts with every λ
via K, so they are distinct from the trie members. There is at least one of them (V₀), plus the two sinks. That
gives ≥ hT + 3. *Upper bound.* For a hitting set Σ with |Σ| = h, take as members: the prefix cells;
M_{σ,e,v} = ({λ_e} ∪ {ℓ(e,i,σ_i)} ∪ {reg(e,j,v_j)}) ∩ R for σ ∈ Σ; {o₀}; {o₁}. Closure: S(p)·# ⊆ M_{σ,0,ε} for a
σ hitting p; M_{σ,e,v}·c = M_{σ,e+1,vc}; queries go to single sinks. This gives ≤ hT + P_max + 2. *Threshold:*
(K+1)T + 3 > KT + P_max + 2. *Separation:* every Bad pair used above comes from a pair (o₁,o₀) reached by a common
string, so only the two sink members can disappear. ∎

*Evidence.* The author's checks: `python3 embed.py 1 6 2 1`, `embed.py 2 6 2 1 nd`, `embed.py 3 4 3 1`; every line
has P in [1, P_max] and SAT proves hT+2 infeasible. Refuter 2 re-implemented F_N from the text with chain NFAs and a
Bad-free DFA-SAT. In the threshold regime (T = 7 > P_max+1 = 5) it found ['0','1'] min = 18 = 2·7+2+2 and
['\*','1'] min = 10. With T = 15 it found min = 34. `refute2/testB2.py 1 2 12 10` gives THRESHOLD-OK on 10 families.
At m = 2, n′ = 3 (T = 15 > 14), explicit covers of size ≤ hT + P_max + 2 exist for 8 families, and SAT(hT+2) is
UNSAT. Refuter 3 found min = 10 = 7+1+2 for h = 1 at T = 7. Refuter 2 also noted that P ≥ h, since the prefix
members aimed at different hitting points cannot merge.

---

## 4. Theorem N1: SUBCUBE-HIT is NEXP-complete (new)

**Source problem.** Exp-Tiling 𝒯 = (D, R_h, R_v, t₀, 1ⁿ) has tiles D = {0..d−1}, relations R_h, R_v ⊆ D², an origin
tile t₀ and n in unary. It asks for τ : [2ⁿ]² → D with τ(0,0) = t₀, (τ(x,y), τ(x+1,y)) ∈ R_h and
(τ(x,y), τ(x,y+1)) ∈ R_v. It is NEXP-complete (Fürer 1984; van Emde Boas 1997). This is the problem the team's paper
uses (pfdm.tex, `prop:tiling`).

**Membership.** SUBCUBE-HIT ∈ NEXP. Guess ≤ K points (K·m bits, which is exponential). Then enumerate L(N), which
has at most 3^m strings, and check each pattern. This takes exponential time.

### 4.1 Ingredients

**Gray code facts.** g(x) = x ⊕ ⌊x/2⌋ (BRGC), written MSB first with n bits.
* (G1) The weight parity of g(x) is x mod 2. (Each step flips exactly one bit, by G2, and g(0) = 0.)
* (G2) For 0 ≤ x < 2ⁿ−1, g(x) ⊕ g(x+1) = e_j, where j is the number of trailing 1s of x (bit index from the LSB).
  *Proof.* Write x = u 0 1^j. Then x+1 = u 1 0^j and x ⊕ (x+1) = 0…0 1^{j+1}. So
  g(x) ⊕ g(x+1) = (x⊕(x+1)) ⊕ ((x⊕(x+1)) >> 1) = 1^{j+1} ⊕ 1^j = e_j. ∎
* (G3) For x as in G2 with j ≥ 1, bits j−1..0 of g(x) are 1 0^{j−1} (bit j−1 is x_{j−1} ⊕ x_j = 1 ⊕ 0, and the
  lower ones are 1 ⊕ 1 = 0). Hence the *edge pattern* sub(g(x), g(x+1)) (with \* at the differing position) has the
  form u\* (j = 0) or u\*10^{j−1} (j ≥ 1). Conversely, every string of either form is sub(g(x), g(x+1)) for exactly
  one x. For u\*: the even-weight endpoint is g(x) with x even (G1), and its successor differs in bit 0 (G2). For
  u\*10^{j−1}: the endpoint whose binary value has x_j = 0 ends in exactly j ones, because all of its low binary bits
  equal its bit j−1, which is 1. There are 2^{n−1} + Σ_{j=1}^{n−1} 2^{n−1−j} = 2ⁿ − 1 such strings, one for each x.
* (G4) The left endpoint g(x) of the edge pattern has parity x mod 2 = [j ≥ 1], that is, [the \* is not in the last
  position]. The right endpoint has the other parity.

These are also checked by `nexp/subcube_nexp.py`: the automaton uses only G3/G4, and its language is compared with
the family built directly from g.

**Lemma N.1 (antipodal bit gadget).** On a 3-bit block let Γ = {0\*\*, 1\*\*, \*0\*, \*1\*, \*\*0, \*\*1, \*01},
T₀ = 11\* and T₁ = 1\*1. Put pair(0) = {110, 001} and pair(1) = {101, 010}. Then:
(a) no single point hits all of Γ;
(b) a set {w, w′} hits all of Γ iff {w, w′} = pair(ℓ) for some ℓ ∈ {0,1};
(c) pair(ℓ) contains a point in T_ℓ and no point in T_{1−ℓ};
(d) T₀ and T₁ fix only entries equal to 1, so 111 lies in both.
*Proof.* (a) 0\*\* and 1\*\* are disjoint. (b) Hitting 0\*\*,1\*\*, \*0\*,\*1\*, \*\*0,\*\*1 forces w′ = w̄ (antipodal). Of
the four antipodal pairs, \*01 is hit exactly by {001,110} and {101,010}, because it needs (w₂,w₃) ∈ {01} for w or w̄,
i.e. w₂ ≠ w₃. (c) 110 ∈ T₀. 001 ∉ T₀ ∪ T₁. 101 ∈ T₁. 110 ∉ T₁. 101, 010 ∉ T₀. (d) is immediate. ∎
(Lean: `pair_hits_gadget`, `two_points_classify`, `test_reads_bit`, `pair_hits_test`, `needs_two`, all by
`decide`.)

### 4.2 The family 𝓕(𝒯)

Let b be the least power of two ≥ max(1, ⌈log₂ d⌉), with β = log₂ b and code(t) ∈ {0,1}^b the binary code of t.
Coordinates, in order (m = 2n + β + 12b):
X ∈ {0,1}ⁿ, Y ∈ {0,1}ⁿ, κ ∈ {0,1}^β (the *address*), then 4b data blocks B_{π,π′,k} (π,π′ ∈ {0,1}, k < b) of
3 bits each. Every address is (g(x), g(y), k) for unique x, y < 2ⁿ, k < b; there are A := 4ⁿ·b addresses. The
**active block** of address (g(x),g(y),k) is act = B_{x mod 2, y mod 2, k}. Bit σ(x,y,k) will be bit k of the tile
at (x,y).

For a subcube α of address space and a set L of (address, literal) pairs that contains **every** address of α
exactly once, let pat(α, L) be the pattern with address part α, block act(a) = T_ℓ for (a,ℓ) ∈ L, and all other
blocks \*\*\*. This is well defined when distinct addresses of α have distinct active blocks, which holds in every
case below.

* (P1) *Gadget.* For each address a and γ ∈ Γ: address a, block act(a) = γ, every other block 111.
* (P2) *Origin.* For each k: pat({a₀ₖ}, {(a₀ₖ, code(t₀)_k)}), with a₀ₖ = (g(0), g(0), k).
* (P3) *Valid codes.* For each cell (x,y) and each t ∈ [d, 2^b): α = g(x) g(y) \*^β, and
  L = {((g(x),g(y),k), 1−code(t)_k) : k < b}. This is the clause "tile(x,y) ≠ t".
* (P4) *Horizontal.* For x < 2ⁿ−1, all y, and (t,u) ∈ D² ∖ R_h: α = sub(g(x),g(x+1)) g(y) \*^β, and
  L = {((g(x),g(y),k), 1−code(t)_k)} ∪ {((g(x+1),g(y),k), 1−code(u)_k)}. This is the clause
  "tile(x,y) ≠ t ∨ tile(x+1,y) ≠ u". Distinct active blocks: x and x+1 have different parities.
* (P5) *Vertical.* The same, with the roles of X and Y swapped.

Put **K := 2A = 2·4ⁿ·b**, which has O(n + log d) bits.

**Lemma N.2 (presentation).** In time poly(n, d) one can build a layered NFA, which is a union of
O(1 + b + 2^b + d²) DFAs, and also a single DFA, each of size poly(n, d), accepting exactly 𝓕(𝒯).
*Proof.* Each type is recognised by a DFA whose state holds the position, O(1) parity and flag bits and (for P1/P2)
the value k < b. For P4 these are: whether the \* has been read, the progress of the suffix check "10^{j−1}" (G3),
the parity π_L = [\* not last] (G4), the parity of Y, and the clause id. Given this information, the data part
(12b symbols) is a fixed string. So each branch has O(m·b) states, and the union has O(m·b·(b + 2^b + d²)) states.
For a single DFA, run the constantly many address trackers in parallel. Their joint information determines a
fixed finite set of admissible data strings (at most 7 + 1 + 2^b + 2d² of them, each of length 12b), which a trie
of poly size reads. ∎
*Evidence:* `nexp/subcube_nexp.py` builds the NFA from the regular description (it never evaluates g in the
automaton) and asserts L(NFA) = 𝓕(𝒯) on every instance. The NFA has 455 states at n = 1 and 832 at n = 4.
`python3 nexp/dfa_size.py` subset-constructs it; the DFA has 291–1987 states for n = 1..6, d ≤ 4, roughly flat
in n.

### 4.3 The theorem

**Theorem N1.** For every Exp-Tiling instance 𝒯: h(𝓕(𝒯)) ≥ K, and h(𝓕(𝒯)) = K iff 𝒯 has a tiling. Hence
SUBCUBE-HIT is NEXP-complete, already for DFA-presented families. Equivalently, the chromatic number of the
pattern-inconsistency graph of a DFA-presented family is NEXP-hard to compute (Helly).

*Proof.* For a point set H and an address a, let H_a be the points of H whose address part is a.

*Lower bound.* The P1 patterns at a contain only points with address a. The patterns (a, 0\*\* on act, 111
elsewhere) and (a, 1\*\* on act, 111 elsewhere) are disjoint. So |H_a| ≥ 2 for every hitting set H. The H_a
partition H, so |H| ≥ 2A = K.

*Tiling ⇒ h = K.* Let σ(x,y,k) = code(τ(x,y))_k. Let pt(a,w) be the point with address a, act(a) = w and all
other blocks 111. Take H = {pt(a,w) : a an address, w ∈ pair(σ(a))}; then |H| = K.
* P1 is hit, by Lemma N.1(b), since the other blocks are 111.
* P2 is hit, by Lemma N.1(c).
* For P3–P5, pt(a,w) lies in pat(α,L) iff a ∈ α, w ∈ T_ℓ for (a,ℓ) ∈ L, and every other block of pt(a,w), namely
  111, matches the pattern there (\*\*\* or some T_{ℓ′}). The last condition always holds, by Lemma N.1(d). Since τ
  is a valid tiling with valid codes, every clause has a true literal (a,ℓ) with σ(a) = ℓ, and pair(ℓ) has a point
  in T_ℓ by (c).

*h ≤ K ⇒ tiling.* Then |H_a| = 2 for every a. The two P1 patterns 0\*\*/1\*\* at a (with 111 elsewhere) are hit by
the two distinct points of H_a, so both points have all non-active blocks equal to 111. Their active blocks
{w,w′} hit Γ, so {w,w′} = pair(ℓ_a) by Lemma N.1(b). Put σ(a) := ℓ_a. Every pattern pat(α,L) of P2–P5 is hit
by some pt(a,w) ∈ H with a ∈ α. Since L contains every address of α, the pattern's act(a)-block is T_ℓ with
(a,ℓ) ∈ L, so w ∈ T_ℓ and, by Lemma N.1(c), σ(a) = ℓ. Thus every clause holds. P3 makes every cell's code a
tile < d. P2 makes τ(0,0) = t₀. P4 and P5 put all neighbour pairs in R_h and R_v. ∎

**Machine-checked core (Lean 4 + Mathlib).** `lean/Gadget.lean` formalises the abstract statement left after the
geometry. Addresses form a finite type A. A point is (a, w) with w ∈ Bool³, and clauses are finite sets of
(address, literal) pairs. The theorem `SubcubeGadget.reduction` states: (∃ H hitting every gadget pattern and
every clause with |H| ≤ 2|A|) ↔ the CNF is satisfiable. `SubcubeGadget.lower_bound` states that every hitting set
has ≥ 2|A| points. Command:
```
cd lean
\
  lake env lean ../supplement/subcube-hit/lean/Gadget.lean
```
Output (`lean/lean_output.txt`):
```
'SubcubeGadget.reduction' depends on axioms: [propext, Classical.choice, Quot.sound]
'SubcubeGadget.lower_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
```
There is no `sorry` and no `native_decide`. **Not formalised:** the domination step (which the proof above avoids:
it shows directly that the points of H_a have 111 outside act), the Gray-code facts G1–G4, Lemma N.2, and the
NEXP-completeness of Exp-Tiling.

**Code evidence** (all from scratch; `nexp/subcube_nexp.py SEED COUNT n maxtiles [full]`). Every instance checks
four things. (1) The NFA language equals the semantic family. (2) h is computed exactly by MaxSAT (RC2) over the 8
dominating candidates per address. This is exact because replacing a point's non-active blocks by 111 keeps it in
every pattern containing it: P1 patterns fix those blocks to 111, and all other patterns fix only 1s there.
(3) A backtracking tiling solver runs independently. (4) It asserts h ≥ K and (h = K ⇔ tiling). With `full` it also
decides "|H| ≤ K" and "|H| ≤ K−1" over **all** 2^m points with a cardinality-constrained SAT, which does not use
the domination argument.

| command | output (last line) |
|---|---|
| `python3 subcube_nexp.py 2 60 1 2 full` | OK: 60 instances (tiling 15 / no 45); full 2^14-point SAT agrees on all (`atmostK = tiling`, `atmostK-1 = False`) |
| `python3 subcube_nexp.py 3 150 1 4` | OK: 150 instances (65 / 85) |
| `python3 subcube_nexp.py 4 80 2 4` | OK: 80 instances (27 / 53) |
| `python3 subcube_nexp.py 11 60 2 5` | OK: 60 instances (24 / 36), b up to 4, m up to 54 |
| `python3 subcube_nexp.py 5 20 3 3` | OK: 20 instances (6 / 14) |
| `python3 subcube_nexp.py 12 40 3 4` | OK: 40 instances (16 / 24) |
| `python3 subcube_nexp.py 13 6 4 3` | n = 4 (16×16 grid): only 1 instance finished within the 900 s cap (`n=4 d=2 b=1 m=20 |fam|=2753 NFA states=832 K=512 h=640 tiling=False`), and it agrees |

The full outputs are in `nexp/run_*.txt`. Typical lines: `n=3 d=1 b=1 m=18 |fam|=624 NFA states=692 K=128 h=160
tiling=False` and `n=1 d=3 b=2 m=27 |fam|=88 ... K=16 h=18 tiling=False`.

---

## 5. Theorem N2: consequences for filters and separation

**Theorem N2.** (a) SSO-PFDM-DEC with binary k is NEXP-complete. It remains NEXP-hard for acyclic SSO filters with
two observations and two colours.
(b) DISJOINT-SEP with binary k is NEXP-complete, already for acyclic NFAs, i.e. finite languages (a succinct form
of Gold's 1978 minimum-consistent-DFA problem).
(c) For SSO F, computing χ of the compatibility graph of Det(F) (cells joined when some string separates them) is
NEXP-hard. So the closure-free relaxation of min(F) is just as hard.
(d) Hence none of these problems is in PSPACE unless PSPACE = NEXP, and none is in EXP unless EXP = NEXP.
**Unconditionally**, none is in NP, because NP ⊊ NEXP (nondeterministic time hierarchy). With
poly-bounded k, (a) and (b) are NP-complete (pfdm.tex Cor. `cor:sso`; Gold 1978). So the binary encoding of k
alone causes the jump from NP to NEXP.

*Proof.* Membership: pfdm.tex Theorem `thm:nexp` for (a); for (b), guess the DFA and test L(A₁) ⊆ L(D) and
L(A₀) ∩ L(D) = ∅ on products, in exponential time.
* (a), 3 colours: apply Theorem B to (N, K) from Theorem N1 (𝓕 ≠ ∅; N is layered, so F_N is acyclic). Then
  tiling ⇔ h ≤ K ⇔ min(F_N) ≤ K·T + P_max + 2.
* (b): the separation version of Theorem B gives min_sep ∈ [hT+1, hT+P_max+2], with the same threshold.
* (a), 2 colours: apply Theorem C(i) to F_N (min_sep = min(F_N), since this is ≥ 3), then C(ii)
  (min(F′) = min_sep + 1, because o₁ is reachable).
* (a), 2 observations: apply the paper's exact alphabet reduction Bin (pfdm.tex Theorem `thm:B`:
  min(Bin(G)) = (|Y|+1)·min(G) + 1; it preserves acyclicity), with γ₀, γ₁ the two colours of F′. Bin preserves
  SSO: by pfdm.tex Lemma `lem:bin-reach`(b), every non-empty cell of Bin(G) is {[v,ι,j] : v ∈ S} for a cell S of
  G, or {X} or {X′}. Its colour is c(v) for j = 0 (monochromatic because S is), γ₀ for j ≥ 1, and γ₁ on X, X′.
* All maps are monotone affine in k, so the thresholds transform exactly.
* (c): the lower-bound half of Theorem B used only that members are independent and that every trie cell lies in a
  member. A colour class of the compatibility graph is a set of pairwise compatible cells, and for SSO its union is
  independent (Bad is a pairwise relation on vertices, Lemma 1.1). So χ ≥ hT + 3. Also χ ≤ min(F_N) ≤
  hT + P_max + 2, and the same threshold decides h ≤ K. ∎

**What N2 adds beyond the sibling tracks.** The NEXP-completeness in (a) and (b) is also claimed by `sso-hard`
(Theorems 1–5, including unambiguous automata) and by `semantics` (Theorem 1, Cor. 2), with direct reductions.
N2 is an **independent confirmation**. Part (c) and Theorem N1 locate the hardness in the closure-free covering
core, which the direct reductions do not show.

---

## 6. Superseded and withdrawn results

* **Old Theorem D (DP-hardness via a DNF-tautology gadget).** It is correct; refuters checked it on 368, 3000
  and 120 random DNFs. It is superseded twice: by refuter 1's PSPACE-hardness, and now by NEXP-hardness. It is
  kept only as a remark: the tautology gadget shows coNP-hardness of SUBCUBE-HIT with an explicit-sized
  description.
* **Refuter 1's PSPACE-hardness** (DFA-intersection prefix + the trie multiplier; `refute1/pspace.py gap 2 1000`).
  It is correct and was a real improvement over DP, but N2 supersedes it. Credit: refuter 1 (and refuter 2's
  `pspace_sketch.py`).
* **Old Corollary E ("covering-array barrier") is withdrawn as a barrier.** Since N2 shows NEXP-completeness, no
  PSPACE algorithm exists unless PSPACE = NEXP, and the soft barrier is moot. What remains true is an observation:
  with 𝓕_{t,m} the patterns with exactly t fixed entries (an O(tm)-state DFA), h(𝓕_{t,m}) = CAN(t,m;2). So
  covering-array numbers are SSO minima: CAN(t,m;2) = ⌊(min(F_{N_{t,m}}) − 3)/T⌋. N1 can be read as "covering arrays
  with automaton-specified required interactions are NEXP-hard to minimise". This is relevant to constrained
  combinatorial interaction testing, where the interactions to cover are given succinctly. I did not search the
  testing literature beyond arXiv, so this is a framing, not a claim of novelty over that literature.

---

## 7. Theorem A: an extremal bound (re-attributed)

**Theorem A.** For every SSO F, the maximal independent sets of Bad|_R form a closed independent cover, so
min(F) ≤ #MIS(Bad|_R) ≤ 3^{|R|/3}, compared with 2^{|R|} − 1 for the subset construction.
*Proof.* V₀ is independent (Lemma 1.1), so it lies in some MIS. For an MIS M, M·y is independent and contained in R
(Lemma 1.1), so it lies in some MIS. Lemma 1.2 and Moon–Moser complete the proof. ∎
*Lower bound family:* the ternary shift register (3m+3 vertices, 2 colours) has min = 3^m + 1. This was verified
for m = 1, 2 by my code (`extremal.py`) and by refuters 1–3 (`checkA.py`, `testA.py`, `thmA.py`).
*Prior work (refuter 3 found it):* Paull–Unger (1959) show that maximal compatibles always give a closed cover of
an incompletely specified machine. Jirásková–Pighizzini (Inform. Comput. 209, 2011) prove that converting an
n-state self-verifying NFA to a DFA costs exactly the Moon–Moser number g(n) ≈ 3^{n/3}, with matching witnesses.
I could not obtain that paper; the citation is confirmed indirectly through arXiv:1708.06466. Theorem A is the
extension of this bound from SV-NFA→DFA conversion to cover-based output simulation of SSO filters. If their
witnesses are as described, Theorem C(ii) turns them into SSO filters with n+2 vertices and min = g(n)+1, which
would sharpen my factor-3 tightness. I did not verify this transfer. The result is modest.

## 8. Proposition F: canonical forms fail (examples only)

(i) A deterministic 7-vertex filter: V = {0..6}, letters b, c, V₀ = {0}, colours (0,1,1,1,1,1,0), and edges 0c5,
5c4, 4b1, 1c6, 6b2, 2b4, 2c3, 3b0, 3c6. It has min = 4, and its unique 4-cover {2},{0,6},{1,3},{4,5} uses a
non-maximal set; every cover by maximal compatibles has ≥ 5 members. (ii) Quotients of Det(F) are not enough
(quotient minimum 8 > min = 7). (iii) min > χ = ω (5 > 4). All three are reproduced by refuters' code
(`refute1/checkF.py`, `refute2/testF.py`, `refute2/testF23.py`, `refute3/propF.py`). The phenomena are classical
(prime compatibles, Grasselli–Luccio 1965; cover filters, Zhang–Shell WAFR 2020). Only the explicit instances are
mine.

---

## 9. Prior work and searches

* arXiv export API, this round (`lit/arxiv_search.txt`, `lit/arxiv_search2.txt`; the API timed out or throttled on
  several queries, and only those listed as answered are evidence):
  * `subcube AND hitting` returned 4 results, all unrelated: the Hitting proof system, Schwartz–Zippel hitting
    sets, minors, minimal unsatisfiability.
  * `succinct AND "covering array"` returned 0.
  * `succinct AND "chromatic number"` returned 3, all unrelated.
  * `"covering array" AND constraints AND complexity` returned 1 (SeqTG, arXiv:2603.13963, an ILP test generator;
    no complexity result for automaton-specified interactions).
  * `separating AND DFA AND NFA` returned 3 (arXiv:0901.3763, 1704.07856, 2110.01279), on separability by language
    classes, not on minimal separating DFAs.
  * `NEXP AND "hitting set"` failed (API timeout).
* Earlier rounds: "separating DFA", "minimal separating" ∧ automata, "incompletely specified" ∧ minimization,
  "combinatorial filter", "covering array" ∧ automaton, "co-normal product" ∧ chromatic. Semantic Scholar returned
  HTTP 429 every time.
* Known relevant results: Gold 1978 and Angluin 1978 (min consistent DFA, NP-complete for explicit samples);
  Pfleeger 1973; Kupferman–Lavee–Sickert, ATVA 2021, arXiv:2107.01566 (separation by k-state DFAs, NP-complete for
  DFA inputs); Papadimitriou–Yannakakis 1986 (succinct problems); Fürer 1984 and van Emde Boas 1997 (Exp-Tiling).
* The sibling tracks `sso-hard` and `semantics` prove N2(a)(b) by other reductions (§5).
* I found no prior statement that hitting (or χ of the inconsistency graph of) an automaton-presented subcube
  family is NEXP-complete. Absence from keyword searches is not proof of novelty.

## 10. Honest assessment

**Significance.**
* For the filter community: SSO filters, where the specification is never ambiguous about the output, were the
  natural candidate for an easier subclass. With binary k they are as hard as the general problem
  (NEXP-complete), even acyclic, with 2 observations and 2 colours. Three tracks now reach this by independent
  routes, which makes the conclusion robust.
* My route adds a structural explanation: the hard part is a pure **covering/hitting** problem. The question is
  which deterministic states (points) to use so that every specification "cell" (subcube) is served. The
  dynamics plays no role. Practically, SAT/ILP methods built on the cover formulation are the right tool at
  poly-size budgets (NP). At exponential budgets, **unconditionally**, no polynomial-size certificate
  (polynomial in |F| and log k) checkable in polynomial time can exist. Such a scheme would put the problem in
  NP, and NP ≠ NEXP by the nondeterministic time hierarchy theorem.
* For automata and combinatorics: SUBCUBE-HIT, equivalently χ of a DFA-presented pattern-inconsistency graph, is a
  clean new NEXP-complete problem. Its inconsistency graphs are unions of only m bicliques (one per coordinate), so they have no
  induced matching larger than m, and yet colouring them is NEXP-hard.

**Weak points.**
* N2 is not new relative to the sibling tracks; only the route and parts (c)/N1 are.
* Theorem B is used as proved and refuter-verified. End-to-end machine checks through Theorem B are infeasible for
  the tiling instances: T > 3^{m+1}/2 with m ≥ 14.
* The Lean file covers the abstract gadget/budget core, not the Gray-code geometry or the automaton construction.
  Those are checked by code at n ≤ 4.
* The Jirásková–Pighizzini citation was not read directly.
* Approximation: the gap here is K vs K+1, with K exponential, so N1/N2 give no constant-factor inapproximability.
