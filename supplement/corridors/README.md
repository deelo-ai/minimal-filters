# State complexity of minimal estimators in corridors

> **Supports:** robotics paper Thm 6.1.
>
> **Read the paper first;** this is the working report behind it, written during the research rounds
> (see [`docs/PROCESS.md`](../../docs/PROCESS.md)). The `refute*/` subfolders hold the checking agents' reports.
>
> **Internal labels used below:** the corridor bound 2^(n−1) = Thm 6.1; `conjC` = [`../corridor-tightness-and-ring/`](../corridor-tightness-and-ring/).
>
> **Quick check** (from the repository root): `(cd supplement/corridors/v3 && python3 -B checkC.py 7)`

*Original title of the working report:* State complexity of minimal estimators (track `statecx`): final write-up

This file is self-contained. Earlier write-ups were `statecx.md` (session 1) and
`v2/statecx_v2.md` (session 2); they are not kept in this folder; superseded, see docs/PROCESS.md. New code for this session is in `v3/`; the Lean file is in
`lean/`. The session-1 scripts and their raw outputs are in `session1/` (run them from there). Commands below run from `supplement/corridors/v3`
unless stated otherwise.

## 0. Summary

`min(F)` is the least number of states of a deterministic filter that output-simulates `F`
(Zhang–Shell). The *subset construction* (track the belief state) always gives
`min(F) <= |Reach(F)| <= 2^n - 1`. The question is how much output freedom can save. All results
below concern *global localization*: the robot starts anywhere (`V0 = V`) and its actions and
events are deterministic.

| # | result | status |
|---|---|---|
| B* | **Full belief tracking is forced by rich reversible dynamics.** Let `n >= 4`, `V0 = V`, and suppose some two vertices have disjoint output sets. If the words of `F` realise every partial injection of rank `<= n-1`, then `min(F) = 2^n - 1`. The letters may be arbitrary relations, and no permutation is needed. | **proved** (§2). The key inequality, Lemma P, is machine-checked in Lean 4 (§2.4). |
| C | **Corridors save half.** Let the cells be linearly ordered and let every letter act as a *monotone* (non-decreasing) partial function. This covers moves with wall-stop or crash, conveyors, docking, and any sensing event "robot is in region `D`". Then `min(F) <= 2^{n-1}` for every start set and every output labelling, via an explicit estimator. | **proved** (§3); also checked by brute force on every monotone partial function for `n <= 7` |
| C' | Tightness of C. Within the class of C, the worst case is exactly `2^{n-1}` for `n <= 6`. It is attained by order-preserving partial injections (`POI_n`, `n <= 6`) and by pure sensing (`PId_n`, `n <= 5`). | exact SAT computation. Conjectured for all `n`. |
| P | Any simulator whose state is a function of the belief state needs `>= 2^{n-1}` states on the sensing-only filter (and so on unions of DFAs). | **proved** (§4.2) |
| R | **Rings do not save.** Take a ring of `n` cells with letters `a` = step forward and `b` = "slide from cell 1 to cell 0, impossible at cell 0" (the deterministic, injective `G_n`; these letters generate the orientation-preserving monoid `POPI_n`). Then `min(G_n) = 2^n - 1` for `4 <= n <= 8`, with two output colours or with identity colours, and the subset construction is the *unique* optimum for `n = 4, 5`. | exact SAT computation for `n <= 8`; reduction lemma proved (§5.2); conjecture for all `n` |
| L | Ring with rotation plus landmark sensing (`C_n ⋉ PId_n`): exact minima `1, 2, 4, 9, 21, 42, 85` for `n = 1..7`. This is strictly between `2^{n-1}` and `2^n - 1` for `n = 4..7`. | exact SAT computation (two independent encodings for `n <= 5`) |
| U | Unions of DFAs and the sensing-only filter: `min = 2^{n-1}` for `n <= 5`. All `n` remains a conjecture, with evidence. | upper bound proved (session 1, and again via C); lower bound computed for `n <= 5` |

The robotics message, stated carefully: for global localization with deterministic dynamics,
the cell topology decides whether a minimal estimator can beat belief tracking.

* **Corridor (linear order) with monotone dynamics.** There is always an estimator with
  `2^{n-1}` states. It tracks the belief set with its lowest cell replaced by the wall cell `0`,
  and it outputs the highest possible cell. Its size is `2^{n-1}`, half the subset automaton,
  and no estimator does better in the worst case for `n <= 6`.
* **Ring with orientation-preserving dynamics.** In the computed cases (`n <= 8`), two
  observations already force the full `2^n - 1`.

These are worst-case statements about specific families. They are not statements about typical
robots.

What did **not** succeed, stated plainly:

* the all-`n` lower bound `2^{n-1}` for unions of DFAs and corridors;
* the all-`n` two-letter bound `2^n - 1`.

Both are reduced to clean combinatorial conjectures and verified for small `n` (§4, §5).

---

## 1. Tools

**Filters.** `F = (V, V0, Y, τ, c)`. Here `post(S, y) = ∪_{v∈S} τ(v, y)`, and
`S·w = post(S, w)` for words. `Reach(F) = {V0·s ≠ ∅}`. Colour sets `c(v) ≠ ∅`, and
`C(S) = ∪_{v∈S} c(v)`.

**Lemma 1 (closed covers; session 1, Paull–Unger).** `min(F)` is the least size of a family `𝓑`
of non-empty subfamilies ("blocks") of `Reach(F)` with three properties:

* (B1) `V0` lies in a block;
* (B2) every block has a common colour, `∩_{S∈B} C(S) ≠ ∅`;
* (B3) for every block `B` and letter `y`, the family `B·y = {S·y : S ∈ B, S·y ≠ ∅}` is empty
  or lies inside a block.

For a simulator `D`, the blocks `Φ(q) = {V0·s : δ_D(s) = q}` satisfy (B2) and (B3). If
`K ⊆ Φ(q)`, then `K·w ⊆ Φ(δ(q,w))` for every word `w`.

**Lemma 1′ (down-closed form; exact).** `min(F)` is the least number of maximal elements of a
family `𝒢` of non-empty subfamilies of `Reach(F)` with four properties:

* (G1) `𝒢` is down-closed (closed under non-empty subfamilies);
* (G2) `{V0} ∈ 𝒢`;
* (G3) every member has a common colour;
* (G4) `K ∈ 𝒢` implies `K·y ∈ 𝒢` whenever `K·y ≠ ∅`.

*Proof.* (≤) The maximal elements of such a `𝒢` form a closed cover. `K·y` lies in `𝒢`, so it
lies below a maximal element. (≥) Let `D` be a simulator. Put
`𝒢 = {K ≠ ∅ : K ⊆ Φ(q), q reached}`. It satisfies (G1)–(G4). A maximal `K` satisfies
`K ⊆ Φ(q) ∈ 𝒢`, so `K = Φ(q)`, and distinct maximal elements come from distinct states. ∎

All exact solvers below encode Lemma 1′ (or Lemma 1). Candidate members are restricted to
families that are pairwise compatible and have a common colour, since every block is such a
family.

**Lemma M (monotonicity in the dynamics; new, elementary).** Let `F, F'` have the same `V`,
`V0` and `c`. Suppose every letter `y` of `F` has a word `w_y` of `F'` with
`post_F(S, y) = post_{F'}(S, w_y)` for all `S`. Then `min(F) <= min(F')`.

*Proof.* Take a closed cover `𝓑'` of `F'`. By induction, (B3) holds for words of `F'`, hence
for the letters of `F`. Intersect each block with `Reach(F) ⊆ Reach(F')` and drop empty blocks:

* (B1) and (B2) survive;
* (B3) survives, because `F`-images of `F`-reachable sets are `F`-reachable.

This gives a closed cover of `F` of size at most `|𝓑'|`. ∎

So enlarging the transition monoid (adding actions or events) never decreases `min`. Lower
bounds transfer upward and upper bounds transfer downward.

**Notation for monoids of partial injections on `n` points.**

* `I_n`: all partial injections.
* `I_n^{<n}`: those of rank `<= n-1`.
* `PId_n`: partial identities `id_D`, which are sensing events "robot is in `D`".
* `POI_n`: order-preserving partial injections of a line `0 < 1 < … < n-1`.
* `POPI_n`: orientation-preserving partial injections of a cycle.
* `C_n ⋉ PId_n = {rot^i ∘ id_D}`: rotation plus sensing.

Inclusions: `PId_n ⊆ POI_n ⊆ POPI_n ⊆ I_n` and `PId_n ⊆ C_n ⋉ PId_n ⊆ POPI_n`.

For a monoid `M`, write `μ(M)` for `min` of the filter with `V0 = V`, identity colours (the
estimator must name a possible cell), and a letter for each generator. With two colours the
value can drop. For `PId_n` with cell 0 red and all others blue, the minimum is 2 (for
`n = 3, 4`, `python3 poi.py pid 2c 4`), because the estimator only has to remember whether 0 is
still possible. Two-colour values are stated only where they were computed.

**Blocks are chains.** Suppose the words realise every partial injection `{x↦u, z↦v}` of rank 2,
or every restriction `id_{{x,z}}` and the colouring is the identity. Then any two incomparable
sets are incompatible: map `x ∈ S\T` and `z ∈ T\S` to `u` and `v` with disjoint colours. By
Lemma 1.1 of session 1, comparable sets are always compatible. So compatibility is exactly
comparability, and the members of `𝒢` are exactly chains.

---

## 2. Theorem B* (rich reversible dynamics force full belief tracking)

### 2.1 Statement

**Theorem B\*.** Let `n >= 4` and let `F` be any filter (letters may be arbitrary relations) with
`V0 = V`. Assume:

* for every partial injection `ψ` of `V` with rank `<= n-1` there is a word `w` with
  `post(S, w) = ψ(S)` for all `S`;
* some `u ≠ v` have `c(u) ∩ c(v) = ∅`.

Then `min(F) = 2^n - 1`. For `n = 2, 3`, the reduced filter `F_0` below has minima `2` and `6`
(computed), so in those cases `min(F) ∈ {2, 3}` and `{6, 7}` respectively.

This strengthens session 2's Theorem B in two ways. The full symmetric inverse monoid `I_n` is
replaced by its non-permutation part, so **no permutation needs to be realisable**. And the
letters need not be injective. Examples:

* Session 2's `U_n = (Z_n, V0 = V; a = n-cycle, b = (0 1), d = id_{V\0})`, three letters.
* Any filter whose letters include the generators of `I_n^{<n}`. As a semigroup, `I_n^{<n}` is
  generated by its rank-`(n-1)` elements; there are `n^2 (n-1)!` of them.

### 2.2 Proof

*Upper bound.* The subset construction gives `min(F) <= |Reach(F)| <= 2^n - 1`.

*Reduction.* Let `F_0` have the same `V`, `V0` and `c`, with one letter for each `ψ ∈ I_n^{<n}`.
By hypothesis and Lemma M, `min(F_0) <= min(F)`. So it suffices to prove `min(F_0) >= 2^n - 1`.
Let `M_0 = {1} ∪ I_n^{<n}` be the transition monoid of `F_0`.

*Step 0.* `Reach(F_0)` is every non-empty set: `V·id_S = S` for `S ⊊ V`.

*Step 1 (chains).* Members of any `𝒢` as in Lemma 1′ are chains. If `S, T` are incomparable,
take `x ∈ S\T`, `z ∈ T\S` and the rank-2 map `{x↦u, z↦v} ∈ M_0`. It sends `{S, T}` to
`{{u}, {v}}`, which has no common colour, contradicting (G3)–(G4).

*Step 2.* Fix `𝒢` as in Lemma 1′ for `F_0`, with `|max 𝒢|` minimal. It is down-closed, contains
`{S}` for every `S`, and is closed under `K ↦ K·ψ` for `ψ ∈ M_0`. Hence `min(F_0) = |max 𝒢|`.

*Step 3 (removing `V`).* Let `𝒢⁻ = {K ∈ 𝒢 : V ∉ K}`. It is down-closed and contains `{S}` for
every `∅ ≠ S ⊊ V`.

* *(3a) `𝒢⁻` is `S_n`-invariant.* Let `K ∈ 𝒢⁻` and `π ∈ S_n`. The top of `K` is not `V`, so pick
  `p ∉ top(K)`. The restriction `π|_{V\p}` has rank `n-1` and lies in `M_0`. It maps every
  member of `K` bijectively, so `K·π|_{V\p} = π(K)`, and `π(K) ∈ 𝒢⁻` because sizes are kept.
* *(3b) `max 𝒢⁻` is `S_n`-invariant.* If `K ∈ max 𝒢⁻` and `π(K) ⊊ L ∈ 𝒢⁻`, then by (3a)
  `π^{-1}(L) ∈ 𝒢⁻` and `π^{-1}(L) ⊋ K`, a contradiction.
* *(3c)* For `K' ∈ max 𝒢⁻`, choose `K ∈ max 𝒢` with `K ⊇ K'`. Then `K \ {V} ∈ 𝒢⁻` contains `K'`,
  so `K \ {V} = K'`. These `K` are distinct for distinct `K'`, and none of them is `{V}`. Hence

  `|max 𝒢| >= |max 𝒢⁻| + [{V} ∈ max 𝒢]`.  (1)

*Shapes.* A chain `S_1 ⊊ … ⊊ S_ℓ` with `S_ℓ ≠ V` has shape `λ = (λ_1, …, λ_ℓ; λ_0)`, where
`λ_i = |S_i \ S_{i-1}| >= 1` and `λ_0 = n - |S_ℓ| >= 1`. Its prefix sums are `p_j = |S_j|`.
`S_n` acts transitively on chains of a given shape. Fix a `p_j`-set `S`. The number of chains of
shape `λ` whose `j`-th member is `S` is

  `N_j(λ) = multinom(λ_1, …, λ_j) · multinom(λ_{j+1}, …, λ_ℓ, λ_0)`:

the first factor counts ordered splittings of `S`, the second those of `V \ S`. By (3b),
`max 𝒢⁻` is a union of whole shape classes. Call the set of these shapes `Λ`.

**Lemma P.** Let `λ` be a shape with all parts `>= 1`, `λ_0 >= 1`, `ℓ >= 2` and `n >= 4`. Then
`Σ_{j=1}^{ℓ} 1/N_j(λ) < 1`. For `ℓ = 1`, `N_1 = 1`.

*Proof.*

* A multinomial with `r` positive parts is at least `r!`: raising a part from `μ` to `μ+1`
  multiplies it by `(m+1)/(μ+1) >= 1`.
* Hence `N_j >= j!·(ℓ+1-j)!` and `1/N_j <= C(ℓ+1, j)/(ℓ+1)!`.
* For `ℓ >= 3`: `Σ_j 1/N_j <= 2^{ℓ+1}/(ℓ+1)! < 1`, since `2^m < m!` for `m >= 4`.
* For `ℓ = 2`, with shape `(a, b; c)`: `N_1 = C(b+c, b) >= max(b,c)+1` and
  `N_2 = C(a+b, a) >= max(a,b)+1`. Since `a+b+c >= 4`, one of `a, b, c` is `>= 2`, so one of
  `N_1, N_2` is `>= 3` and the other is `>= 2`. The sum is then `<= 1/2 + 1/3 < 1`. ∎

(The bound `j!(ℓ+1-j)!` is the tightening the refuters suggested over the earlier `j!(ℓ-j)!`.)

*Step 4 (charging).* For `K ∈ max 𝒢⁻` and `S ∈ K` at position `j`, put `w(K,S) = 1/N_j(shape K)`.
Then

  `|max 𝒢⁻| >= Σ_K Σ_{S∈K} w(K,S) = Σ_{∅≠S⊊V} #{λ ∈ Λ : |S| ∈ {p_j(λ)}}`.

The equality holds because each class in `Λ` contains exactly `N_j(λ)` chains through `S` at
position `j`, and a shape has `|S|` as a prefix sum at most once. Each inner count is `>= 1`,
because `{S}` lies below some maximal element. So `|max 𝒢⁻| >= 2^n - 2`. If some `λ ∈ Λ` has
`ℓ >= 2`, the first inequality is strict by Lemma P.

*Step 5 (the last state).*

* If some shape in `Λ` has `ℓ >= 2`, then `|max 𝒢⁻| >= 2^n - 1`, and we are done by (1).
* Otherwise every member of `𝒢⁻` is a single set. If `{V} ∈ max 𝒢`, then (1) gives
  `|max 𝒢| >= 2^n - 1`.
* If not, some maximal `K = {S, V}` with `∅ ≠ S ⊊ V`. Choose `x ∈ S` if `|S| >= 2`, and `x ∉ S`
  if `|S| = 1`. Then `K·id_{V\x} = {S\x ⊊ V\x}` is a 2-chain in `𝒢⁻`, which is impossible:
  * `S\x ≠ ∅`;
  * `S\x ≠ V\x`, since `S ≠ V`, or `n-1 >= 3 > 1 = |S|`.

So `|max 𝒢| >= 2^n - 1`. ∎

### 2.3 Computational confirmation

* `python3 rankn1.py 5` (letters: all rank-`(n-1)` partial injections, no permutation): minima
  `2, 6, 15, 31` for `n = 2..5`, both colourings.
* Session 2 and three independent refuter solvers confirm `min(U_n) = 2, 6, 15, 31` (`n <= 5`)
  and `U_6` UNSAT at 62.

### 2.4 Lean formalization of Lemma P

`lean/LemmaP.lean` (≈200 lines, Lean 4 `v4.38.0-rc2`, Mathlib `28937b8`). It has no `sorry`.
Axioms used: `propext`, `Classical.choice`, `Quot.sound` (`lean/audit_out.txt`).

* `mn l`: the multinomial as a product of binomials.
* `mn_spec`: `mn l · Π lᵢ! = (Σ lᵢ)!`, which shows `mn` is the multinomial.
* `mn_ge_factorial`: `r!` is at most a multinomial with `r` positive parts.
* `N a c j = mn (take j a) · mn (drop j a ++ [c])`.
* `lemmaP`: `Σ_{j=1}^{ℓ} 1/N_j < 1` for `ℓ >= 2`, positive parts, `c >= 1`, `n >= 4`.
* `lemmaP_one`: `N_1 = 1` for `ℓ = 1`.

Command, from `lean` with the toolchain on `PATH`:
`lake env lean ../supplement/corridors/lean/LemmaP_audit.lean`. It prints the axiom lines and no errors.

The counting argument of Steps 0–5 is **not** formalized; only Lemma P is.

---

## 3. Theorem C (corridors save half)

### 3.1 Statement and estimator

**Theorem C.** Let `V = {0 < 1 < … < n-1}`. Let every letter `y` act as a monotone partial
function `f_y` (that is, `x < x'` in `dom f_y` implies `f_y(x) <= f_y(x')`, and
`post(S,y) = f_y(S ∩ dom f_y)`). Then for every `V0` and every colouring, `min(F) <= 2^{n-1}`.

An explicit simulator:

* states: subsets `A ⊆ V` with `0 ∈ A`;
* start state: `A_0 = V0 ∪ {0}`;
* transition: `A ↦ f_y(A ∩ dom f_y) ∪ {0}`;
* output: any colour of `max A`.

*Invariant.* After any string `s ∈ L(F)` the belief state `B = V0·s` is an *upper segment* of the
current state `A`: `B = A ∩ [min B, n)`.

*Proof.* The invariant holds initially. Suppose `B = A ∩ [t, n)` with `t = min B`, and
`B' = f(B ∩ dom f) ≠ ∅`. Let `a* = min(B ∩ dom f)` and `A^f = f(A ∩ dom f)`. Then
`B' = A^f ∩ [f(a*), n)`:

* `⊆` holds by monotonicity.
* For `⊇`: take `b = f(a) ∈ A^f` with `b >= f(a*)`. If `a >= a*`, then `a ∈ B`. If `a < a*`,
  then `f(a) <= f(a*)`, so `b = f(a*) ∈ B'`.

Adding `0` does not change this, because `0 ∈ B'` forces `0 ∈ A^f`. So `B'` is an upper
segment of `A' = A^f ∪ {0}`. Finally `max B = max A`, so the output colour lies in
`C(B) = C(F, s)`. ∎

In closed-cover terms, the blocks are `B_A = {upper segments of A}` for `A ∋ 0`. Every non-empty
`S` is an upper segment of `S ∪ {0}`.

**Check.** `python3 checkC.py 7` builds the `2^{n-1}` blocks and verifies coverage, the common
element `max A`, and closure under *every* monotone partial function on `{0..n-1}`. That is
2, 8, 38, 192, 1002, 5336 and 28814 maps for `n = 1..7`. Output: `OK` for all.

### 3.2 Reading

The class includes:

* step left/right with crash or wall-stop;
* jumps `x ↦ min(x+k, n-1)`;
* "return to dock" (constant maps);
* every sensing event "robot is in region `D`" (`id_D` is monotone).

So a deterministic corridor robot with unknown start and arbitrary region sensors needs at most
`2^{n-1}` estimator states. The estimator tracks "the belief with its lowest cell replaced by the
wall cell 0" and reports the highest possible cell.

Without sensors, the left/right corridor needs exactly `n` states. All belief states are
intervals, and the right end-point evolves deterministically under both moves. The `n`
singletons are pairwise incompatible (`python3 ring.py line_LR id 5` gives `2, 3, 4, 5`).

### 3.3 Tightness (C′)

By Lemma M, the worst case over the class of Theorem C is at least `μ(M)` for every submonoid
`M ⊆ POI_n`. Exact SAT computations (Lemma 1′ encoding, `mu.py`):

| monoid | `n = 2` | 3 | 4 | 5 | 6 | command |
|---|---|---|---|---|---|---|
| `POI_n` (all rank-`(n-1)` OP maps as letters) | 2 | 4 | 8 | 16 | **32** | `python3 poi.py poi id 5`; `python3 single.py poi 6 id 31` → `UNSAT` (345 s) |
| `PId_n` (sensing only) | 2 | 4 | 8 | 16 | open (`<= 32`; runs did not finish, §8) | `python3 poi.py pid id 5` |

So within the class of Theorem C the maximum of `min` is exactly `2^{n-1}` for `n <= 6`.

**Conjecture C′.** `μ(PId_n) = 2^{n-1}` for all `n`. By Lemma M this would give
`μ(POI_n) = 2^{n-1}` and tightness of Theorem C, and also the unions-of-DFAs conjecture (§4).

---

## 4. Unions of DFAs and the sensing-only filter

### 4.1 Setting

The universal union filter of profile `(1, …, 1)` (session 1) is the sensing-only filter: `n`
one-vertex components, all restriction letters, `V0 = V`, identity colours. Its transition
monoid is `PId_n`, which is generated by the `n` deletions `id_{V\x}`.

Equivalently, a deterministic machine reads a stream of sets `D_1, D_2, …` and must always output
an element of `D_1 ∩ … ∩ D_t` (while it is non-empty). The value `2^{n-1}` is an upper bound,
by session 1's `{T, T∪u}` cover or by Theorem C.

### 4.2 Proposition P: belief-determined simulators need `2^{n-1}`

**Proposition P.** Let `F` have `V0 = V` and identity colours, and let its words realise every
deletion `id_{V\x}`. Let `D` be a simulator whose state after `s` depends only on the belief
state `V·s` (for example any quotient of the subset automaton). Then `D` has `>= 2^{n-1}`
states.

*Proof.* The blocks `Φ(q)` now partition `Reach(F)`, and they are chains (restriction to
`{x, z}` separates incomparable sets).

Suppose `S ⊊ T` lie in one block `B` with `|T \ S| >= 2`. Pick `x ≠ x'` in `T \ S`. By (B3),
`B·id_{V\x}` lies in the unique block containing `S`, which is `B`. So `T \ x ∈ B`, and likewise
`T \ x' ∈ B`. These two sets are incomparable, contradicting the chain property.

So any two members of a block differ in exactly one element, and a chain with this property has
at most 2 members. Hence the number of blocks is `>= (2^n - 1)/2`, that is, `>= 2^{n-1}`. ∎

So any improvement below `2^{n-1}` would need blocks that overlap. The optimal covers do
overlap: the corridor cover of §3 has heavy overlap. There are 1498 optimal covers at `n = 4`,
some with overlaps, and none is smaller than `2^{n-1}`.

### 4.3 Exact values and evidence for all `n`

* `n <= 5`: `min = 2^{n-1}`. Commands: `python3 poi.py pid id 5` (this session's solver,
  `k = 15` UNSAT at `n = 5`, 127 s). Session 2's `killdown.py` and two refuter solvers agree.
* `n = 6`: two runs at `k = 31`:
  * `python3 single.py pid 6 id 31`, the plain encoding, 7000 s limit;
  * `python3 pidsb.py 6 31 sb`, a chain encoding with one symmetry-breaking clause.

  The clause is sound. The problem is `S_n`-invariant, and some maximal chain contains `V`;
  renaming vertices makes that chain consist of initial segments `[0, p)`. On `n = 5`, `k = 15`
  it gives UNSAT in 46 s, against 127 s for the plain encoding. Neither finished (§8).
* Structural evidence (`n = 4`: 10498 closed covers of sizes 8–11 plus 200 random closed
  families; `n = 5`: 1400 families), from `indtest.py`, `h1.py` and `o0test.py`:
  1. Write `del_y` for the chains in `𝒢` that avoid `y`, and `lk_y = {L : L + y ∈ 𝒢}`. Both are
     valid families on `V\y`. For **every** family there is a vertex `y` with
     `|max 𝒢| >= |max del_y| + |max lk_y|`. This would prove the conjecture by induction, but
     the inequality **fails for some** `y` (the `{T, T∪u}` cover with `y = u`), and I could not
     find a rule that selects a good `y`.
  2. The inequality `Σ_{K ∈ max 𝒢} min(|K|, 2) >= 2^n - 2` held on all tested families. It is
     equivalent to `|max 𝒢| >= 2^{n-1} + ⌊(s-1)/2⌋`, where `s` is the number of maximal
     singleton chains.
  3. Negative findings that rule out simple proofs:
     * a capacity-2 assignment of sets to maximal chains containing them **fails** for 32 of the
       1498 optimal `n = 4` covers;
     * so does a matching of the pairs `{T, T∪x}` for some `x` (8 of 5992 tests);
     * the natural LP relaxation of Lemma 1′ has value 2 at `n = 3` and 1.6 at `n = 4`
       (`lp.py`).

---

## 5. Rings: two observations force full belief tracking (computationally)

### 5.1 The filter

`G_n`: `V = Z_n`, `V0 = V`, with two letters:

* `a`: `i ↦ i+1` (step around the ring);
* `b`: `0 ↦ crash`, `1 ↦ 0`, `i ↦ i` for `i >= 2` ("slide from cell 1 into cell 0; the event
  is impossible at cell 0").

Colours: two (cell 0 red, the rest blue) or the identity.

`⟨a, b⟩` is exactly `POPI_n`, the orientation-preserving partial injections of the cycle. The
counts of non-permutations are 137, 626, 2767 for `n = 4, 5, 6`. They match the formula
`1 + Σ_{k=1}^{n-1} k·C(n,k)^2` (`v2/checks.py`; refuter `checks3.py`). This is also the classical
fact that `POPI_n` is 2-generated (Fernandes); I cite it from memory.

### 5.2 A reduction lemma (proved)

**Lemma R.** Let `M` contain all rank-2 partial injections and all `id_{V\x}`, `V0 = V`, and two
disjoint colours. Let `𝒢` be as in Lemma 1′. Then either every member of `𝒢` is a single set
(so `𝒢` is the subset construction, with `2^n - 1` maximal elements), or `𝒢` contains every
2-chain `{x} ⊊ {x, y}`.

*Proof.* Suppose some member of `𝒢` is a chain of length `>= 2`. It contains a 2-chain
`{S ⊊ T}`. If `T = V`, apply `id_{V\x}` as in Step 5 of §2.2 to get a 2-chain `{S' ⊊ T'}` with
`T' ≠ V`. Then pick `p ∈ S'` and `q ∈ T' \ S'`. The rank-2 map `{p ↦ x, q ↦ y}` sends it to
`{{x}, {x,y}}`. ∎

So the two-letter conjecture is equivalent to this statement: *every `POPI_n`-closed family
containing all `{x} ⊊ {x,y}` has at least `2^n - 1` maximal elements.* Computed minima of such
families (`python3 forced.py G 4`, `python3 forced.py G 5`) are 16 and 36, against `2^n - 1` = 15
and 31.

### 5.3 Exact computation

A new solver, `chainorb.py`, uses three facts:

1. Blocks are chains. This is checked inside the solver: compatibility equals comparability.
2. `a` is a rotation, so `𝒢` and `max 𝒢` are rotation-invariant. Variables are taken per
   rotation orbit, and orbit sizes become weights in the cardinality bound.
3. Closure clauses are generated for *every* chain, not only orbit representatives, because `b`
   is not rotation-equivariant.

`orbsat.py` is an earlier version with the same idea. Both agree with `mu.py` (plain encoding):

* `G_4`, `G_5`, `G_6`, and the ring model at `n = 4, 5, 6`, in both directions (`k-1` UNSAT,
  `k` SAT);
* `python3 xval_orb.py 1 40` (random rotation-containing filters with random partial-injective
  letters and random colourings): `mismatches 0`.

| `n` | colours | `k = 2^n - 2` | time | command |
|---|---|---|---|---|
| 4, 5, 6 | 2 and id | UNSAT | <1 s | `python3 orbsat.py G n 2c k`, `python3 orbsat.py G n id k` |
| 7 | 2 | UNSAT | 23 s | `python3 orbsat.py G 7 2c 126` |
| 7 | id | UNSAT | 21 s | `python3 orbsat.py G 7 id 126` |
| 8 | 2 | UNSAT | 141 s | `python3 chainorb.py G 8 2c 254` (1 091 669 chains, 136 479 orbits) |
| 8 | id | UNSAT | 143 s | `python3 chainorb.py G 8 id 254` |

The `n <= 6` values were found independently by session 2 and by three refuters. `n = 7, 8` are
new: earlier runs did not finish in 25 minutes at `n = 7`. `n = 9` (about `1.4·10^7` chains) is
beyond this implementation's memory.

**Uniqueness.** `python3 popi_enum.py 4 15` and `python3 popi_enum.py 5 31` enumerate all closed
covers of size `<= 2^n - 1`. There is exactly one, the subset construction.

**Proposition R (computational).** `min(G_n) = 2^n - 1` for `4 <= n <= 8`, under both
colourings. Hence, for two observations and two colours, the maximum of `min` over `n`-vertex
filters is `2^n - 1` for `4 <= n <= 8`.

**Conjecture R.** `min(G_n) = 2^n - 1` for all `n >= 4`; equivalently, the forced-family
statement after Lemma R.

### 5.4 Ring with rotation and landmark sensing

Letters: `a` = rotation and `d = id_{V\{0}}` ("landmark not seen"). Adding `id_{{0}}`
("landmark seen") changes nothing (`ring.py rot+notzero+zero`). The monoid is `C_n ⋉ PId_n`.

| `n` | 1 | 2 | 3 | 4 | 5 | 6 | 7 |
|---|---|---|---|---|---|---|---|
| `min` | 1 | 2 | 4 | 9 | 21 | 42 | 85 |
| `2^{n-1}` | 1 | 2 | 4 | 8 | 16 | 32 | 64 |

Commands:

* `python3 ring.py rot+notzero id 5` (plain solver) gives `2, 4, 9, 21`.
* `python3 chainorb.py rot+notzero 6 id 41,42` gives UNSAT/SAT.
* `n = 4, 5` are also confirmed by `orbsat.py`.
* `n = 7`: `python3 chainorb.py rot+notzero 7 id 84` gives UNSAT (1592 s), and `... 85`
  gives SAT (26 s).

So adding a single rotation to sensing-only dynamics already breaks the corridor bound
`2^{n-1}`, but it does not force `2^n - 1`. I have no conjecture for the sequence `1, 2, 4, 9,
21, 42, 85`. (From `n = 5` on it is close to `2a(n-1)`; the ratio to `2^n` is about `0.66`.)

---

## 6. The landscape of `μ(M)`

All values below use `V0 = V` and identity colours. Two colours give the same values for
`POI_n` (`n <= 5`), `POPI_n` (`n <= 8`), `C_n ⋉ PId_n` (`n <= 5`) and `I_n` (`n <= 6`). They do
**not** give the same values for `PId_n`, where the two-colour value is 2.

| dynamics | monoid | `μ` for `n = 2..` | status |
|---|---|---|---|
| sensing only / unions of DFAs | `PId_n` | 2, 4, 8, 16 | `= 2^{n-1}` for `n <= 5`; `<= 2^{n-1}` for all `n` (proved) |
| corridor, OP maps | `POI_n` | 2, 4, 8, 16, 32 | `= 2^{n-1}` for `n <= 6`; `<=` proved (Thm C) |
| corridor, L/R moves only | `⟨L, R⟩` | 2, 3, 4, 5 | `= n` (proved, §3.2) |
| ring, rotation + sensing | `C_n ⋉ PId_n` | 2, 4, 9, 21, 42, 85 | exact for `n <= 7` |
| ring, OP maps (2 letters, `G_n`) | `POPI_n` | 2, 6, 15, 31, 63, 127, 255 | `= 2^n - 1` for `4 <= n <= 8` |
| all non-permutation partial injections | `{1} ∪ I_n^{<n}` | 2, 6, 15, 31 | `= 2^n - 1` for `n >= 4` (Thm B*) |
| all partial injections | `I_n` | 2, 6, 15, 31, … | `= 2^n - 1` for `n >= 4` (Thm B*) |

Since `μ` is monotone (Lemma M), the jump from `POI_n` (line) to `POPI_n` (cycle) is a jump from
`2^{n-1}` to `2^n - 1` (`n <= 6` and `n <= 8` respectively). The ring with rotation plus sensing
lies strictly between, at least for `n <= 7`.

---

## 7. Status of the earlier results after this session

* **Theorem B** (session 2) is subsumed by Theorem B\*. Its proof is unchanged except for
  (3a)/(3b), which now use rank-`(n-1)` restrictions of permutations instead of permutations.
  Lemma P is tightened and machine-checked.
* **Corollary A** (`min(W'_4) = 15`) is subsumed. `U_n` from Theorem B\* is a 3-letter,
  2-colour witness for every `n >= 4`. It is kept only as an exact-computation cross-check.
* **Proposition C** (two letters) is now confirmed for `n <= 8`, under both colourings, by a
  faster solver. Lemma R gives a proved reduction of the conjecture.
* **Unions of DFAs, `n = 5`.** The value `f_U(5) = 16` is an exact computation, not a proof:
  two independent encodings agree, and there is no DRAT certificate. The all-`n` lower bound
  remains Conjecture C′.

---

## 8. Runs that did not finish

* `PId_6` at `k = 31` (Conjecture C′ / unions of DFAs at `n = 6`):
  * the plain encoding (`single.py pid 6 id 31`) ran for about 83 minutes;
  * the symmetry-broken chain encoding (`pidsb.py 6 31 sb`) ran for about 22 minutes.

  Neither finished, and I stopped both when this session ended. The case `n = 6` is
  therefore **open**: only `min <= 32` is known, from the upper bound.
* `n = 9` for `G_n` was not attempted (memory).

Every other run reported in this file finished, with the answer stated.

---

## 9. Prior work and searches

* **Closed covers and incompletely specified machines.** Paull–Unger (1959); Grasselli–Luccio
  (1965).
* **Combinatorial filters and their minimization.** O'Kane–Shell; Saberifar et al. (JCSS 2017);
  Zhang–Shell (arXiv 2107.07111, 2204.00184, 2209.04567); Rahmani–O'Kane (2002.07153); and
  "Improper filter reduction" (1703.00812). I read the abstracts of the last four this session.
  None states lower bounds of the kind proved here.
* **Determinizing multiple-entry DFAs** (Veloso–Gill 1979; Holzer–Salomaa–Yu 2001, from memory,
  not re-verified online). Deterministic transitions with all states initial can need `2^n - 1`
  states for *language equivalence*. Theorem B\* is the analogue under *output freedom*, which is
  a stronger requirement on the witness. The novelty is robustness to don't-cares, not the
  number `2^n - 1`.
* **The monoids `POI_n` and `POPI_n`** (Fernandes; Catarino–Higgins). These are standard, cited
  from memory: their sizes, and the fact that `POPI_n` is generated by a rotation and one
  rank-`(n-1)` element.
* **arXiv API searches this session.** Queries:
  * `"combinatorial filter"` (9 hits, all listed above or unrelated);
  * `"multiple-entry" AND automata` (0);
  * `"k-entry"` (unrelated);
  * `"incompletely specified" AND automata` (0);
  * `"don't care" AND automaton` (1: ω-automata, unrelated);
  * `"partial injections" AND automata` (0);
  * `reversible AND "subset construction"` (2, unrelated);
  * `"state complexity" AND "partial permutation"` (0);
  * `"orientation-preserving" AND "partial injections"` (0);
  * `"output simulation"` (unrelated);
  * `"minimal filter" AND localization` (unrelated);
  * `"incompletely specified finite state machines"` (0);
  * `"subset construction" AND "lower bound" AND deterministic` (1, unrelated);
  * `"Moore machine" AND minimization AND nondeterministic` (0).

  Semantic Scholar returned HTTP 429 on every query, so that database was **not** checked. I
  found no statement of Theorems B\* or C, or of the corridor/ring dichotomy. This is weak
  evidence of novelty, not proof.

---

## 10. Hostile self-review

* **Lemma M.** It needs `post_F(S, y) = post_{F'}(S, w_y)` for *all* `S`, not only reachable
  ones. In Theorem B\* this is the hypothesis "the relation of `w` equals `ψ`". A word whose
  relation merely contains `ψ` would not do. As stated, the theorem is correct.
* **Theorem B\*, (3a).** `π|_{V\p}` maps `K` to `π(K)` only if every member of `K` avoids `p`.
  It does, because `p ∉ top(K)` and the top contains every member. Members keep their sizes, so
  no two collapse.
* **Theorem B\*, (3b).** It needs (3a) applied to `L`, which is in `𝒢⁻` by assumption.
* **Theorem B\*, Step 4.** The classes in `Λ` are entire `S_n`-orbits by (3b), and transitivity
  holds on chains of a shape, so the count of class members through `S` at position `j` is
  exactly `N_j`.
* **Theorem B\*, Step 1 with arbitrary relations.** Step 1 is applied to `F_0`, whose letters are
  partial injections, not to `F`.
* **Theorem C.**
  * `max B = max A` uses `B = A ∩ [min B, n)`.
  * If `f(A ∩ dom f) = ∅`, then `B'` is empty and the string leaves `L(F)`; the state is
    irrelevant.
  * Monotone but *non-injective* maps are covered by the `⊇` argument (the case `f(a) = f(a*)`).
  * Order-*reversing* maps are not covered, and the theorem does not claim them.
* **Proposition P** uses uniqueness of the block containing `S`, which holds exactly for
  belief-determined simulators. It says nothing about general simulators.
* **Lemma R** uses `id_{V\x}`. `POPI_n` contains it (the partial identity on `V\x` is
  orientation-preserving).
* **Solvers.** No DRAT certificates were produced. UNSAT answers rest on CaDiCaL and my
  encodings, with these safeguards:
  * the orbit encodings agree with the plain encoding in every overlapping case and on random
    instances;
  * the plain encoding agrees with session 2, three refuters' solvers, and a state-assignment
    encoding on hundreds of random filters (earlier sessions).

  One bug was caught during development and fixed: the first version of `orbsat.py` generated
  closure clauses only for orbit representatives and returned wrong SAT answers. The
  cross-validation exposed it.
* **Robotics claims.**
  * Theorem C is the most robot-relevant statement, and it is an *upper bound* (a
    construction).
  * Its tightness and the ring lower bounds are computational for small `n`.
  * Theorem B\*'s hypothesis (all partial injections of rank `<= n-1`) is not a natural motion
    model; it is a worst-case statement.

---

## 11. Files

* `v3/mu.py`: plain exact solver (Lemma 1′). Includes `reach`, `incompat` and `minimum`.
* `v3/orbsat.py`, `v3/chainorb.py`: rotation-orbit solvers.
* `v3/xval_orb.py`: cross-validation of the orbit solvers.
* `v3/fam.py`, `v3/models.py`, `v3/poi.py`, `v3/rankn1.py`: the filters.
* `v3/single.py`, `v3/ring.py`, `v3/t.py`: drivers.
* `v3/checkC.py`: verifier for Theorem C.
* `v3/forced.py`, `v3/popi_enum.py`: Lemma R data and uniqueness.
* `v3/enumopt.py`, `v3/indtest.py`, `v3/h1.py`, `v3/o0test.py`, `v3/hall*.py`, `v3/bmatch.py`,
  `v3/kill_*.py`, `v3/lp.py`: unions-of-DFAs evidence.
* `lean/LemmaP.lean`, `lean/LemmaP_audit.lean`, `lean/audit_out.txt`: the Lean formalization.
