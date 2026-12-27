# Tightness of the corridor bound, and the two-letter ring

> **Supports:** robotics paper Prop 6.2, Thm 6.3.
>
> **Read the paper first;** this is the working report behind it, written during the research rounds
> (see [`docs/PROCESS.md`](../../docs/PROCESS.md)). The `refute*/` subfolders hold the checking agents' reports.
>
> **Internal labels used below:** Theorem C* = Prop 6.2; Theorem R = Thm 6.3; `statecx` = [`../corridors/`](../corridors/).
>
> **Quick check** (from the repository root): `(cd supplement/corridor-tightness-and-ring && python3 -B ringcheck.py 4 300 1)`

*Original title of the working report:* Track conjC (round 2, revised after refutation): the corridor and ring conjectures of `supplement/corridors`

All code was written from scratch for this track and lives in this folder
(`supplement/corridor-tightness-and-ring`). Round-2 additions are in `r2/` and `lean/`.
Logs of the runs quoted below are in `logs/`. Unless a command says otherwise, it runs from this
folder. The round-1 write-up was `FINAL_round1.md` (not kept in this folder; superseded, see docs/PROCESS.md). The refuters' own code is in
`refute1/`, `refute2/` and `refute3/`; it is cited as independent cross-checks, and I did not write it.

Notation follows `supplement/corridors/README.md`:

* `min(F)` is the least size of a deterministic output-simulating filter.
* `μ(M)` is `min` for `V0 = V`, identity colours, and a letter for every element of the monoid `M`.
* Lemma 1′ (statecx): `min(F)` is the least number of maximal elements of a family `𝒢` of non-empty
  families of reachable sets with four properties:
  * (G1) `𝒢` is down-closed;
  * (G2) `{V0} ∈ 𝒢`;
  * (G3) every member of `𝒢` has a common colour;
  * (G4) `𝒢` is closed under `K ↦ K·y` for every letter `y`, and hence for every word.

  Lemma M (statecx): adding letters never decreases `min`.

## 0. Summary and changes since round 1

| # | statement | status |
|---|---|---|
| **R** | `min(G_n) = 2^n − 1` for every `n ≥ 4`, with two colours or identity colours. `G_n` is the ring with rotation `a` and slide `b`. | **Proved.** For `n ≥ 7` the proof is a hand-written counting argument (§1). Its finite part (`n = 7, 9`, plus every `n` from 7 to 20) is checked in **Lean** by kernel `decide`. For `n = 4, 5, 6` it is exact SAT with two independent encodings. **Novelty:** statecx already had `4 ≤ n ≤ 8` by SAT. What is new is the proof for every `n ≥ 9`, plus a computer-free proof for `n = 7, 8`. |
| R′ | Let `n ≥ 7` and `V0 = V`, and suppose two vertices have disjoint colour sets. If words realise every orientation-preserving (OP) partial injection of rank `≤ n−1`, then `min = 2^n − 1`. | **Proved** (§1). It generalises statecx's B\* (all partial injections) only for `n ≥ 7`. |
| **C\*** | `μ(POI_n) = 2^{n−1}`, i.e. Theorem C is tight, for **every `n ≤ 28` and for `n = 30`**. Round 1 had only `n ≤ 19` and `n = 21`. | **Computer-assisted proof.** This is not a Lean proof. The reduction to a finite inequality is proved by hand for all `n` (§2.2), including a **new hybrid bound HB** (§2.3). The finite inequality was checked by exhaustive branch-and-bound in two implementations of mine (Python and C), which visit identical node counts for `n ≤ 19`. Full enumeration without pruning was run for `n ≤ 12`. The old bound's failure counts at `n = 20, 22–25` match three refuters' independent C programs. |
| C\*, method limit | With HB added, the finite inequality still fails at `n = 29` (2,543,304 down-sets, min 267,451,297 < 2^28) and `n = 31` (23,221,732 down-sets, min 1,061,283,057 < 2^30). I did not run `n ≥ 32`. | Negative for the method only; the conjecture stays open at those `n`. |
| C′ (unions of DFAs, `PId_n`) | `μ(PId_n) = 2^{n−1}` | **Open for `n ≥ 6`.** What survives: <br>• the Projection Lemma (proved); <br>• the Purification Theorem (proved), giving `f(n) ≤ 2f(n−1)`; <br>• the unconditional bound `f(n) ≥ 2n·f(n−1)/(n+1)`, whose proof is now written out (§3.3). |
| Lemma Y | "every valid family has a `y` with `|ℳ| ≥ |max 𝒜_y| + |max ℬ_y|`" | **WITHDRAWN: it is false for `n = 3, 4, 5`.** Explicit counterexamples have sizes 4, 11 and 22 (§3.4), found by refuter 2 and re-verified with fresh code of mine. Restricted to families of size `< 2f(n−1)` it is just a restatement of C′(n). So the round-1 claim that C′ "reduces to a single lemma supported by the data" is **retracted**. |

**Corrections to round 1.**

1. At `n = 20` the old bound fails for **10,020** down-sets, with minimum **521,292**. Round 1 said
   "5 down-sets, 522,965"; the 5 was a report cap in `poibb.py`, and 522,965 was just one example.
   Further failure counts: 57,420 at `n = 22` (min 2,071,760); 1,144,582 at `n = 23` (min 4,056,234);
   2,722,756 at `n = 24`; 4,804,012 at `n = 25`.
2. The status "machine-checked" for C\* was wrong. It is a computer-assisted proof.
3. "Beats `C(n,⌊n/2⌋)` only for `n ≤ 12`" should read `n ≤ 13`.
4. The Purification correspondence now explicitly adjoins `{y}`.
5. "A general method for proving lower bounds" was overstated. The method is a finite relaxation, and
   it provably fails at some `n` (now `n = 29, 31`).
6. Lemma Y is withdrawn; see item 5 of the table.

What did not succeed, stated plainly:

* the `PId_n` conjecture for `n ≥ 6`; `f(6)` is still only known to lie in `[28, 32]`;
* the corridor conjecture for `n = 29` and for `n ≥ 31`;
* a Lean formalisation of anything beyond the finite numerical step of Theorem R.

---

## 1. Theorem R: rings need full belief tracking

### 1.1 Statement

`G_n`: cells `Z_n`, `V0 = V`, two letters.

* `a: i ↦ i+1`.
* `b: 0 ↦ ⊥, 1 ↦ 0, i ↦ i` for `i ≥ 2`. Here `⊥` means the move is impossible from that cell.

Colours are either two (cell 0 red, the rest blue) or the identity.

**Theorem R.** `min(G_n) = 2^n − 1` for all `n ≥ 4`.

Write OP for "orientation-preserving": a partial injection `ψ` of `Z_n` is OP if listing its domain in
cyclic order lists its image in cyclic order. `POPI_n` is the monoid of OP partial injections.

**Theorem R′.** Let `n ≥ 7` and let `F` be any filter with these three properties:

* `V0 = V`;
* two vertices `u ≠ v` have `c(u) ∩ c(v) = ∅`;
* for every OP partial injection `ψ` of rank `≤ n−1` there is a word `w` with `post(S, w) = ψ(S)` for
  all `S`.

Then `min(F) = 2^n − 1`.

### 1.2 The letters of `G_n` realise all OP partial injections (Lemma W)

This fact is classical: `POPI_n` has rank 2, generated by a rotation and one rank-`(n−1)` element
(V. H. Fernandes, *Comm. Algebra* 28 (2000); cited from memory, not re-checked online). It is checked
by brute force:

* `python3 gencheck.py 7` gives `|⟨a,b⟩| = |POPI_n|` for `n ≤ 7`, namely 7, 31, 141, 631, 2773, 12013
  (`logs/gencheck.txt`);
* the refuters' independent BFS extends this to `n ≤ 10` (`refute1/gen2.py`, `refute2/popigen2.py`),
  with `|POPI_n| = 1 + Σ_k k·C(n,k)²`. The proof only needs (P1) and (P2) below, so here is a self-contained argument.
Words are read left to right.

**(P1) Partial identities.** Put `c_p = a^{n−p} b a^p`. Then
`c_p: p ↦ ⊥, p+1 ↦ p`, and it fixes every other cell. So `c_p` slides the token in cell `p+1` into an
empty cell `p`. The word `c_0 c_1 ⋯ c_{n−2} a` equals `id_{V∖{0}}`:

* cell 0 is killed by `c_0`;
* cell `i ≥ 1` is moved to `i−1` by `c_{i−1}`, is not touched afterwards, and is moved back to `i` by
  `a`.

Conjugating by rotations gives every `id_{V∖{p}}`. Products of these give every `id_D` with
`D ≠ V`. (The explicit words were checked for `n ≤ 12`.)

**(P2) OP bijections.** Let `Y, X` be `k`-sets with `k ≤ n−1`, and let `ψ: Y → X` be OP. Think of
the elements of `Y` as tokens. Two kinds of moves are available.

* *Counter-clockwise move (ccw).* A token moves from `p+1` into an empty cell `p`. This is `c_p`. It
  kills only the empty cell `p` and fixes every other token.
* *Clockwise move (cw).* A token moves from `q` into an empty cell `q+1`. The word is: apply `a`,
  then slide every other token back by one with ccw moves. Process them in cyclic order starting from
  cell `q+2`.
  * There is no token at `q+2`, because `q+1` was empty before the rotation.
  * Hence each slide's target cell is empty: either it was empty before, or the previous token in
    that order has already left it.
  * No slide touches the moved token.

Now realise `ψ` in three steps.

1. Rotate so that cell `n−1` is empty, which is possible because `k ≤ n−1`. Slide the tokens, smallest
   first, by ccw moves into the block `{0, …, k−1}`. Cyclic order is kept.
2. Rotate the block so that the token destined for `x_s` sits at `x_s`. Here `x_s` is the image of
   the first token.
3. Spread the tokens to `X` by cw moves, last token first. Each target lies clockwise within the
   free arc, so no token passes another.

Every step is a partial injection that kills no token. So the composite word `w` satisfies
`post(S, w) = ψ(S)` for every `S ⊆ Y`. That is all the proof uses.

So `G_n` satisfies the word hypothesis of R′. For R′ itself, take the hypothesis as given. By
Lemma M it suffices to treat the filter `F_0` whose letters are exactly the OP partial injections of
rank `≤ n−1`, as in the reduction step of B\*.

### 1.3 Proof of R′ (and of R for `n ≥ 7`)

Fix `𝒢` as in Lemma 1′ for `F_0`, with `ℳ = max 𝒢`. The upper bound `2^n − 1` is the subset
construction.

* **Reach.** Every non-empty set is reachable, because `V·id_S = S`.
* **Chains.** Every member of `𝒢` is a chain. If `S, T` are incomparable, take `x ∈ S∖T` and
  `z ∈ T∖S`. A rank-2 partial injection `{x ↦ u, z ↦ v}` (in whichever order makes it OP; every rank-2
  partial injection is OP) sends `{S,T}` to `{{u},{v}}`. That family has no common colour, which
  contradicts (G3)–(G4).

  Conversely, every chain has a common colour, namely any colour of its bottom. So `𝒢` is any
  down-closed family of chains that contains all `{S}` and is closed under all letters.

Let `h` be the largest size of a *non-top* member of a chain in `𝒢`, with `h = 0` if every chain is a
single set. If `h = 0`, then `ℳ = {{S}}` and `|ℳ| = 2^n − 1`. Assume now `h ≥ 1`.

**(F1)** In any chain, every member other than the top has size `≤ h`. So a set of size `≥ h+1` is
the top of every chain that contains it.

**(F2)** For every `W` with `2 ≤ |W| ≤ min(h+1, n−1)` and every `x ∈ W`, the 2-chain `{W−x ⊊ W}`
lies in `𝒢`.

*Proof.*

1. By definition of `h`, some chain has a non-top member `U` with `|U| = h`, so
   `{U ⊊ W_0} ∈ 𝒢` for some `W_0 ⊋ U`.
2. Let `j = |W| − 1 ≤ h`. Pick `U' ⊆ U` with `|U'| = j` and `w_0 ∈ W_0 ∖ U`. Restrict by
   `D = U' ∪ {w_0}` (if `D = V` there is nothing to do). This gives `{U' ⊊ U'+w_0} ∈ 𝒢`.
3. Let `Y = U' + w_0`, so `|Y| = |W| ≤ n−1`. There is an OP bijection `ψ: Y → W` with `ψ(w_0) = x`:
   shift cyclically. It is a letter, and it maps the 2-chain to `{W−x ⊊ W}`. ∎

**(F3)** For `W` as in (F2), the `|W|` chains `{W−x ⊊ W}` lie in `|W|` *distinct* maximal chains,
because their lower sets are pairwise incomparable. So `c(W) ≥ |W|`, where `c(W)` is the number of
maximal chains containing `W`. Also `c(W) ≥ 1` for every `W`.

**Bound A** (when `h ≤ n−2`).

* Maximal chains with distinct tops are distinct.
* By (F1), each set `T` with `|T| ≥ h+1` is the top of all `c(T)` maximal chains containing it.

Hence

  `|ℳ| ≥ Σ_{|T| ≥ h+2} C(n,|T|)·1 + (h+1)·C(n, h+1) = 2^n − 1 + [ h·C(n,h+1) − Σ_{k=1}^{h} C(n,k) ]`.

**Bound B** (for `2 ≤ k ≤ min(h+1, n−1)`). A chain contains at most one `k`-set. So

  `|ℳ| ≥ Σ_{|W|=k} c(W) ≥ k·C(n,k)`.

**The inequality.** Put `m = ⌊n/2⌋`.

*Case `h ≤ m−2` (Bound A).* Use the ratio `C(n,k−1)/C(n,k) = k/(n−k+1) ≤ ρ := h/(n−h+1) < 1` for
`k ≤ h`. Then

  `Σ_{k≤h} C(n,k) ≤ C(n,h)·(n−h+1)/(n−2h+1) ≤ C(n,h)·(n−h+1)/5`,

since `n − 2h + 1 ≥ 5`. On the other side,

  `h·C(n,h+1) = C(n,h)·h(n−h)/(h+1) ≥ C(n,h)·(n−h)/2`.

Finally `(n−h)/2 ≥ (n−h+1)/5`, so the bracket in Bound A is `≥ 0`.

*Case `h ≥ m−1` (Bound B with `k = m`).* Here `2 ≤ m ≤ h+1` and `m ≤ n−1`. Two estimates are needed:

* `C(2m, m) ≥ 4^m/(2√m)`, by induction: the step is equivalent to `(2m+1)^2 ≥ 4m(m+1)`;
* `C(2m+1, m) = C(2m+2, m+1)/2 ≥ 2^n/(2√(m+1))`.

So `m·C(n,m) ≥ 2^n` when `n` is even and `m ≥ 4`, and when `n` is odd and `m ≥ 5`. This covers every
`n ≥ 10` and also `n = 8`.

*Small cases.* For `n = 7` and `n = 9`, `python3 ringbound2.py 200` evaluates `max(A,B)` for every `h`.
It fails only at `n ≤ 6`.

**Lean check (round 2).** `lean/RingBound.lean` defines A and B exactly as in `ringbound2.py`'s
no-permutation variant. It proves by kernel `decide` (no `native_decide`, no `sorry`) that
`max(A(h), B(h)) ≥ 2^n − 1` for every `7 ≤ n ≤ 20` and every `1 ≤ h ≤ n−1`. As a non-vacuity check it
also proves that the check fails at `n = 6`. Command:
`cd lean && lake env lean ../supplement/corridor-tightness-and-ring/lean/RingBound.lean`.
Output: `'ring_finite_7_20' does not depend on any axioms`, exit 0 (`lean/lean_output.txt`). So the
only computer-dependent step of the `n ≥ 7` proof is now kernel-checked. The analytic part for
`n ≥ 10` and the combinatorial lemmas F1–F3 are on paper only.

Refuters 1, 2 and 3 also evaluated `max(A,B)` independently for `n ≤ 300` (`refute1/rb.py`,
`refute2/ringnum.py`, `refute3/ringR.py`). They found failures only at `n ≤ 6`. The output is `norot failing (n,[h]) for n<=200: [(2,[1]), (3,[2]), (4,[2,3]),
(5,[3,4]), (6,[4,5])]` (`logs/ringbound2.txt`). The "norot" variant uses only `|W| ≤ n−1`, as R′
requires.

So `|ℳ| ≥ 2^n − 1` for every `n ≥ 7`. ∎

**`n = 4, 5, 6` (exact SAT, own encoding).** `satpopi.py` encodes Lemma 1′ for `G_n` with every
chain as a variable, closure under `a` and `b`, and a cardinality bound. The two colourings give the
same instance, because members are exactly chains in both. Results (`logs/popi_sat.txt`):

* `n = 4`: `k = 14` UNSAT, `k = 15` SAT;
* `n = 5`: `k = 30` UNSAT, `k = 31` SAT;
* `n = 6`: `k = 62` UNSAT (31 s), `k = 63` SAT.

These agree with two independent sources:

* refuter 2's own encoding (`refute2/ringsat.py`) gives 15, 31 and 63;
* statecx's solvers give the values for `n ≤ 8`.

**Novelty relative to statecx.** `min(G_n) = 2^n − 1` was already known by SAT for `4 ≤ n ≤ 8`. The
new content of Theorem R is:

* a proof for every `n ≥ 9`;
* a computer-free proof for `n = 7, 8`, apart from the kernel-checked arithmetic at `n = 7`;
* the OP-only hypothesis of R′.

**Cross-check of F1–F3 and of Bounds A and B on data.** `python3 ringcheck.py 4 300 1`, `… 5 300 2`
and `… 6 150 3` generate random `POPI`-closed chain families covering every `h`. No violations
(`logs/ringcheck.txt`).

### 1.4 Remarks

* The argument uses only transitivity: OP bijections can send any element of a `(j+1)`-set to any
  other. That is why it fails for corridors, where only order-preserving bijections are available,
  and for pure sensing (`PId_n`).
* Lemma R of statecx (a family is either the subset construction or contains every `{x} ⊊ {x,y}`) is
  the case `j = 1` of (F2).

---

## 2. Tightness of Theorem C (corridors) for `n ≤ 28` and `n = 30`

### 2.1 Statement

Let `F^POI_n` have:

* `V = {0 < 1 < … < n−1}`;
* `V0 = V`;
* identity colours;
* one letter for each order-preserving partial injection.

Every letter is a monotone partial function, so `F^POI_n` lies in Theorem C's class.
`python3 poigen.py 7` checks that the rank-`(n−1)` maps alone generate the same monoid, for `n ≤ 7`.
The proof below does not use this fact.

**Theorem C\*.** `min(F^POI_n) = μ(POI_n) = 2^{n−1}` for `1 ≤ n ≤ 28` and for `n = 30`. Hence for
these `n`, the maximum of `min(F)` over Theorem C's class (all start sets, all colourings) is exactly
`2^{n−1}`. The upper bound is Theorem C itself.

### 2.2 Reduction to a finite inequality (proved by hand for all `n`)

Fix `𝒢` as in Lemma 1′ for `F^POI_n`, and let `ℳ = max 𝒢`.

**Members are chains.** Suppose `S, T` are incomparable, with `x ∈ S∖T` and `z ∈ T∖S`. The
order-preserving rank-2 map on `{x, z}` sends `{S, T}` to two distinct singletons, which have no
common colour. This contradicts (G3)–(G4).

**Types.** A 2-chain `{U ⊊ U+w} ∈ 𝒢` has *type* `(b, a)`, where `b` is the number of elements of `U`
below `w` and `a = |U| − b`. Let `𝒯` be the set of types that occur.

* **(T1) `𝒯` is a down-set** of `{(b,a) ∈ N² : 1 ≤ b+a ≤ n−1}`. Restricting `{U ⊊ U+w}` to `U'' + w`
  with `U'' ⊆ U` is a partial identity, hence a letter, and it can lower `b` and `a` independently.
* **(T2) Each type acts on every set of the right size.** Suppose `(r, j−r) ∈ 𝒯` and `X` is any
  `(j+1)`-set. Then `{X − x_r ⊊ X} ∈ 𝒢`, where `x_r` is the element of `X` with exactly `r` elements of
  `X` below it. To see this, apply the unique order-preserving bijection from the witness `U+w` onto
  `X`; it is a letter.
* **(T3) Forced tops.** Let `S` be a non-top member of some chain. Pick `w` in the next member, outside
  `S`, and restrict to `S+w`. This gives a type `(r, |S|−r) ∈ 𝒯` for which gap `r` of `S` is non-empty.
  (Gap `r` is the set of cells strictly between the `r`-th and `(r+1)`-th elements of `S`; gap 0 lies
  below `min S` and gap `|S|` above `max S`.)

  Hence if every gap `r` with `(r, |S|−r) ∈ 𝒯` is empty, `S` is the top of every chain containing it.
  Call these sets *forced*, and write `FT(𝒯)` for the family of forced sets.

  Let `p_k = |{r : (r, k−r) ∈ 𝒯}|`. By stars and bars, the number of forced `k`-sets is
  `F_k := C(n − p_k, k − p_k)` for `k ≤ n−1`; this is 0 when `p_k = k+1`. For `k = n` it is `F_n = 1`.
* **(T4) Multiplicity.** Let `W` be any `k`-set with `k ≥ 2`. By (T2), `W` lies in the `p_{k−1}`
  two-chains `{W − x ⊊ W}`, one for each type at level `k−1`. These lie in pairwise distinct maximal
  chains, because a chain cannot contain two distinct `(k−1)`-sets. So `W` lies in at least
  `q_k := max(1, p_{k−1})` maximal chains. Put `q_1 = 1`. If `W` is forced, all of these chains have
  top `W`.

Each maximal chain has exactly one top and contains at most one `k`-set for each `k`. This gives three
bounds.

* **TB.** `|ℳ| ≥ TB(𝒯) := Σ_{k=1}^{n} q_k·F_k`. Maximal chains with forced tops of different sets are
  different chains, and by (T4) each forced `k`-set is the top of at least `q_k` of them.
* **B.** `|ℳ| ≥ B(𝒯) := max_{2≤k≤n} p_{k−1}·C(n,k)`.
* **HB (new in round 2).** For every `2 ≤ k ≤ n`,

  `|ℳ| ≥ HB_k(𝒯) := Σ_{j<k} q_j·F_j + q_k·C(n,k)`.

  *Proof.* Two kinds of maximal chains are counted.
  * The chains whose top is a forced `j`-set with `j < k`. There are at least `Σ_{j<k} q_j F_j` of
    them, by the TB argument restricted to those levels.
  * The chains that contain some `k`-set. There are at least `q_k·C(n,k)` of them: each `k`-set lies
    in at least `q_k` maximal chains, and no chain contains two `k`-sets.

  A chain of the first kind has all its members of size `≤ j < k`, so it contains no `k`-set. The two
  kinds are therefore disjoint. ∎

  Put `HB = max_k HB_k`. Since `q_k ≥ p_{k−1}`, HB dominates B. B is kept only for comparison with
  round 1.

So `μ(POI_n) ≥ min over down-sets 𝒯 of max(TB, B, HB)`. The value `2^{n−1}` is attained by
`𝒯 = {(b, 0)}`: then `p ≡ 1` and `TB = Σ_k C(n−1, k−1) = 2^{n−1}`. Therefore **Theorem C\* at `n` is
equivalent to `min_𝒯 max(TB, HB) ≥ 2^{n−1}`**, a finite statement.

### 2.3 The finite check

A down-set is determined by column heights:

* column 0 holds `(0, a)` for `1 ≤ a ≤ H_0`;
* column `b ≥ 1` holds `(b, a)` for `0 ≤ a ≤ H_b`, with `H_b = −1` meaning the column is empty.

The constraints are `H_1 ≤ max(H_0, 0)`, `H_b ≤ H_{b−1}` for `b ≥ 2`, and `b + H_b ≤ n−1`. The number
of down-sets is the Catalan number `C_{n+1} − 1`. This is confirmed by enumeration (`r2/poienum3.py`).

**Soundness of pruning.** Once columns `0..b` are fixed, `p_1, …, p_b` are final. So the following
quantities are final and only increase as `b` grows:

* the TB terms of levels `≤ b`;
* the B terms with `k−1 ≤ b`;
* `HB_{b+1}`, which uses only `p_1..p_b`.

The search therefore prunes a branch as soon as one of these partial values reaches `2^{n−1}`. This is
sound for counting leaves with `max(TB, B, HB) < 2^{n−1}`, and the minimum over such leaves is exact.

**Implementations.**

* `r2/poibb3.py` (Python) and `r2/poibb3.c` (C, `gcc -O2 -o poibb3 poibb3.c`) are mine. Mode `0` uses
  the round-1 bound `max(TB, B)`; mode `1` (`hyb`) adds HB.
* In `hyb` mode the Python and C versions visit identical node counts for every `n ≤ 19` (for example 1,068,960 at `n = 19`).
* In mode 0 the C node counts equal round-1 `poibb.py`'s, for example 1,232,623 at `n = 19` and
  6,803,839 at `n = 21`.
* In mode 0 the failure counts at `n = 20, 22, 23, 24` equal those of the refuters' independent C
  programs: `refute1/poibb.c`, `refute2/ddmin2.c` (row encoding) and `refute3/dsearch.c`.
* `r2/poienum3.py` enumerates every down-set for `n ≤ 12` with no pruning. It finds the exact minimum
  `min max(TB, B, HB) = 2^{n−1}`. For `n ≤ 7` it also checks the closed form of TB against a
  brute-force count over all sets and gaps, with 0 mismatches (`logs/poienum3.txt`).

**Results.** Commands: `cd r2 && ./poibb3 2 60 1` (`logs/poibb3_hyb.txt`; I stopped it during
`n = 32`), and `./poibb3 n n 0` for `n = 20..25` (`logs/poibb3_old_20_25.txt`).

| n | old bound `max(TB,B)`: bad down-sets (min) | with HB: bad down-sets (min) | target `2^{n−1}` |
|---|---|---|---|
| ≤ 19, 21 | 0 | 0 | — |
| 20 | 10,020 (521,292) | **0** | 524,288 |
| 22 | 57,420 (2,071,760) | **0** | 2,097,152 |
| 23 | 1,144,582 (4,056,234) | **0** | 4,194,304 |
| 24 | 2,722,756 (8,112,468) | **0** | 8,388,608 |
| 25 | 4,804,012 (15,600,900) | **0** | 16,777,216 |
| 26, 27, 28 | (refute2: fails at 26) | **0** (`n = 28`: 2.19·10⁹ nodes) | |
| 29 | | 2,543,304 (267,451,297) | 268,435,456 |
| 30 | | **0** (5.07·10⁹ nodes) | 536,870,912 |
| 31 | | 23,221,732 (1,061,283,057) | 1,073,741,824 |

So Theorem C\* holds for `n ≤ 28` and `n = 30`. An example of a failing heights vector at `n = 29` is
`5 5 5 5 5 4 4 3 3 2 2 2 1 1 1 1 1 0 0 0 0 0 −1 …`.

**Cross-check on real families.** `cd r2 && python3 poicheck3.py 4 300 11 1; python3 poicheck3.py 5 100
12 1; python3 poicheck3.py 4 200 13 3` generates random POI-closed families and computes each one's
true type set. It found 0 violations of (T1) and 0 violations of `|ℳ| ≥ max(TB, B, HB)`. Many families
meet the bound exactly (240 of 300, 58 of 100 and 105 of 200; `logs/poicheck3.txt`). The exact values
`μ(POI_n) = 2, 4, 8, 16, 32` for `n ≤ 6` from statecx agree.

**Why the method stops.** The bounds count only two things: forced tops, and chains through one
level. A down-set with `p_k ≈ 3`–`6` on the middle levels makes both `F_k` and `C(n,k)` contributions
too small. For `𝒯 = {(0,a)} ∪ {(b,0)} ∪ {(1,a)}`:

* the round-1 bounds are `TB = 3·2^{n−3}` and `B = 3·C(n,⌊n/2⌋)`, both `< 2^{n−1}` for `n ≥ 23`;
* HB repairs this particular `𝒯`: `HB_{⌊n/2⌋} ≈ 3·2^{n−4} + 3·C(n,⌊n/2⌋)`.

Other down-sets still defeat HB at `n = 29` and `31`. Covering them needs a finer count of chains
whose tops are not forced. Whether those type sets are realisable by small families is open.

---

## 3. The sensing-only filter `PId_n` (unions of DFAs)

### 3.1 Setting

Write `f(n) = μ(PId_n)`. A *valid family* is a set `ℳ` of chains of non-empty subsets of `V` with two
properties:

* every non-empty set lies in some member;
* for every `K ∈ ℳ` and every `D ⊆ V`, the restriction `K·D = {S ∩ D : S ∈ K} ∖ {∅}` lies inside some
  member.

Then `f(n)` is the least `|ℳ|`. We may assume `ℳ` is an antichain under inclusion.

For a chain `K` and an element `y`:

* `K^-` is the set of members of `K` that avoid `y`;
* `K/y = {S∖y : S ∈ K} ∖ {∅} = K·(V∖y)`.

Known values: `f(2), f(3), f(4), f(5) = 2, 4, 8, 16`. These come from statecx and from my `satpid.py`
(`n = 5`: `k = 15` UNSAT, 68 s with lex symmetry breaking). `f(2..4)` and the count of 1,498 optimal
`n = 4` families were re-derived by refuter 1's own encoding.

### 3.2 Projection Lemma and Purification Theorem (proved)

**Projection Lemma.** For every valid `ℳ` and every `y`, both of the following are valid families on
`V∖y`:

* `𝒜_y = {K^- : K ∈ ℳ, y ∉ bot K}`;
* `ℬ_y = {K/y : K ∈ ℳ, y ∈ top K}`.

*Proof.*

**Covering.**

* A set `S ⊆ V∖y` lies in some `K ∈ ℳ`. Since `S ∌ y`, we have `y ∉ bot K`, and `S ∈ K^-`.
* `S ∪ y` lies in some `K`. If `S ∪ y` is not the top, the top still contains `y`. So `y ∈ top K` and
  `S ∈ K/y`.

**Closure of `𝒜_y`.** Take `D ⊆ V∖y`.

* `K^-·D = K·D`, because `D` already removes `y`.
* `K·D` lies inside some `K' ∈ ℳ`.
* `y ∉ bot K'`: otherwise every member of `K'` would contain `y`, but `K·D` is non-empty and avoids `y`.
* Hence `K·D ⊆ K'^- ∈ 𝒜_y`.

**Closure of `ℬ_y`.** Take `D ⊆ V∖y`.

* `(K/y)·D = (K·(D ∪ y))/y`.
* Since `y ∈ top K`, the chain `K·(D ∪ y)` has a top containing `y`.
* That chain lies inside some `K'' ∈ ℳ`, whose top then contains `y`.
* Hence `(K/y)·D ⊆ K''/y ∈ ℬ_y`. ∎

So `|max 𝒜_y| ≥ f(n−1)` and `|max ℬ_y| ≥ f(n−1)` for every `y`.

**Purification Theorem.**

1. *`y`-pure families.* A valid family is `y`-pure if `y` lies in all or none of the members of each
   chain. Such a family is the same thing as a pair `(𝒫, 𝒬)` of valid families on `V∖y` with
   `𝒬 ⊑ 𝒫`, meaning every chain of `𝒬` lies inside a chain of `𝒫`. The correspondence is:
   * the chains avoiding `y` form `𝒫`;
   * each chain containing `y` is `{S ∪ y : S ∈ Q} ∪ {{y}}` for `Q ∈ 𝒬`.

   The set `{y}` is **adjoined to every such chain**. This keeps it a chain and covers the set `{y}`,
   and it does not change the count. So the size is `|𝒫| + |𝒬| ≥ 2f(n−1)`.

   Validity:
   * a restriction by `D ∌ y` sends a `y`-chain to `Q·D`, which lies in `𝒫` because `Q` lies inside a
     chain of `𝒫` and `𝒫` is closed;
   * a restriction by `D ∋ y` sends it to the `y`-chain of `Q·(D∖y)`.
2. *Purifying.* Let `ℳ` be valid. We have `ℬ_y ⊑ 𝒜_y`, because `K/y = K·(V∖y)` is a restriction, and
   it is covered by some `K'^-` as in the closure argument above. So
   `(𝒫, 𝒬) = (max 𝒜_y, max ℬ_y)` is a valid `y`-pure family of size `|max 𝒜_y| + |max ℬ_y|`.

**Consequence.** `f(n) ≤ 2f(n−1)`: take `𝒫 = 𝒬` optimal. This is the `2^{n−1}` upper bound again.

### 3.3 Unconditional bound `f(n) ≥ 2n·f(n−1)/(n+1)` (now written out)

**Lemma (defect).** Let `ℳ` be a valid antichain of chains. Then

  `Σ_{y∈V} ( |max 𝒜_y| + |max ℬ_y| ) ≤ (n+1)·|ℳ|`.

*Proof.* For each `y`, pick one witness chain for each element of `max 𝒜_y`: a `K ∈ ℳ` with
`y ∉ bot K` and `K^-` equal to that element. This gives an injection `α_y : max 𝒜_y → ℳ`. Define
`β_y : max ℬ_y → ℳ` in the same way. Then the left side equals
`Σ_y (|im α_y| + |im β_y|) = Σ_{K∈ℳ} c(K)`, where
`c(K) = |{y : K ∈ im α_y}| + |{y : K ∈ im β_y}|`.

Fix `K` with members `S_1 ⊊ … ⊊ S_m`, so `bot K = S_1` and `top K = S_m`. Split the `y`'s into three
cases.

* `y ∉ S_m`: `K ∈ im β_y` would need `y ∈ top K`, so only `α_y` can hit `K`. Contribution `≤ 1`.
* `y ∈ S_1`: `K ∈ im α_y` would need `y ∉ bot K`, so only `β_y` can hit `K`. Contribution `≤ 1`.
* `y ∈ S_m ∖ S_1`: contribution `≤ 2`, and it equals 2 only if `K^-` is maximal in `𝒜_y` (the
  "really bad" case).

**Claim.** In the really-bad case, `K = (S_1 ⊊ … ⊊ S_j ⊊ S_j ∪ {y})` with `j = m−1 ≥ 1`. So `y` is the
unique element of `S_m ∖ S_{m−1}`, and at most one `y` is really bad for `K`.

*Proof of the claim.*

1. `K/y = K·(V∖y)` lies inside some `K' ∈ ℳ`.
2. `K/y` is non-empty and avoids `y`. So `y ∉ bot K'` (as in the Projection Lemma), and
   `K/y ⊆ K'^- ∈ 𝒜_y`.
3. Always `K^- ⊆ K/y`: for `S ∈ K^-`, `S = S∖y`.
4. So `K^- ⊆ K/y ⊆ K'^-`. Maximality of `K^-` in `𝒜_y` forces `K^- = K/y`.
5. Let `j` be the number of members avoiding `y`. These form an initial segment `S_1..S_j`, and
   `j ≥ 1` because `y ∉ S_1`.
6. If `m ≥ j+1`, then `S_{j+1}∖y ⊇ S_j` must lie in `K^- = {S_1..S_j}`, so `S_{j+1}∖y = S_j`, that is,
   `S_{j+1} = S_j ∪ y`.
7. If `m ≥ j+2`, then `S_{j+2}∖y ⊋ S_{j+1}∖y = S_j`, because both sets contain `y` and are distinct.
   That set would then not be in `K^-`, a contradiction.
8. Hence `m = j+1`.

So `c(K) ≤ n + 1` for every `K`, which proves the lemma. ∎

**Theorem.** `f(n) ≥ 2n·f(n−1)/(n+1)`.

*Proof.* By the Projection Lemma, the left side of the defect lemma is `≥ 2n·f(n−1)`. ∎

Refuter 2 checked the defect inequality by SAT for `n = 3` (all `s ≤ 6`) and `n = 4` (all `s ≤ 15`)
(`refute2/lemX_sat.py`). Refuters 1 and 3 reconstructed the same proof independently.

**Numerical consequences.**

* `f(5) = 16` gives `f(6) ≥ ⌈192/7⌉ = 28`.
* By induction, `f(n) ≥ 3·2^n/(n+1)` for `n ≥ 5`.
* This beats the antichain bound `C(n,⌊n/2⌋)` exactly for `n ≤ 13`: at `n = 13` it gives
  1755.4 > 1716, at `n = 14` it gives 3276.8 < 3432. **Round 1 said `n ≤ 12`; that was wrong.**

Per-`y` form: `|ℳ| ≥ |max 𝒜_y| + |max ℬ_y| − r_y`, where `r_y` is the number of really-bad chains
for `y`. This holds because `|im α_y ∪ im β_y| ≤ |ℳ|` and the intersection consists of really-bad
chains.

### 3.4 Lemma Y: withdrawn (false for `n = 3, 4, 5`)

Round 1 proposed **Lemma Y(n)**: every valid `ℳ` has a `y` with `|ℳ| ≥ |max 𝒜_y| + |max ℬ_y|`.
Together with C′(n−1) it would give C′(n). It is **false** for `n = 3, 4, 5`:

| n | family (`ij` means `{i,j}`, `⊊` steps written as lists) | `|ℳ|` | `(|max 𝒜_y|, |max ℬ_y|)`, y = 0..n−1 |
|---|---|---|---|
| 3 | `[2,12] [1,01] [0,02] [012]` | 4 | (2,3) ×3 |
| 4 | `[0,02] [1,01] [2,23] [12] [012] [3,13] [03] [013] [023] [123] [0123]` | 11 | (5,7) ×4 |
| 5 | `[0,04] [1,01] [1,12] [2,23] [02] [012] [3,03,034] [3,13,013] [3,34,134] [3,0134] [023] [123] [0123] [4,14,124] [4,24,234] [4,34,134] [4,1234] [014] [024] [0124] [0234] [01234]` | 22 | (9,14) (10,14) (9,14) (11,12) (11,12) |

* The `n = 4` and `n = 5` families were found by refuter 2's SAT search (`refute2/lemY_sat.py`; it
  found none at `n = 4` for `s = 8, 9, 10, 12–16`).
* I re-verified all three with fresh code that does not reuse round-1 code (`r2/lemYcx.py`,
  `logs/lemYcx.txt`). The check covers validity under **all** restrictions `D`, the antichain
  property, and the absence of a good `y`.

Round 1 tested Lemma Y only on optimal `n = 4` families and on random samples, and missed these
counterexamples.

**Consequence.** The reduction "C′(n−1) + Y(n) ⇒ C′(n)" is still a correct implication, but its
hypothesis is false.

* If Y is restricted to families with `|ℳ| < 2f(n−1)`, it is equivalent to C′(n), given C′(n−1).
* The same holds if it is restricted to minimum-size families.

So **no reduction of C′ to a weaker lemma survives**. The round-1 sentence "reduces C′ to a single
exchange lemma supported by the data" is retracted.

### 3.5 Other negative results (confirmed by all three refuters)

* **The `min(|K|, 2)` strengthening is false.** `Σ_{K∈ℳ} min(|K|, 2) ≥ 2^n − 1` fails at `n = 4`. The
  family `0⊊01⊊012, 0⊊02⊊023, 0⊊03⊊013, 1⊊12, 2⊊23, 3⊊13, 123, 0123` is valid, has 8 chains, and has
  sum 14 (`logs/phi_counterexample.txt`; `satphi.py 4 phi 14` is SAT). Refuters 1, 2 and 3 confirmed it
  with their own checkers.
* **Pareto frontier at `n = 4`.** `|ℳ| + #(chains of length ≥ 2) ≥ 15` for `|ℳ| ≥ 9`, and `≥ 14` at
  `|ℳ| = 8` (`logs/pareto4.txt`).
* **The hereditary generalisation is false.** "`f(𝒮) ≥ |𝒮|/2` for every hereditary `𝒮`" fails. Take
  the 13 non-empty subsets of `{0,1,2,3}` other than `123` and `0123`. They have a 6-chain cover,
  `0⊊01⊊012, 0⊊02⊊023, 0⊊03⊊013, 1⊊12, 2⊊23, 3⊊13`, and no 5-chain cover (`satS.py`, `allS.py`,
  `all4.txt`; confirmed by refuters 1, 2 and 3).
* **Capacity assignments.** On all 1,498 optimal `n = 4` families, assigning sets to containing chains
  with capacity 2 per chain misses at most 1 set, and capacity 3 misses none (`logs/capc.txt`).
* **Machine-level split.** "Some `x` makes `R_1` and `R_2` disjoint" fails for many random machines
  (`machtest.py`; exact counts were not kept).

### 3.6 The `n = 6` SAT run

* `python3 satpid.py 6 31 lex` uses cadical 1.5.3, with lex-leader symmetry breaking on adjacent
  transpositions.
* It did not finish in about 25 minutes and I stopped it. I did not retry in round 2.
* Adding the implied constraints `|𝒞_{I,J}| ≥ f(n − |I| − |J|)` made the solver slower.
* **`28 ≤ f(6) ≤ 32` is all that is known.**

---

## 4. Literature and searches

* **`POPI_n` has rank 2**, generated by a rotation and one rank-`(n−1)` element (V. H. Fernandes,
  Comm. Algebra 28, 2000). **`POI_n` is generated by its rank-`(n−1)` elements** (Fernandes, about
  1997). Both are cited from memory and not re-verified online. Neither is needed: §1.2 gives a
  self-contained argument, and brute force covers `n ≤ 7` (mine) and `n ≤ 10` (refuters).
* **arXiv API.** The query `"combinatorial filters"` returned the Zhang–Shell and Rahmani–O'Kane
  papers. 2107.07111 shows only a super-polynomial gap, and 2204.00184 is about hardness; neither
  states bounds of this kind. A query for `"orientation-preserving" AND "partial injections"` returned
  nothing relevant. Refuter 3's searches (`refute3/arxiv_search.txt`) found no prior statement.
* **Semantic Scholar** returned HTTP 429 on every query in round 1, so it **was not checked**.

I found no prior statement of Theorems R, R′ or C\*. This is weak evidence of novelty.

## 5. Hostile self-review (round 2)

**Theorem R**

* The analytic argument was re-derived line by line by three refuters, none of whom found a gap. The
  arithmetic for `n = 7` and `n = 9` is now kernel-checked in Lean.
* Step 3 of Lemma W (P2), "spread the tokens by cw moves, last token first", is written informally.
  The conclusion is the classical Fernandes theorem, and brute force covers `n ≤ 10`, so I regard this
  as presentational. A fully formal word construction is not given.
* For `n = 4, 5, 6`: two independent SAT encodings agree, but there are no DRAT certificates.

**Theorem C\***

* Status is **computer-assisted**, not Lean.
* The reduction (T1)–(T4), TB, B and HB is on paper. Three refuters checked T1–T4 and TB/B; HB is new
  in round 2 and has not been refereed by anyone else. Its proof is three lines (§2.2): chains whose
  top has size `< k` cannot contain a `k`-set.
* Pruning soundness: every pruned quantity is a final prefix term that only increases.
* The new range `n ∈ [20, 28] ∪ {30}` rests on my C program, cross-checked as follows:
  * against my Python version (identical node counts in hyb mode for `n ≤ 19`);
  * through mode 0, which reproduces three independent refuter programs' failure counts at
    `n = 20, 22, 23, 24`;
  * against full enumeration for `n ≤ 12`.
* Weak point: the HB term itself has no second implementation in another person's code.
* `u64` arithmetic cannot overflow for `n ≤ 31`: `C(31,15) ≈ 3·10^8`, `q ≤ 32`, and sums stay below
  `n·2^n·32 < 2^47`.

**`PId_n`**

* Lemma Y was a real error of overclaiming in round 1. It was tested only on optimal families and
  random samples, and it is false. It is withdrawn.
* The defect lemma now has a written proof.
* Nothing in §3 proves C′ for any new `n`.

## 6. Files

* **Ring:**
  * `gencheck.py`, `popi.py`, `satpopi.py`, `ringbound.py`, `ringbound2.py`, `ringcheck.py`;
  * `popi3.py`, `popi4.py`, `popi5.py` (exploration);
  * `lean/RingBound.lean` and `lean/lean_output.txt`.
* **Corridor:**
  * round 1: `poi.py`, `poigen.py`, `poibound.py`, `poienum.py`, `poibb.py`, `poibb2.py`, `poidp.py`,
    `xcheckTB.py`, `poicheck.py`;
  * round 2: `r2/poibb3.py`, `r2/poibb3.c`, `r2/poienum3.py`, `r2/poicheck3.py`.
* **Unions of DFAs:**
  * `lib.py`, `split.py`, `ab.py`, `rbad.py`, `satphi.py`, `getex.py`, `pareto.py`;
  * `enumopt4.py` (with `opt3_4.pkl` and `opt4_8.pkl`);
  * `lemtest.py`, `ruletest.py`, `rule3.py`, `capc.py`, `testab*.py`, `testH.py`, `testsplit.py`,
    `rnd_test*.py`, `machtest.py`, `satS.py`, `allS.py`, `satpid.py`;
  * round 2: `r2/lemYcx.py`.
* **Logs:** `logs/*.txt`. New in round 2: `poibb3_hyb.txt`, `poibb3_old_20_25.txt`, `poienum3.txt`,
  `poicheck3.txt`, `lemYcx.txt`.
* **Round-1 write-up:** `FINAL_round1.md` (not kept in this folder; superseded, see docs/PROCESS.md).
