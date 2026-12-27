# Theorem A: exact minimal estimators for anonymous undirected detectors in corridor-with-offices worlds

Round 2 version. It replaces Proposition A of round 1, `propA_round1.md` (not kept in this folder; superseded, see docs/PROCESS.md). Round 1
proved only "pair ⇒ min = 2" for ring/line corridors with single-door offices. This version proves
a **complete classification, min(F) ∈ {1, 2, 3}**, for a much more general family. Parts 1 and 2
are machine-checked in Lean 4 + Mathlib (`lean/PropA.lean`): the pair case, both lower bounds, and
the validity of the 3-state estimator D3. Part 3 and the existence of a shortest odd walk pair
(a one-line minimum argument) are on paper only.

## Setting (generalised corridor-with-offices world)

- **Regions.** The regions are segments Σ and offices O, both finite.
- **Corridor doors.** Doorways of type `c` join two segments. They form an arbitrary undirected
  multigraph G on Σ, which may be disconnected and may have isolated segments, parallel doors or
  self-loops.
- **Office doors.** Doorways of type `o` each join one segment and one office. An office may have
  several `o`-doors, and a segment may have several offices. Offices have no `c`-doors.
- **P.** P ⊆ Σ is the set of segments with at least one `o`-door, the "office segments".
- **Sensing** is anonymous and undirected. A crossing reports only `c` or `o`.
- **Start and task.** The start is unknown (V0 = Σ ∪ O). The task is the identity task: report a
  region consistent with the history.
- **Notation.** V(s) is the belief after history s; post(S, y) is the y-successor set. Write
  N(S) := post(S, c), the c-neighbours of S ∩ Σ, and M(S) := post(S, o). min(F) is the
  Zhang–Shell minimum: the number of states of a smallest deterministic estimator whose answer
  after every s ∈ L(F) lies in V(s).
- **Totality.** We may take estimators total. If V(s) = ∅, then V(sw) = ∅ for all w, so
  transitions outside L(F) are unconstrained.

**Theorem A.**
1. If some c-door joins two office segments (possibly the same one, via a self-loop), then
   min(F) = 2.
2. Otherwise, if some office segment has a c-door, then min(F) = 3.
3. Otherwise:
   - min(F) = 2 if P ≠ ∅ and G has at least one c-door;
   - min(F) = 1 if P = ∅ or G has no c-door.

So with anonymous two-way detectors, **every** corridor-with-offices building, of any size and
any corridor graph, has a minimal estimator with at most 3 states. Which value occurs is decided
by one local feature: whether two office segments are adjacent.

## Preliminaries

- **(P1)** For k ≥ 1, V(o^k) = P ∪ O_d, where O_d is the set of offices with an `o`-door.
  The o-relation is symmetric with domain P ∪ O_d.
- **(P2)** After a `c` the belief contains only segments: offices have no c-door.
- **(P3)** M maps segments into offices and offices into P.
  - If x ∈ S ∩ P and m is an office of x, then m ∈ M(S) and x ∈ M(M(S)).
  - If W ⊆ Σ, then M(W) ⊆ O and M(M(W)) ⊆ P.
- **(F1) Back-and-forth.** If x ∈ N^j(S) and x has a c-door x–y, then x ∈ N^{j+2}(S): go
  x → y → x. Every element of N^j(S) with j ≥ 1 has a c-door.
- **(F2) Walk symmetry.** y ∈ N^r({x}) iff x ∈ N^r({y}): reverse the walk.

## Part 1: a pair gives min = 2 (Lean: `PropA.parEst_valid`, `PropA.lb2`)

Let a, b ∈ P be joined by a c-door (a = b allowed). Let ma ∈ M({a}) and mb ∈ M({b}).

**Self-sustaining lemma** (Lean: `PropA.selfsust`). For every history s:
- (S) if V(s) contains a segment, then a, b ∈ V(s);
- (O) if V(s) contains an office, then ma, mb ∈ V(s).

*Proof.* Induction on s. At s = ε, V = everything.

Step by `c`. Suppose V(sc) contains a segment x. Then x came from a segment y ∈ V(s) by a c-door.
By (S) for s, a, b ∈ V(s). Then b ∈ V(sc), from a, and a ∈ V(sc), from b. V(sc) contains no
office, by (P2).

Step by `o`.
- If V(so) contains a segment x, it came from an office y ∈ V(s). By (O) for s, ma, mb ∈ V(s),
  hence a, b ∈ V(so).
- If V(so) contains an office x, it came from a segment y ∈ V(s). By (S) for s, a, b ∈ V(s),
  hence ma, mb ∈ V(so). ∎

**Estimator D2.**
- States: 0 and 1, with start 0.
- Transitions: δ(·, c) = 0 and δ(q, o) = 1 − q.
- Outputs: state 0 answers a; state 1 answers ma.

The state is the parity of the trailing `o`-run.

*Correctness* (Lean: `PropA.correct`) is by induction on s, showing that if V(s) ≠ ∅ then the
answer lies in V(s).
- s = ε: trivial.
- s = s'c: V(s) contains a segment, so a ∈ V(s) by (S).
- s = s'o, with V(s'o) ≠ ∅, so V(s') ≠ ∅.
  - If the parity of s' is 0, then a ∈ V(s') by the induction hypothesis, and ma ∈ V(s'o).
  - If the parity of s' is 1, then ma ∈ V(s'), and a ∈ V(s'o) by symmetry.

Note that no parity lemma is needed. ∎

*Lower bound* (Lean: `PropA.lb2`). The histories c and co are in L(F).
- V(c) ⊆ Σ and contains a.
- V(co) ⊆ O and contains ma.

The two beliefs are disjoint, so a valid estimator cannot send c and co to the same state.
Hence min ≥ 2. ∎

## Part 2: no pair, but an office segment with a c-door, gives min = 3

**Lower bound** (Lean: `PropA.lb3`). Let p ∈ P have a c-door p–q and an office mp. Consider the
histories coo, co and cooc.
- **Beliefs.**
  - V(co) ⊆ O and contains mp.
  - V(coo) ⊆ P and contains p.
  - V(cooc) ⊆ N(P) and contains q.
- **No pair** means N(P) ∩ P = ∅.
- **Disjointness.** The three beliefs are therefore pairwise disjoint: offices, office segments,
  and segments without offices.

Any valid estimator must send the three histories to three distinct states. ∎

**Upper bound: estimator D3.** Let r* be the least odd r such that some walk of length r in G
joins two (possibly equal) office segments. Set r* = ∞ if no such walk exists; with no pair,
r* ≥ 3.
- If r* < ∞, choose p, p' ∈ P joined by a walk of length r*. By (F2) the walk runs both ways.
  Both p and p' have c-doors.
- If r* = ∞, let p = p' be any office segment with a c-door.

Fix a c-neighbour q of p and an office mp of p. D3 has three states:

| state | answer | on `c` | on `o` |
|---|---|---|---|
| Y (start) | p | Z | X |
| Z | q | Y | X |
| X | mp | Z | Y |

By induction on runs, D3's state after s is as follows:
- Y if s = ε;
- if s ends with a `c`-run of length r: Z when r is odd, Y when r is even;
- if s ends with an `o`-run of length k: X when k is odd, Y when k is even.

From X, `c` goes to Z. That case only occurs after an initial odd `o`-run, because otherwise
V ⊆ O and `c` is impossible.

**Key lemma (K).** Let A ⊆ P with p, p' ∈ A. Let r ≥ 1, and let W = N^r(A).
- (a) If r is even, then p, p' ∈ W.
- (b) If r is odd, then q ∈ W.
- (c) If r is odd and W ∩ P ≠ ∅, then p, p' ∈ W.

The same holds for A = Σ, the start block.

*Proof.*
- (a) By (F1), since p and p' have c-doors.
- (b) q ∈ N(A), and q has the c-door to p, so (F1) applies.
- (c) Some odd walk of length r goes from A ⊆ P into P, so r ≥ r*. In particular r* < ∞.
  We have p ∈ N^{r*}({p'}). Since p has a c-door, (F1) applied (r − r*)/2 times gives
  p ∈ N^r({p'}) ⊆ W. Symmetrically, p' ∈ N^r({p}) ⊆ W.
- For A = Σ: each of p and p' has a c-neighbour, so p, p' ∈ N(Σ). By (F1), p and p' lie in
  N^r(Σ) for every r ≥ 1. ∎

**Anchor invariant (J).** Call a history an *anchor* if it is ε, or o^k, or ends with an
`o`-run of even length ≥ 2 that follows a `c`. Let s be an anchor with s ∈ L(F), and let
A(s) := V(s) ∩ Σ. Then one of the following holds:
- A(s) = Σ, when s = ε;
- A(s) = P, when s = o^k with k ≥ 1, by (P1);
- A(s) ⊆ P and p, p' ∈ A(s), when s = u c^r o^k with r ≥ 1 and k ≥ 2 even.

*Proof* by induction on the number of runs. Take the third case and let u be the preceding
anchor. Its block is either ε, or o^j, or an even o-run after a `c`. An odd o-run after a `c`
leaves V ⊆ O and cannot be followed by `c`.

By the induction hypothesis, A(u) is Σ, or P, or a subset of P containing p and p'. Let
W = N^r(A(u)). Since s ∈ L(F), the next `o` is possible, so W ∩ P ≠ ∅. By (K a) and (K c),
p, p' ∈ W. By (P3), each double `oo` keeps p and p' and lands inside P, so A(s) = V(s) ⊆ P
contains p and p'. ∎

**Correctness of D3.** Let s ∈ L(F).
- **s = ε, state Y.** p ∈ V0.
- **s = u c^r, r ≥ 1.** Since u·c ∈ L(F), u is an anchor, and A(u) is Σ, P, or a subset of P
  containing p and p'. V(s) = N^r(A(u)).
  - r even: state Y, and p ∈ V(s) by (K a).
  - r odd: state Z, and q ∈ V(s) by (K b).
- **s = o^k.** V(s) = P ∪ O_d, which contains both p and mp.
- **s = u c^r o^k, r, k ≥ 1.** Let W = V(u c^r). Since u c^r o ∈ L(F), W ∩ P ≠ ∅. By (K a) or
  (K c), p ∈ W. The o-steps then alternate p → mp → p.
  - k odd: state X, and mp ∈ V(s).
  - k even: state Y, and p ∈ V(s).

Hence D3 is valid and min(F) ≤ 3. ∎

**The choice of p matters.** With p chosen as a non-minimiser of the shortest odd walk, D3 can
fail. `r2/scheme_all.py` runs over all 7 502 connected single-door worlds with at most 5
segments: D3 works for every choice of p in 7 442 of them and fails for some p in 60. In the
first listed failures, the failing p has shortest odd walk 5 while the minimiser has 3. The
r*-choice of p is never wrong (below).

## Part 3: no office segment has a c-door

Then a `c` never reaches P, and after any `o` the segments in the belief are in P, which have no
c-door. So L(F) consists of o^k (k ≥ 0) and c^r (r ≥ 1).
- V(o^k) = P ∪ O_d.
- V(c^r) = S1, the non-isolated segments: N(Σ) = S1 = N(S1).

If P ≠ ∅ and S1 ≠ ∅, then V(c) and V(o) are disjoint, since S1 ∩ P = ∅ and S1 contains no
office. So min ≥ 2. The 2-state estimator "answer p ∈ P at the start and after `o`; answer some
x ∈ S1 after `c`" is valid.

Otherwise:
- if P = ∅, then L = c*, and a fixed x ∈ S1 is always valid (or anything is valid if S1 = ∅);
- if S1 = ∅, then L = o*, and a fixed p ∈ P is always valid.

In both cases min = 1. ∎

## Evidence (own code, from scratch: `r2/`)

| check | command | result |
|---|---|---|
| Lean 4 + Mathlib: `selfsust`, `correct`/`parEst_valid` (D2 valid), `lb2`, `lb3`, `D3_valid` (D3 valid, given hypothesis H), `H_of_min`/`H_of_none` (H holds for the shortest-odd-walk choice) | `cd …/formal && lake env lean …/robot-case/lean/PropA.lean` | compiles; no `sorry`; axioms ⊆ {propext, Classical.choice, Quot.sound}; `lb2`, `lb3` use none (`lean/lean_output.txt`) |
| Full classification vs exact min, exhaustive: all simple graphs on ≤ 5 segments (connected or not), all office sets, single-door | `python3 r2/thmA_full.py 5 3000` | 33 866 worlds, 0 mismatches (1: 1 156; 2: 21 074; 3: 11 636) |
| Same, random: ≤ 9 segments, self-loops, multi-door offices, several offices per segment, no offices | same run | 3 000 worlds, 0 mismatches |
| Witnesses D2/D3 (r*-choice of p) verified by product search plus exact lower bound by SAT, exhaustive ≤ 5 segments | `python3 r2/thmA_exh.py 5` | 32 278 worlds with an office segment having a c-door, 0 failures |
| Same, random up to 12 segments (seeds 1–3), and ≤ 9 with self-loops (seed 4) | `python3 r2/thmA_check.py S 3000 12 [loops]` | 9 050 worlds with an office segment having a c-door, 0 witness failures, 0 exact failures |
| Round-1 ring/line check of D2 | `python3 propA_check.py` | 404/404 |
| Certified solver on E4 `type` rows | `csv/e4.jsonl` | 44 rows with a pair: min 2; 10 without a pair: min 3, as Part 2 predicts |

The exact minimum in `r2/` comes from my own direct SAT encoding
(`r2/nopair_exact.py: exists_k`). It uses k-state transition and output variables and
over-approximated (belief, state) reachability. It is sound and complete for "a k-state valid
estimator exists". It shares no code with the round-1 solver or with the refuters' solvers.

Three refuters independently checked Part 1 with their own code:
- 1 628/1 628 abstract worlds;
- 328/328 random graphs;
- 3 956/3 956 random graphs.

Refuter 2 also reported min = 3 on 693/693 connected no-pair worlds. That observation is now
Part 2.

## Honest scope

- **Narrow class.** The theorem covers one corridor door type, one office door type, and offices
  with no c-doors. It does **not** say that anonymous detectors give constant-size estimators in
  general buildings. On BSP buildings with 2–6 anonymous detector types the certified minima
  reach 17 (BSP 12 rooms, 6 types, seed 1), and certified lower bounds reach 25–30.
- **What Lean does not cover.** Part 3 is not formalised. In Part 2, the Lean statement of the
  upper bound assumes the shortest-odd-walk pair (p, p') with walks in both directions. Its
  existence (a least element of a nonempty set of naturals, plus walk reversal F2) is argued on
  paper only. The Lean model takes V0 to be the whole region type, and its estimators are total.
- **Elementary.** The mathematics is elementary. It is the two-letter analogue of round-1
  robot Prop U (one undirected label ⇒ min ≤ 2), with a self-sustaining pair or set as the
  mechanism. The new content is the exact value 3 in the no-pair case, which needs the
  shortest-odd-walk choice of p.
