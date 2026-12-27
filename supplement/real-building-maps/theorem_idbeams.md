# Identity beams: closed forms for the minimal deterministic estimators (round 3, revised)

This file replaces the round-3 draft (`theorem_idbeams_round3draft_old.md`, not kept in this folder; superseded, see docs/PROCESS.md). Changes after
refutation:
- the quantity is now named correctly: **U_det**, the minimum over *complete deterministic*
  single-output filters (Remark 0 explains why the nondeterministic Zhang–Shell minimum is different
  and trivially ≤ n);
- Lemma 0 is now **formalised in Lean**, and so is the closed statement "an n-state estimator exists iff
  G is triangle-free" (`lean/IdBeamsFull.lean`);
- Theorem 1′ is replaced by Theorem 3, a general statement for multigraphs **with loops**, with a full
  proof. It fixes the gap in the old Theorem 1′ sketch (transitions into 2-room components);
- Corollary 1 is restated with the exact formula. "Number of localisable zones" was wrong for
  loop-free 2-zone components and for the case where no zone is localisable.

## Setting

A **building** is a finite multigraph G = (R, D) with rooms R, n = |R|. Each door d has ends(d),
either a set {x, y} with x ≠ y (an ordinary door) or a singleton {x} (a *loop*; loops arise only after
contracting silent doors, §Cor. 1). Rooms x ≠ y are **adjacent** (x ~ y) if an ordinary door joins
them. P is the number of adjacent unordered pairs. A **triangle** is three distinct pairwise adjacent
rooms. t is the number of adjacent pairs that lie in a triangle.

**Sensing model `id`** (Tovar et al.): each doorway has a beam with a unique identity. The beam
reports which door was crossed, not the direction. Motion inside rooms is unobserved, and the start
is unknown.

The filter F_id has vertices R, all initial, observation alphabet D, transitions x →d y iff
ends(d) = {x, y} (for a loop, x →d x), and colours c(r) = {r}.

**Beliefs.** B(ε) = R and B(s d) = post_d(B(s)). For an ordinary door, post_d(S) = {y : x ∈ S,
ends(d) = {x, y}}; for a loop at x, post_d(S) = {x} if x ∈ S and ∅
otherwise. The language L(F) is the set of s with B(s) ≠ ∅. After at least one door, B(s) ⊆ ends(last
door), so every non-initial belief is a **singleton or an adjacent pair**.

**What is minimised.** U_det(F) is the least number of states of a *complete deterministic* filter M
(one output per state) with out(δ(q0, s)) ∈ B(s) for every s ∈ L(F). This is "after every history,
report some room consistent with it". It is the quantity computed by the round-1 solver and checker
(`check_cert.check_ub` checks exactly this condition for a deterministic `delta`). It is the
Zhang–Shell output-simulation condition with identity colours, **restricted to deterministic output
filters**.

**Remark 0 (nondeterministic minimisers; this is a correction).** Zhang–Shell (arXiv:2107.07111,
abstract re-read in round 3) allow the *output* filter to be nondeterministic. F_id itself has n
vertices, so the nondeterministic Zhang–Shell minimum is ≤ n for **every** G. For example, for K3 it is
≤ 3, while U_det(K3) = 5 (computed exactly). The triangle phenomenon below is therefore a property of
deterministic, single-output estimators. Those are the ones a robot runs with O(log n) bits of memory.
Running a nondeterministic n-vertex filter means tracking subsets, which is the belief tracker. Every
"U" in this track means U_det.

**Lemma 0 (localisation).** If G is connected, loop-free, and n ≥ 3, then every singleton {v} is
reachable, and every adjacent pair {x, y} is reachable as B(d) for a door d joining them.

*Proof.*
1. Pick any door d0 with ends {x′, y′}. Since n ≥ 3 there is a room z ∉ {x′, y′}.
2. A path from x′ to z leaves {x′, y′} along some door d1 = {u, w}, with u ∈ {x′, y′} and
   w ∉ {x′, y′}.
3. Then B(d0) = {x′, y′} and B(d0 d1) = {w}: the other room of {x′, y′} is not an end of d1.
4. Walking from w to v keeps the belief a singleton.
5. For pairs: B(d) = ends(d). ∎

**Formalised:** `IdBeams.loc` in `lean/IdBeamsFull.lean`.

Hence, for connected loop-free G with n ≥ 3, **reach = 1 + P + n**: R, the P pairs and the n
singletons. (This count is a paper argument.)

## Theorem 1 (connected buildings)

Let G be connected and loop-free with n ≥ 3.
1. U_det ≥ n.
2. If G is triangle-free, U_det = n.
3. If G has a triangle, n + 1 ≤ U_det ≤ n + t + 1.

In particular, **U_det = n ⟺ G is triangle-free.**

**Machine-checked** (`lean/IdBeamsFull.lean`; 0 errors, no `sorry`; every theorem depends only on
propext, Classical.choice and Quot.sound; output in `lean/full_output.txt`). All hypotheses are explicit:
doors have distinct ends, `Conn ends` (reflexive-transitive closure of adjacency is total), and
2 < card α.
- `IdBeams.loc`: Lemma 0.
- `IdBeams.min_ge`: every valid complete deterministic estimator `Est α δ Q` has card α ≤ card Q.
  This is (1).
- `IdBeams.upper`: the room-register estimator is valid on triangle-free graphs. This is (2), upper
  bound.
- `IdBeams.min_gt_of_triangle`: with a triangle, card α < card Q. This is (3), lower bound.
- `IdBeams.exists_n_iff`: (∃ valid `Est α δ (Fin (card α))`) ↔ `TriFree ends`. This is the closed
  "iff".

**Not formalised:**
- the upper bound n + t + 1 in (3);
- the count reach = 1 + P + n;
- Theorem 3 (disconnected graphs and loops) and Corollary 1;
- Theorem 2;
- the link between the Lean `Valid` predicate and the solver's `check_ub`. This link is by
  inspection: both say "the output lies in the belief whenever the belief is nonempty".

### Proofs

**(1)** The n singleton beliefs are reachable (Lemma 0). Their colour sets are pairwise disjoint, so
they are pairwise incompatible with witness ε, and a valid M must put them in n distinct states. ∎

**(2) and (3), lower bound:** special cases of Theorem 3, proved below. With G connected, loop-free and
n ≥ 3, the only component is rich and N = n.

**(3), upper bound n + t + 1.** Unchanged from round 3; the refuters checked it by hand.

The DFA M′ has these states:
- q0: initial, output arbitrary;
- q_c for each room c, with output c;
- p_e for each triangle pair e = {u, v}, with output u.

Transitions on a door d with ends {x, y}:
- From q0: if {x, y} is a triangle pair, go to p_{xy}; otherwise go to q_x.
- From q_c:
  - if c ∈ {x, y}, go to q_(other endpoint);
  - otherwise, if exactly one endpoint x satisfies "x ~ c and {c, x} is not a triangle pair", go to
    q_y;
  - otherwise, go to q_x.
- From p_{uv}:
  - if {x, y} = {u, v}, stay;
  - if exactly one endpoint, say x, lies in {u, v}, go to q_y;
  - otherwise, go to q_x.

Invariant, for s ∈ L with s ≠ ε:
- (a) if B(s) = {c}, then the state is q_c;
- (b) if B(s) = {x, y} is a non-triangle pair, then the state is q_x or q_y;
- (c) if B(s) = {u, v} is a triangle pair, then the state is p_{uv}.

The steps out of (a) and (c) are immediate.

Step out of (b), with B = {c, w} and state q_c, on a door d = {w, u} where c ∉ d:
- the new belief is {u};
- w is a non-triangle neighbour of c;
- if u ~ c, then c, w, u would be a triangle and {c, w} a triangle pair, which is impossible;
- so only w qualifies, and the run moves to q_u.

So M′ is valid, with 1 + n + t states. ∎

**Open.** The exact value of U_det when G has triangles. On every graph with at most 6 rooms
(exhaustive), and on every real instance, the gap U_det − n is at least 2 and at most t. Only ≥ 1 is
proved.

## Theorem 3 (general multigraphs with loops; replaces Theorem 1′)

**Component types.** Call a connected component C of G:
- **rich** if |C| ≥ 3, or if C contains a loop;
- a **pair component** if |C| = 2 and C is loop-free;
- **dead** if |C| = 1 and C is loop-free.

Let N = Σ_rich |C| + #(pair components).

**Theorem 3.**
- (i) U_det ≥ max(1, N).
- (ii) If G has no triangle, U_det = max(1, N).
- (iii) If G has a triangle, U_det ≥ N + 1.

**Reachable beliefs, per component type.**
- **Rich, |C| ≥ 3.** Every singleton {v}, v ∈ C, is reachable: apply Lemma 0 inside C, since doors of
  other components never touch beliefs inside C.
- **Rich because of a loop ℓ at x.** B(ℓ) = {x}; walking from x reaches every {v}, v ∈ C.
- **Pair component C = {a, b}.** Every door of C joins a and b, so the only non-initial belief inside C
  is {a, b}. It is reachable as B(d) for any door d of C.
- **Dead room.** It appears only in B(ε).

**(i) Lower bound.** The family consists of:
- {v} for v in rich components;
- {a, b} for each pair component.

All are reachable and their colour sets are pairwise disjoint, so a valid M needs N distinct states,
and trivially at least 1. ∎

**(ii) Upper bound** (G triangle-free).
- **Case N = 0.** No component is rich or a pair component, so all rooms are dead and G has no doors
  at all. Then L(F) = {ε}, and one state with any output is valid.
- **Case N ≥ 1.** The states are q_v for every v in a rich component (output v) and p_C for every
  pair component C = {a, b} (output a). The initial state is any state.

Transitions δ(q, d), from every state q:
- **(P)** if d is a door of a pair component C, go to p_C;
- **(L)** if d is a loop at x, go to q_x;
- otherwise d = {x, y} is an ordinary door of a rich component:
  - from q_c:
    - **(T1)** if c ∈ {x, y}, go to q_(other endpoint);
    - **(T2)** otherwise, if exactly one endpoint, say x, is adjacent to c, go to q_y;
    - **(T3)** otherwise, go to q_x;
  - from p_C: go to q_x.

The rules are well defined. If c ∉ {x, y} and both x and y are adjacent to c, then c, x, y would be a
triangle, which is excluded. So T2 and T3 cover the remaining cases.

*Invariant* for s ∈ L(F), s ≠ ε, with q = δ*(s):
- (I1) if B(s) = {v}, then q = q_v;
- (I2) if B(s) = {c, w} is a pair inside a rich component, then q ∈ {q_c, q_w};
- (I3) if B(s) = C is a pair component, then q = p_C.

Every output therefore lies in B(s). At s = ε the output is a room, which lies in R = B(ε).

*Base case* |s| = 1, s = d, B(s) = ends(d):
- d in a pair component C: B(s) = C, and rule (P) gives p_C. (I3)
- d a loop at x: B(s) = {x}, and rule (L) gives q_x. (I1)
- otherwise B(s) = {x, y}. T1–T3 from any q_c, and the p_C rule, all give q_x or q_y. (I2)

*Step* from s to s d with B(s d) ≠ ∅.
- **(I3), B(s) = C = {a, b}.** d must touch C, so d is a door of C. Then B(s d) = C, and (P) gives
  p_C.
- **(I1), B(s) = {c}, q = q_c.** d must be incident to c, and c lies in a rich component.
  - d is a loop at c: B = {c}, and (L) gives q_c.
  - d = {c, u}: B = {u}, and (T1) gives q_u.
- **(I2), B(s) = {c, w}, q = q_c** (the case q = q_w is symmetric). d must touch {c, w}, so d lies
  in the same rich component.
  - d is a loop at c: B = {c}, and (L) gives q_c.
  - d is a loop at w: B = {w}, and (L) gives q_w.
  - d joins c and w: B = {c, w}, and (T1) gives q_w. (I2)
  - d = {c, u}, u ≠ w: B = {u} (w is not an end of d), and (T1) gives q_u.
  - d = {w, u}, c ∉ d: B = {u}. Here w ~ c (they are the ends of an earlier door), u ≠ w, and
    u ≠ c. If u ~ c, then {c, w, u} would be a triangle. So w is the unique endpoint adjacent to c,
    and (T2) gives q_u.

The number of states is N. ∎

*This repairs the old Theorem 1′ sketch.* That sketch said "rule (T3) covers doors of other
components", which could send the run from q_{r0} to a non-existent state q_a of a 2-room component.
Rule (P) is the fix. Both refuters found this gap, and both found the formula itself to be correct.

**(iii) Triangle lower bound.** Suppose M has exactly N states.
1. The N pairwise incompatible beliefs of (i) occupy all N states. The state of {v} has output v. The
   state of a pair component C has output in C. These outputs are pairwise distinct.
2. Hence every history with belief {v} ends in the unique state with output v; call it q_v.
3. Forcing: for an ordinary door d = {v, u} in a rich component, δ(q_v, d) = q_u.
4. Let {a, b, c} be a triangle. It lies in a single rich component, with doors d_ab, d_ac, d_bc.
5. History d_ab has belief {a, b}, so it ends at q_a or q_b, the only states with those outputs.
   Crossing d_ab again swaps them by forcing, so some history h1 with belief {a, b} ends at q_a.
6. Likewise, some history h2 with belief {a, c} ends at q_a.
7. Then h1 d_bc has belief {c} and h2 d_bc has belief {b}, but both end at δ(q_a, d_bc). That state
   would need output c and output b. Contradiction. ∎

For connected loop-free G this argument is exactly `IdBeams.lower_tri`, which is machine-checked.

## Corollary 1 (partial instrumentation; restated with the exact formula)

**Setting.** Only a set I ⊆ D of doors carries identity beams. A crossing of any other door is silent;
the filter is the ε-closure model of `code/sensing.py`: crossing beam k from u to v leads to every room
of the silent-closure of v. The **zones** are the connected components of (R, D \ I). G/I is the
multigraph on the zones whose doors are the beams. A beam whose two rooms lie in the same zone becomes
a **loop**.

**Reduction lemma.** Let ζ map each room to its zone.
- By induction on s, every belief of the original filter is a union of zones, and
  ζ(B(s)) = B^{G/I}(s).
  - Base: B(ε) = R.
  - Step: crossing beam k (rooms u–v) from a union of zones B gives the union of the closures of v
    over u ∈ B, together with those of u over v ∈ B. That is the union of the zones Z_v with
    Z_u ⊆ B (and symmetrically), which is exactly post_k in G/I.
- Hence L(F) = L(F^{G/I}).
- An output room r is valid at s iff r ∈ B(s), iff ζ(r) ∈ B^{G/I}(s).

So valid estimators correspond one-to-one up to the choice of a representative room per zone, and
U_det(F) = U_det(F^{G/I}).

**Corollary 1.** If no three distinct zones are pairwise joined by beams,

  U_det = max(1, Σ_C w(C)),  where the sum runs over the components C of G/I and
  - w(C) = |C| (number of zones) if |C| ≥ 3 or C contains a loop beam;
  - w(C) = 1 if |C| = 2 and C has no loop;
  - w(C) = 0 if C is a single zone without a loop.

If three zones are pairwise beam-joined, U_det ≥ Σ_C w(C) + 1.

*Proof.* Apply Theorem 3 to G/I. ∎

**Correction of the old wording.** "U equals the number of localisable zones" is wrong in two cases.
- A loop-free 2-zone component contributes 1, although neither of its zones is ever localised.
  Refuter 1's counterexample: rooms a–b silent, b–c beam, c–d silent. This gives 2 zones and 0
  localisable zones, but U_det = 1.
- When no component is rich or a pair component, the formula gives max(1, 0) = 1.

The correct reading is: **each zone of a rich component costs exactly one state, and each loop-free
2-zone component costs one state**.

**Evidence.**
- `code/quotient_check.py` on all 1,141 triangle-free real partial-instrumentation instances (105 with
  loops): exact.
- Three independent refuter checks with their own SAT minimisers, sharing no code with mine: 342, about
  1,200 and 781 random multigraph instances with loops, parallel doors and 2-zone components. All
  report 0 mismatches against the formula above. Every instance with a zone triangle came out strictly
  above it.

## Theorem 2 (exact localisation-status reporter)

The paper proof is unchanged. All three refuters found it correct, and two exhaustive or random
independent checks report 0 mismatches.

**Task.** Output the room when the belief is a singleton and "?" otherwise. The output must be exact
on every s ∈ L(F), with don't-cares outside L(F). This is the deterministic filter-minimisation
problem of O'Kane–Shell, posed on the belief tracker.

Let G3 be the union of the components with at least 3 rooms (loop-free setting), with N3 = |V(G3)| > 0.
Let χ'_s(G3) be the strong chromatic index of its underlying simple graph: the least number of colours
for the adjacent pairs such that two pairs sharing a room, or joined by a door, get different colours.

**Theorem 2.** L = N3 + χ'_s(G3) + 1. For connected G with n ≥ 3, L = n + 1 + χ'_s(G).

*Lower bound.* This is the standard conflict-graph colouring bound for deterministic filter
reduction (O'Kane–Shell), specialised to beams.
- **Singletons.** The N3 singletons need distinct states with distinct room outputs.
- **Pairs.** Each pair {a, b} of G3 is reachable with output "?".
  - Pairs that share a room conflict. The witness d_ab sends {a, b} to {a, b} ("?") and {a, c} to {b}.
  - Disjoint pairs {a, b} and {c, e} joined by a door d_bc conflict. The witness sends {a, b} to {c}
    and {c, e} to {b}, two different room outputs.
  - So the pairs need at least χ'_s distinct "?"-states, since the conflict graph contains the square
    of the line graph.
- **The initial belief.** R conflicts with every G3 pair {a, b}. There is a door d_ax with x ∉ {a, b}:
  it sends R to {a, x} ("?") and {a, b} to {x}.

*Upper bound.* Fix a strong colouring. The states are:
- q_v for v ∈ G3;
- one "?"-state per colour class;
- q0 ("?"), which also holds the pairs of 2-room components.

From a class state on door d: at most one pair p of the class meets ends(d), by strongness.
- If p = ends(d), stay.
- If p = {a, b} with a ∈ ends(d) and b ∉ ends(d), go to q_(other end of d from a).
- Otherwise the transition is arbitrary, because the run has crashed.

From q0, go to the class state of ends(d) if d lies in G3, and stay at q0 otherwise. ∎

**Hardness of computing χ'_s.** NP-hard in general (Mahdian, "On the computational complexity of
strong edge coloring", Discrete Applied Mathematics, 2002; cited from memory, since Crossref and the
publisher are unreachable from this sandbox). On real buildings χ'_s is computed by SAT in
milliseconds.

**Reading.** χ'_s(G) ≥ max over doors uv of deg u + deg v − 1. A star-shaped building therefore has
L = reach: the exact reporter admits no compression there. This holds on Freiburg101, lab_a,
office_g and office_h.

## Evidence summary

| claim | proof | Lean | exhaustive small graphs | real maps |
|---|---|---|---|---|
| Lemma 0 | paper | `loc` | — | — |
| Thm 1(1), (2), (3) lower bound, "iff" | paper | `min_ge`, `upper`, `min_gt_of_triangle`, `exists_n_iff` | all 141 connected graphs with n ≤ 6 (mine); 129 graphs including disconnected ones (refuter 1); n ≤ 4 (refuter 2) | 10/10 ipa + 966/966 HouseExpo triangle-free rows exact |
| Thm 1(3) upper bound n+t+1 | paper | no | min ≤ n+t on all 112 triangle graphs | all certified triangle rows inside [n+1, n+t+1], incl. lab_f = 65 = n+2 (§FINAL 4) |
| Thm 3 (loops, components) | paper | connected loop-free case only | refuters: about 2,300 random multigraphs, 0 mismatches | 1,141 partial-instrumentation instances exact |
| Thm 2 | paper | no | 141 graphs (mine) + 114 + 239 + 588 (refuters), 0 mismatches | 1,019/1,019 |
