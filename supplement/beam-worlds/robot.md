# Minimal estimators for robots in planar beam worlds are as hard as minimal filters in general

> **Superseded first-pass write-up.** The authoritative statement is `README.md`. This file is kept only
> because `README.md` cites its proofs. Withdrawn since: "one undirected label is coNP-complete" (replaced by
> Proposition U, min ≤ 2, in `README.md`); the k = 1 picture is further corrected by `../alias-free-worlds/README.md`.

Track: **robot**.  All code is in this folder, written from scratch for this track; commands and
outputs are in Section 10.

## 0. Summary

The paper proves that PFDM-DEC (is there a deterministic output simulator with at most k
states?) is NEXP-complete for abstract filters.  The independent review asked whether this
says anything about filters that *arise from a robot*.  This track answers that, in the
standard beam-detector model of Tovar, Cohen, Bobadilla, Czarnowski and LaValle and of
Zhang–Shell's motivating example (a robot or agent moving in a planar environment whose only
sensor reports which beams it crosses; the filter is the region graph).

1. **Universality theorem (Theorem 1).** For every filter F with a non-empty set of initial
   vertices, one can compute in polynomial time a *planar* grid environment W (an occupancy
   grid with polynomially many free cells), a set of beams on cell boundaries with |Y|+2
   labels (directional beams) or |Y|+4 labels (beams that do *not* sense direction), one start
   region, and a task map that gives every region a set of admissible answers, such that the
   minimal estimator for W has **exactly** min(F) states.  The map is exact, not affine, so
   *every* complexity statement of the paper that is phrased through min transfers verbatim
   to planar beam worlds.
2. **Consequences (Corollary 2).** For planar beam worlds with a known start region:
   deciding whether an estimator with at most k states exists is NEXP-complete (k in binary),
   already with 4 directional beam labels or 6 undirectional ones, and already for a yes/no
   task with one answer per region; it is PSPACE-complete for k bounded by a polynomial and
   PSPACE-hard for k=1 ("does one fixed answer always suffice?"); it is not in NP ∪ coNP; it is
   in PSPACE iff PSPACE=NEXP; and approximating the minimum within any ratio below 3/2 is
   NEXP-hard.
3. **Global localisation (Theorem 3).** The same holds when the robot may start in *any*
   region, provided the estimator is only held accountable after the robot has crossed an
   entry gate with a unique label (one more label).
4. **No sensor aliasing, unknown dock, one-way doors (Theorem 4).** If every beam is
   distinguishable from the other beams of its room (the sensor model is deterministic) but
   the robot starts at one of r docks and moves through one-way gates (one-way streets,
   guide-path networks, "virtual gates"), the problem is again NEXP-complete; the
   environments are disjoint trees of rooms.
5. **No aliasing, known start (Proposition 5).** Then the world filter is deterministic, the
   problem is in NP, and it is NP-complete already for two-way worlds that are a tree of
   rooms in a simply connected polygon (min = χ(G)+1).
6. **Where the hardness lives (Section 8).** The table below; the remaining gap is exactly
   *reversible* worlds without aliasing and with an unknown start (two-way motion, locally
   distinguishable beams): NP-hard, in NEXP, open.  We prove an information-preservation lemma
   for such worlds and show computationally that it destroys the mechanism of all known
   NEXP-hardness proofs (Section 8.2).

| sensor aliasing (indistinguishable beams in one room) | start | motion | complexity of "min ≤ k" (k binary) |
|---|---|---|---|
| allowed | one known region | two-way, directional beams (|Y|+2 labels; 4 suffice) | **NEXP-complete** (Thm 1, Cor 2) |
| allowed | one known region | two-way, undirected beams (6 labels suffice) | **NEXP-complete** (Thm 1, Cor 2) |
| allowed | any region, accountable after an entry gate | two-way | **NEXP-complete** (Thm 3) |
| none | one of r docks | one-way gates | **NEXP-complete** (Thm 4) |
| none | one of r docks | two-way | NP-hard, in NEXP; **open** (Sec. 8.2) |
| none | one known region | one-way or two-way | **NP-complete**, even for trees of rooms (Prop 5) |
| one undirected label | any | any | coNP-complete (paper, one observation) |

The novelty is in the gadgets that make a planar, two-way world behave exactly like an
arbitrary filter: a *clocked crossover* for nondeterministic filters (Section 3), *shadow
corridors* that detect any departure from the clock pattern, and *closets* that absorb all
strings after such a departure.  Exactness (min preserved, not only up to a factor) is what
makes all of the paper's results, including inapproximability, transfer.

---

## 1. The physical model

**Grid beam worlds.** A *world* is W=(Φ, B, R₀, κ):

* Φ ⊂ ℤ² is a finite set of *free cells* (an occupancy grid; all other cells are obstacles).
  The robot occupies a free cell and moves to a 4-adjacent free cell.  (Equivalently, in the
  continuous model, the free space is the interior of the union of the closed free unit
  squares, so two free cells that touch only at a corner are *not* connected.)
* B is a set of *beams*.  A beam is an unordered pair {a,b} of 4-adjacent free cells (the unit
  segment between them) with a *label* λ ∈ Λ.  In the *directional* model every beam also has
  an orientation a→b.  The robot's only sensor reports beam crossings: moving from a to b
  across a beam with label λ produces the observation λ; in the directional model it produces
  λ if a→b is the orientation and λ̄ ("λ backwards") otherwise.  Several beams may carry the
  same label (*aliasing*, the sensor cannot tell them apart).
* The *regions* of W are the connected components of the graph on Φ whose edges are the
  4-adjacencies that are *not* beams.  R₀ is a non-empty set of start regions.
* κ assigns to every region a non-empty set κ(R) ⊆ C of *admissible answers* (the task, e.g.
  "which zone is the robot in"; κ(R)=C means "don't care").

The **derived filter** F_W has the regions as vertices, initial set R₀, output function κ,
and for every beam {a,b} with label λ (and orientation a→b) the transitions
R(a) --λ--> R(b) and R(b) --λ̄--> R(a) (directional), or R(a) --λ--> R(b) and
R(b) --λ--> R(a) (undirected), where R(x) is the region of the cell x.

**Lemma 1 (the derived filter is the information space).** For every observation string s,
the set of regions the robot can be in after some motion that starts in a region of R₀ and
produces exactly the observations s equals V_{F_W}(s).

*Proof.* Inside a region the robot can reach every cell without crossing a beam (regions are
connected) and produces no observation; a motion is an alternation of such moves and single
beam crossings, and a crossing from region R to region R' with observation λ is exactly a
transition R --λ--> R' of F_W.  Induction on |s|. ∎

So an *estimator* for W (a deterministic filter reading the observations and announcing an
answer after each prefix, required to announce an answer that is admissible for at least one
region consistent with the observations — Zhang–Shell's union semantics) is exactly a
deterministic output simulator of F_W, and the minimal estimator has min(F_W) states.

**BEAM-PFDM.** Input: a world W given explicitly (list of free cells, beams with labels and
orientations, start regions, κ) and k.  Question: min(F_W) ≤ k?  F_W is computable from W in
polynomial time (flood fill), so all upper bounds of the paper apply: BEAM-PFDM ∈ NEXP
(k binary), ∈ PSPACE (k ≤ poly).

---

## 2. Main results

**Theorem 1 (universality of planar beam worlds).** There is a polynomial-time algorithm that
maps every filter F=(V,V₀,Y,τ,C,c) with V₀≠∅ to a grid beam world W with one start region,
such that

    min(F_W) = min(F).

(a) In the directional model W uses the labels Y ⊔ {σ₀,σ₁}; in the undirected model
Y ⊔ {σ₀,σ₁,σ₂,σ₃}.
(b) If F is vertex single-output and all initial vertices have the same colour, W can be
chosen with |κ(R)|=1 for every region.
(c) W has O(|E|·T + |V|·|Y|·|C|·T·|Λ|) regions and a polynomial number of free cells, where
E is the transition set of F and T ≤ 4·(max number of crossings on one edge)+6 = O(|E|).

**Corollary 2.** For BEAM-PFDM with one known start region:

1. NEXP-complete with k in binary; hardness holds for directional worlds with 4 labels and
   for undirected worlds with 6 labels; also for directional worlds with 4 labels and a
   yes/no task with exactly one admissible answer per region (6 labels undirected).
2. PSPACE-complete for k ≤ p(n), PSPACE-hard already for k = 1.
3. Not in NP ∪ coNP; in PSPACE iff PSPACE=NEXP; there is ε>0 such that no deterministic
   algorithm decides it in time 2^{n^ε}, and every polynomial-time encoding into SAT/ILP has
   exponential size on infinitely many inputs.
4. For every constant ρ < 3/2, the gap version with ratio ρ is NEXP-hard, and no deterministic
   polynomial-time algorithm approximates the minimal estimator size within ρ.

*Proof.* Membership was noted above.  Each hardness statement of the paper is a polynomial-time
reduction to instances (F,k) on which the property is a statement about min(F); compose it
with Theorem 1, which is polynomial and keeps min.  (1): paper Thm main (Theorem 1.1) gives
NEXP-hardness for single-output F with one initial vertex; with Thm B (exact alphabet
reduction, min(Bin(G)) = (|Y|+1)·min(G)+1, |Y(Bin G)|=2) the threshold becomes (|Y|+1)k+1
and the alphabet {a,b}, so W has 2+2 (directional) or 2+4 (undirected) labels.  The yes/no
version: paper Thm A (two observations, two colours, single initial vertex, one colour per
vertex) composed with Theorem 1(b).  (2): paper Thm unary and Prop k1 (min(F)=1 is preserved).
(3): Cor main(b), Cor main(a), Thm nocert; the constants change by the polynomial size bound of
Theorem 1(c).  (4): Thm approx; Theorem 1 preserves the ratio exactly. ∎

**Theorem 3 (global localisation behind an entry gate).** In the directional model, for every
F as in Theorem 1 one can compute a world W_glob with labels Y ⊔ {σ₀,σ₁,⊢} whose start set is
*the set of all regions*, with min(F_{W_glob}) = min(F).  In W_glob the robot may start
anywhere; all answers are admissible as long as it has not crossed the entry gate (the only
beam labelled ⊢).  Hence Corollary 2(1)–(4) hold for global localisation in this sense.

**Theorem 4 (no aliasing, unknown dock, one-way gates).** With k in binary, BEAM-PFDM is
NEXP-complete on one-way worlds (every beam is a one-way gate) in which the beams of each
room carry pairwise distinct labels (so the derived filter is deterministic once the start is
known) and the robot starts at one of r docks; every connected component of the environment is
a tree of rooms (with parallel doors), one answer per region.

**Proposition 5 (no aliasing, known start).** If every room's beams carry pairwise distinct
(signed) labels and the start region is known, F_W is deterministic and BEAM-PFDM ∈ NP.  It is
NP-complete already for two-way worlds that are a tree of rooms in a simply connected polygon,
directional or not: for a graph G, the two-way tree world W_G has min(F_{W_G}) = χ(G)+1.

---

## 3. The construction behind Theorem 1

Fix F=(V,V₀,Y,τ,C,c), V₀≠∅.  By the paper's Lemma merge (merging initial vertices) we may
assume a single initial vertex ι (this keeps all simulators; if F is single-output and the
initial vertices share a colour, so is the result).  Let E be the set of transitions
e=(u_e, y_e, v_e) (u_e --y_e--> v_e).

### 3.1 An orthogonal drawing

Place the vertices as disjoint horizontal boxes on the line y=0, in any order.  Each edge e
gets a private *tail port* on the box of u_e and a private *head port* on the box of v_e (all
ports have distinct x-coordinates) and a private height h_e ∈ {1,…,|E|} (all distinct).
Draw e as the polyline: up from its tail port to height h_e, horizontally to above its head
port, down to the head port.  Two edges e≠f intersect only where a vertical segment of one
crosses the horizontal segment of the other (vertical segments have distinct x, horizontal
ones distinct y; a vertical segment of e meets its own horizontal only at its corner).  Hence:

* (D1) every intersection point (a *crossing*) x lies on exactly two edges, one in the
  *vertical role* and one in the *horizontal role*, in the interior of both segments;
* (D2) along each edge, its crossings are linearly ordered in the direction tail → head;
* (D3) replacing every crossing by a vertex gives a plane graph.

(Implementation: `world.py: drawing`; the vertex order is a DFS preorder and heights grow with
the length of the port interval, which gives no crossings at all for laminar families such
as trees.)

### 3.2 Clock times

Let the *modulus* be m=2 (directional) or m=4 (undirected), and the *role residues*
ρ(vertical)=0, ρ(horizontal)=1 if m=2, and ρ(vertical)=0, ρ(horizontal)=2 if m=4.  For an
edge e with crossings x₁,…,x_r in order, define the *times*
τ_e(x₁) = least integer ≥2 congruent to ρ(role of e at x₁) mod m, and
τ_e(x_{i+1}) = least integer > τ_e(x_i) congruent to ρ(role of e at x_{i+1}) mod m.
Let T := 1 + max(1, max_e τ_e(x_{r_e})).  So 2 ≤ τ_e(x) ≤ T−1 for every crossing, and

* (C1) at every crossing x of e and f: τ_e(x) ≢ τ_f(x) (mod 2) if m=2, and
  τ_f(x) − τ_e(x) ≡ 2 (mod 4) if m=4.

The **clock letters** are σ₀,σ₁ (m=2) or σ₀,…,σ₃ (m=4), and for 2 ≤ t ≤ T+1 put
L(t) := σ_{t mod m}.  For an edge e put L_e(1) := y_e and L_e(t) := L(t) for t ≥ 2.  The
**block** of a letter y ∈ Y is h(y) := y·L(2)·L(3)⋯L(T+1) (length T+1), extended to Y* by
concatenation.  Λ := Y ⊔ {clock letters}.

### 3.3 The world filter W = W(F) (abstract form)

Vertices (the regions of the world):

* the vertices of F ("rooms"), with their colours c(v);
* a *junction* J_x for every crossing x;
* *path pieces* p_{e,t} for every edge e and every 1 ≤ t ≤ T that is not a crossing time of e;
  write P_e(0)=u_e, P_e(T+1)=v_e, P_e(t)=J_x if t=τ_e(x), and P_e(t)=p_{e,t} otherwise;
* *shadows* q_{u,y,t} for u ∈ V, y ∈ Y, 1 ≤ t ≤ T;
* *closets* K_{u,y} (u ∈ V, y ∈ Y) and K_u (u ∈ V).

Junctions, path pieces, shadows and closets get the colour set C ("any answer").  The start
region is ι.  Beams (a,λ,b) — directional: oriented a→b; undirected: the unordered pair:

* (B1) edge paths: (P_e(t−1), L_e(t), P_e(t)) for every e and 1 ≤ t ≤ T+1;
* (B2) shadow chains: (u, y, q_{u,y,1}) and (q_{u,y,t−1}, L(t), q_{u,y,t}) for 2 ≤ t ≤ T;
* (B3) closet loops: (K, λ, K) for every closet K and every λ ∈ Λ;
* (B4) shadow doors: for every q=q_{u,y,t} and every *signed* letter w ∉ {L(t+1)} (directional:
  w ranges over Λ ⊔ Λ̄; undirected: over Λ): if w=λ is unbarred, the beam (q, λ, K_{u,y}); if
  w=λ̄, the beam (K_{u,y}, λ, q).  (So crossing from q into K_{u,y} reads w.)
* (B5) room closets: directional: (K_u, λ, u) for every λ ∈ Λ (so u → K_u reads λ̄);
  undirected: (u, σ_i, K_u) for every clock letter σ_i.

Transitions: a --λ--> b and b --λ̄--> a for each directional beam; a --λ--> b and b --λ--> a for
each undirected beam.  Directional W is over Λ ⊔ Λ̄, undirected W over Λ.

Note that every junction J_x lies on exactly two edge paths, as P_e(τ_e(x)) and P_f(τ_f(x)) with
τ_e(x) ≠ τ_f(x), and every path piece on exactly one.

**The out-transitions** (read off (B1)–(B5)), used below:

* room u: on y ∈ Y to P_e(1) for the edges e with u_e=u, y_e=y, and to q_{u,y,1};
  directional: on λ̄ to K_u for every λ ∈ Λ, and on \overline{L(T+1)} to P_e(T) for edges
  entering u; undirected: on σ_i to K_u and on L(T+1) to P_e(T) for edges entering u.
  In both models **a room has no unbarred clock transition except (undirected) into K_u or
  back into an entering edge path, and its Y-transitions are exactly the forward ones.**
* p_{e,t}: forward on L(t+1) to P_e(t+1); backward on \overline{L_e(t)} (directional) or
  L_e(t) (undirected) to P_e(t−1).
* J_x with e at time t and f at time s: forward on L(t+1) to P_e(t+1) and on L(s+1) to
  P_f(s+1); backward on \overline{L(t)}, \overline{L(s)} (directional) or L(t), L(s)
  (undirected).
* q_{u,y,t}: forward on L(t+1) to q_{u,y,t+1} (if t<T); on every signed letter w ≠ L(t+1)
  to K_{u,y}; backward to its predecessor.
* every closet: on every signed letter to itself (and some door transitions back).

**Label distinctness.**  (L1) For a path piece P_e(t), 1 ≤ t ≤ T: L(t+1) ∉ {L_e(t)} in the
undirected model (t=1: y_e vs σ_{2}; t≥2: consecutive clock letters differ).  (L2) For a junction
(e at t, f at s): directional: L(t+1) ≠ L(s+1) by (C1); undirected: {L(t),L(t+1),L(s),L(s+1)} =
{σ_t, σ_{t+1}, σ_{t+2}, σ_{t+3}} (indices mod 4) by (C1), four distinct letters.

### 3.4 On-pattern strings

Let Π be the set of strings (over unbarred letters) w such that for every position i,
with t = ((i−1) mod (T+1)) + 1: w_i ∈ Y if t = 1, and w_i = L(t) otherwise.  Π is prefix-closed,
and every w ∈ Π is uniquely w = h(s)·r with s ∈ Y* and r = ε (phase 0) or
r = y·L(2)⋯L(t) with y ∈ Y, 1 ≤ t ≤ T (phase t).

**Lemma 6 (on-pattern information states).** For w ∈ Π:

* phase 0, w = h(s):  V_W(w) = V_F(s);
* phase t ≥ 1, w = h(s)·y·L(2)⋯L(t):
  V_W(w) = {P_e(t) : u_e ∈ V_F(s), y_e = y} ∪ {q_{u,y,t} : u ∈ V_F(s)}.

In particular no closet occurs in V_W(w), V_W(w) ≠ ∅ iff V_F(s) ≠ ∅, and at phase t ≥ 1 the
set contains a shadow, whose colour set is C.

*Proof.* Induction on |w|; V_W(ε) = {ι} = V_F(ε).  Phase 0 → 1 (reading y ∈ Y): by the list of
out-transitions, the y-successors of a room u are exactly the P_e(1) with u_e=u, y_e=y and
q_{u,y,1}.  Phase t → t+1 with 1 ≤ t ≤ T−1 (reading L(t+1)): a path piece p_{e,t} has the single
L(t+1)-successor P_e(t+1) (its backward transition is barred, resp. carries a different letter
by (L1)).  A junction J_x in V_W(w) is there as P_e(t) for an edge e active in this block (it is
P_f(s) only at time s ≠ t); its L(t+1)-successors are P_e(t+1) only, because its other forward
letter L(s+1) differs from L(t+1) and its backward letters are barred (directional) or differ by
(L2).  A shadow q_{u,y,t} has the single L(t+1)-successor q_{u,y,t+1} (L(t+1) is the one letter
without a door).  Phase T → 0 (reading L(T+1)): P_e(T) goes to v_e only (same arguments), and
the shadows q_{u,y,T} have no L(T+1)-transition at all, so the result is
{v_e : u_e ∈ V_F(s), y_e = y} = V_F(sy). ∎

**Lemma 7 (leaving the pattern).** Let w ∈ Π and let z be a signed letter with wz ∉ Π and
V_W(wz) ≠ ∅.  Then V_W(wz) contains a closet, and V_W(wzx) contains a closet for every
string x.  Consequently C(W, wzx) = C for all x with wzx ∈ L(W).

*Proof.* V_W(w) ≠ ∅.  If w has phase t ≥ 1, then V_W(w) contains a shadow q_{u,y,t}
(Lemma 6) and z ≠ L(t+1), so q_{u,y,t} --z--> K_{u,y}.  If w has phase 0, then z ∉ Y and
V_W(w) = V_F(s) consists of rooms.  Directional: if z is barred, every room u has
u --z--> K_u; if z is an unbarred clock letter, no room has a z-transition, contradicting
V_W(wz) ≠ ∅.  Undirected: z is a clock letter and every room has u --z--> K_u.  Closets have
self-loops on every letter, so once present they stay. ∎

**Corollary 8 (the specification of W).** For every w ∈ L(W):
C(W,w) = C(F,s) if w = h(s) (phase 0), and C(W,w) = C otherwise.  Moreover
h(s) ∈ L(W) iff s ∈ L(F).

*Proof.* If w ∈ Π, Lemma 6 (phase 0: V_W = V_F(s); phase ≥ 1: a shadow is present).
If w ∉ Π, write w = w₀ z x with w₀ the longest prefix in Π; then w₀z ∉ Π, V_W(w₀z) ≠ ∅ by
prefix closure, and Lemma 7 applies. ∎

### 3.5 Proof of Theorem 1 (the equality of minima)

(≥) Let D' be a deterministic simulator of W with m states and initial state q₀.  Define D on
the same states over Y by δ_D(q,y) := δ_{D'}(q, h(y)) (where defined), initial state q₀ and the
same colours.  For s ∈ L(F) we have h(s) ∈ L(W) ⊆ L(D'), so by induction δ_D(q₀,s) is defined
and equals δ_{D'}(q₀,h(s)), whose colour lies in C(W,h(s)) = C(F,s).  So D simulates F and
min(F) ≤ m.

(≤) Let D be a deterministic simulator of F with m states; by the paper's normal form lemma we
may assume D complete over Y and single-output.  Let D' have the same states and colours, with
δ'(q,y)=δ(q,y) for y ∈ Y and δ'(q,z) = q for every other letter (clock letters, barred letters).
D' is complete, so L(W) ⊆ L(D').  For w ∈ L(W): if w = h(s), then δ'(q₀,w) = δ(q₀,s) (the clock
letters are self-loops), whose colour is in C(F,s) = C(W,w); otherwise C(W,w) = C by Corollary 8.
So D' simulates W, and min(W) ≤ m. ∎

(The same argument shows more: the restriction s ↦ D'(h(s)) maps simulators of W onto simulators
of F, and every simulator of F lifts.  Fooling sets of F map to fooling sets of W via h.)

**Part (b), one answer per region.** Replace every shadow chain and every closet by |C| copies,
the copy for γ ∈ C having colour {γ} (each copy with the same beams), and give junctions and
path pieces an arbitrary single colour.  Lemma 6 and 7 go through verbatim (a shadow / closet
of *each* colour is present), so Corollary 8 holds with "C(W,w)=C" because the union over the
copies is C.  The proof of (≥)/(≤) is unchanged.  For the absorbing argument one uses that the
closet copies of all colours are all present and all loop on every letter.

### 3.6 Realisation as a planar occupancy grid (part (c))

The *beam multigraph* of an abstract world filter has the regions as vertices and one edge
(possibly a loop, possibly parallel to others) per beam.

**Lemma 10 (planar beam multigraphs are grid worlds).** Let H be a planar multigraph with loops,
with n vertices and M edges, each edge carrying a label (and an orientation).  In time
polynomial in n+M one can compute a grid world with O((n+M)²) free cells whose regions are in
bijection with the vertices of H and whose beams are in label- (and orientation-) preserving
bijection with the edges of H, incidences preserved.

*Proof.* Subdivide every loop twice and every edge parallel to another once, by *dummy*
vertices; the result H' is a simple planar graph with O(n+M) vertices.  Add edges to make it
biconnected and planar (standard, linear time) and compute a *visibility representation*
(Rosenstiehl–Tarjan 1986; Tamassia–Tollis 1986): every vertex is a horizontal segment, every
edge a vertical segment joining its two endpoints' segments and meeting no other vertex segment,
on an O(n+M)×O(n+M) integer grid; then delete the added edges' segments.  Scale by 3 so that
distinct segments are at grid distance ≥ 3 except where an edge meets its endpoints.  Free cells:
the cells on vertex segments and on edge segments.  Each original edge of H that was not
subdivided gets a beam (with its label and orientation) on one cell boundary in the middle of its
vertical segment (length ≥ 3 after scaling).  A subdivided parallel edge u–d–v gets its beam on
the segment u–d only; a subdivided loop u–d₁–d₂–u gets its beam on the segment d₁–d₂ only.
Then the region of an original vertex v is its segment together with the beam-free edge segments
and dummy segments attached to it (connected), distinct original vertices are in distinct
regions (every path between them in the free cells uses an edge segment, and every chain of
segments between two original vertices contains exactly one beam), and every beam joins the
regions of the endpoints of its edge. ∎

**Lemma 11.** The beam multigraph of W(F) is planar.

*Proof.* The edge-path part (rooms, path pieces, junctions, beams (B1)) is the plane graph of
(D3) with every edge subdivided into a path, hence planar.  The remaining beams form, for each
room u, blocks attached at the single vertex u: the shadow chain u–q_{u,y,1}–…–q_{u,y,T}
together with K_{u,y}, which is adjacent (by parallel edges) only to chain vertices and carries
loops — a fan with multiplied edges and loops, planar; and K_u, adjacent only to u (parallel
edges) with loops.  Gluing planar graphs at a cut vertex keeps planarity; loops and parallel
edges do not affect planarity. ∎

Lemmas 10 and 11 give part (c), and with the paper's normal form (min is preserved by the size
bound |regions| = O(|E|·T + |V|·|Y|·|C|·T)) the reduction is polynomial.

In addition we built an explicit layout (`realize.py`) directly from the drawing of Section 3.1,
scaled by S=6, rather than via a visibility representation:

* each room u is a horizontal strip of free cells on row 0 (its box, extended to the right to
  hold its gadgets);
* each edge e is a corridor of width 1 along its polyline; a crossing x is the single cell where
  two corridors meet;
* along the corridor of e, between two consecutive *anchors* (tail box, crossing cells, head box)
  whose times differ by d, exactly d beams are put on consecutive cell boundaries in the middle of
  that corridor segment; each crossing cell, together with the corridor cells up to the first
  beam on each of its four arms, is the region J_x;
* each shadow chain is a vertical corridor below its room, its doors are single cells leading to
  the closet strip; a closet's self-loop beams are single beams on 3×3 rings around a pillar.

`realize.compare` recomputes the regions by flood fill from the cells and beams alone and checks
that every region carries exactly one intended name, every vertex of W is one region, and the
transition relation recomputed from the beams equals that of W (E3: all instances pass,
including the paper's ℓ=1 hard instance with 3919 / 6610 regions).  This explicit layout is
evidence and a demonstration; the proof of part (c) is Lemmas 10–11.  Since every free cell is a
unit square, each layout is also a polygon with holes with integer coordinates, and its
continuous beam world (free space = interior of the union of free squares) has the same regions.

The world is *planar* in the robotics sense: a single floor, beams only where corridors meet
rooms or across corridors.  Crossings of the abstract filter's edges become crossroads cells;
the clock makes "turning at a crossroads" observable, and the shadows turn every such turn (and
every reversal) into an all-answers state.

---

## 4. Proof of Theorem 3 (global localisation behind an entry gate)

Let W be the directional world of Theorem 1, with start region ι.  W_glob adds a *lobby* region
O with colour set C, self-loop beams (O, λ, O) for every λ ∈ Λ, and the *gate* beam (O, ⊢, ι)
with a fresh label ⊢; the start set is the set of all regions.  Only O has a ⊢-transition
(O --⊢--> ι) and only ι has a ⊢̄-transition (ι --⊢̄--> O); no closet and no other region has a
⊢- or ⊢̄-loop.

*(i) Strings without ⊢.* If x contains no ⊢ and no ⊢̄, O ∈ V(x) (O is initial and loops on Λ ⊔ Λ̄),
so C(x) = C.  If x contains ⊢̄ but no ⊢, let x = x₁⊢̄x₂ with x₂ free of ⊢̄; then
V(x₁⊢̄) ⊆ {O} and, if non-empty, O ∈ V(x₁⊢̄x₂).  So every ⊢-free string of L(W_glob) has
C(x) = C.

*(ii) Strings with ⊢.* V(x⊢) ⊆ {ι} for every x.  For x⊢w with w ∈ (Λ ⊔ Λ̄)*,
V(x⊢w) = V_W(w) or ∅, and V(⊢w) = V_W(w) since O is initial.  For x⊢w with w ⊢-free but
containing ⊢̄, C(x⊢w) = C as in (i).

(≥) If D'' simulates W_glob, then D'' started in δ''(q₀,⊢) simulates W by (ii).  (≤) If D'
(complete) simulates W, let D'' be D' with every state going to q₀ on ⊢ and looping on ⊢̄.  For
y ∈ L(W_glob): if y is ⊢-free, C(y)=C.  Otherwise y = x⊢w with w ⊢-free; if w ∈ (Λ⊔Λ̄)* then
δ''(q₀,y) = δ'(q₀,w), with colour in C(W,w) = C(W_glob,y); else C(y)=C. ∎

(For undirected beams the gate can be crossed back with the same label; one more fresh label
on which only O and the closets loop restores the argument.  We have not written this variant
out in full and do not claim it.)

---

## 5. Proof of Theorem 4 (one-way gates, no aliasing, unknown dock)

The paper's Theorem union(1) gives NEXP-hardness (k binary) for the acyclic unions of DFAs
F_U (Construction con:FU, rules U1–U7), one colour per vertex, with r = 1+ℓ+R components.
Two transformations keep the information states up to a colour-preserving projection (the
argument of the paper's Lemma FU-proj), hence keep the language, the outputs and all
simulators:

* *sink duplication*: every transition u --z--> o into a vertex without out-transitions is
  redirected to a private copy of o (same colour).  Determinism is kept (each (u,z) still has
  one target).
* *splitting the f-chains*: in M_i the chain f^{(i)} is entered from g_{i,0,i−1} (on 1) and from
  g_{i,1,i−1} (on 0); replace it by two copies f^{(i,0)}, f^{(i,1)}, one per entry.

After these, every component is deterministic and its underlying simple graph is a tree: T is a
path with parallel arcs (t_j --0,1--> t_{j+1}) and pendant chains (w, r^c, sinks h_c); M_i is a
μ-path that branches into two memory chains, each continuing into its guard chain and its f-copy,
plus the class-trie part (μ^c, m^c) and duplicated sinks.  N_r runs one witness DFA of the
paper's Lemma source, which checks a predicate on at most 7 fixed bit positions of α♯β; we
implement it with states (position p, values of the relevant positions < p) — values are only
ever added, never forgotten, and a violated predicate kills the run.  Then every state has a
unique predecessor state, so N_r (U7) is an out-tree with parallel arcs (both bits lead to the
same child at irrelevant positions) of size O(ℓ·2⁷) = O(ℓ), as Lemma source requires.  The
sink o^{[r]}_1 is duplicated as above.  An out-tree with parallel arcs is
realised by rooms connected by corridors, one *one-way gate* per arc (parallel arcs = parallel
corridors), with the arc's label; labels at each room are distinct because the component is
deterministic.  The docks are the r roots.  Membership: paper Thm nexp. ∎

Computational check (E5): for ℓ=1 and ℓ=2 we built F_U from U1–U7 (one trie DFA as N),
applied both transformations, verified mechanically that every component is a deterministic
tree, and obtained min = 11 (ℓ=1, YES), min = 21 (ℓ=2, C₄, YES) and min > 21 (ℓ=2, K₄, NO).

---

## 6. Proof of Proposition 5 (no aliasing, known start)

Membership: if every region's signed beam labels are distinct, F_W is deterministic, so
min(F_W) ≤ |regions| and a candidate is checked in polynomial time on the product (paper Thm
np-classes, a(F) ≤ 1; [O'Kane–Shell]).

Hardness.  For a graph G on {1..n} with edge set E_G, let W_G be the tree of rooms: a root r
(answer +), rooms u_i (answer −) attached to r by a beam x_i, and for every edge e={i,j}, i<j,
a leaf room λ_{e,i} (answer +) attached to u_i and a leaf room λ_{e,j} (answer −) attached to
u_j, both by a beam labelled y_e.  Directional: the beams are oriented away from r; undirected:
plain.  F_{W_G} is deterministic (labels at each room are distinct) and is the two-way version of
the paper's tree F_G.

*Claim: min(F_{W_G}) = χ(G)+1.*  Lower bound: the info states are single rooms; u_i and r are
incompatible (answers differ), and u_i, u_j with {i,j} ∈ E_G are incompatible (suffix y_e: + vs
−).  In a simulator, the states of x_i form a proper colouring of G and differ from the state of
ε, so at least χ(G)+1 states.  Upper bound: fix a proper colouring χ with K colours.  States:
ROOT (answer +) and CLASS_1..CLASS_K (answer −).  Transitions: ROOT --x_i--> CLASS_{χ(i)};
CLASS_c --x̄_i (dir.) / x_i (undir.)--> ROOT; for e = {i,j}, i<j: CLASS_{χ(i)} --y_e--> ROOT
(ROOT also plays λ_{e,i}), CLASS_{χ(j)} --y_e--> CLASS_{χ(j)} (it plays λ_{e,j}), and backwards
ROOT --ȳ_e / y_e--> CLASS_{χ(i)}, CLASS_{χ(j)} --ȳ_e / y_e--> CLASS_{χ(j)}.  These definitions do
not clash: CLASS_c has a y_e-transition only if c ∈ {χ(i), χ(j)}, and χ(i) ≠ χ(j); ROOT has one
y_e- (resp. ȳ_e-) transition per e.  The map r ↦ ROOT, u_i ↦ CLASS_{χ(i)}, λ_{e,i} ↦ ROOT,
λ_{e,j} ↦ CLASS_{χ(j)} sends every transition of F_{W_G} to a transition of the simulator and
preserves answers, so by induction every walk's state is the image of the room reached and the
answer is admissible.  Hence min = K+1 with K = χ(G).  3-colourability ↔ min ≤ 4. ∎
Checked by SAT for 25 random graphs × 2 models (E6).

---

## 7. Remarks on the model and on what the gadgets mean physically

* **Aliasing is the physical source of hardness in Theorem 1.**  The only nondeterminism in W is
  that several beams in one room carry the same label.  If the sensor could tell every beam of a
  room apart, Proposition 5 applies (NP) unless the start is unknown.
* **Rooms with "any answer" (closets, shadows, junctions, corridor pieces)** are don't-care
  areas; Theorem 1(b) removes multi-answer regions altogether at the price of |C| copies of each
  shadow and closet.  The task is then a zone partition of the map, and the estimator must name a
  zone the robot may be in.
* **Holes are used.**  Closets loop on every label (a ring corridor with one beam), and parallel
  edges need parallel corridors.  In a simply connected polygon with chord beams the region graph
  is a tree; then a walk reading the same label twice in a row must cross two different beams in
  the same direction, so no region set can absorb all strings, and our closets cannot exist.
  Whether minimal estimator design is NEXP-hard for simply connected environments is open
  (NP-hard by Proposition 5).
* **Directional vs. undirected beams.**  Zhang–Shell's motivating example (after Tovar et al.)
  uses beams that sense neither identity nor direction; Theorem 1 covers that model too, with 4
  clock letters instead of 2 (a reversal across a beam re-reads its label, and the period-4
  clock with crossing times differing by 2 mod 4 makes every reversal and every turn at a
  crossroads read an unexpected letter).
* **Number of labels.**  With a single undirected label the derived filter has one observation,
  and the paper shows that this case is coNP-complete.  We need 4 (directional) / 6 (undirected)
  labels for NEXP-hardness; the exact threshold is open.

---

## 8. Where the hardness lives: reversible worlds without aliasing

### 8.1 Information preservation

Call a filter over Λ ⊔ Λ̄ *reversible deterministic* if every vertex has at most one successor
per letter and u --λ--> v ⇔ v --λ̄--> u.  Two-way directional worlds without aliasing are
exactly of this kind; with an unknown start among r docks the derived filter is a union of r
such components.  Let red(w) be the free reduction of w (cancel λλ̄ and λ̄λ).

**Lemma 9.** In a reversible deterministic filter, δ(v, w) = δ(v, red(w)) whenever δ(v, w) is
defined.  Hence V(w) = {δ(v₀, red(w)) : v₀ ∈ V₀, δ(v₀,w) defined} ⊆ V(red(w)): the information
state after any motion is the information state after its reduced motion, minus the components
in which a probe failed.

*Proof.* If δ(v,wλ) = v' is defined then v' --λ̄--> δ(v,w), and this is the unique λ̄-successor of
v', so δ(v, wλλ̄) = δ(v,w); symmetrically for λ̄λ.  Induction on the number of cancellations. ∎

So in such a world nothing the robot has learned is ever forgotten: a backward motion
re-exposes the earlier information state.  All known NEXP-hardness proofs for PFDM (the paper's
Sections 4–5 and the union-of-DFAs variant) store a 3-colouring by letting a minimal simulator
*merge* the states of u♯ and v♯ for addresses u ≠ v of the same colour, which is possible only
because those information states agree on every future.  In a reversible world the future ♯̄
(go back through the ♯-door) followed by the bit query σ_i re-exposes u, and u♯, v♯ become
incompatible.  More generally the robot can "edit" the address by backing up and re-entering
other bits, which forces any merge to be consistent with all edited addresses.

**Computational confirmation (E7).** We made the union-of-DFAs instance F_U two-way (every
beam directional, distinct labels per room, start among the docks).  ℓ=1: the minimum stays 11
(no merge is needed there).  ℓ=2, G=C₄ (YES; the one-way minimum is 21, attained only by
simulators that merge two same-coloured addresses): in the reversible world there is a fooling
clique of size 28 (greedy over all 193 information states) and **no simulator with 21,…,29
states** (SAT, `runs/reversible2_C4.log`); the same holds for the edgeless graph
(`runs/reversible2_empty.log`, clique 28, ≤29 UNSAT).  So the gap between YES (21) and NO (≥22)
that the reduction relies on is wiped out by reversibility: the minimum jumps by ≥ 9 states for
both graphs we tried (C₄ and edgeless), and nothing visibly depends on colourability.  This is
evidence, not a proof, that a different idea is needed for reversible worlds.

### 8.2 Open problem

**Is BEAM-PFDM NEXP-hard for two-way worlds without aliasing and with an unknown start among r
docks (equivalently: for unions of reversible deterministic filters)?**  It is NP-hard
(Proposition 5, r=1) and in NEXP.  Lemma 9 shows that a proof must store its exponential
certificate without merging information states that a backward motion can tell apart; we do
not know whether this is possible, nor whether the problem drops to PSPACE or NP.  This is the
one physically natural cell of the table that is not settled, and it isolates *irreversible
information loss* (one-way motion or sensor aliasing) as the feature that the known
NEXP-hardness proofs need.

---

## 9. Literature (what was searched)

* arXiv API: all:"combinatorial filter(s)"; abs: beam AND robot AND filter; abs: "combinatorial"
  AND filter AND robot AND hard; abs: planar AND automata AND NP-hard; abs: "inverse automata"
  AND complexity; abs: "information space" AND minimal AND robot AND sensor; author listings of
  D. Shell, J. O'Kane and Y. Zhang (all of Shell's arXiv papers through 2025: sensor
  eventification 2407.00563, limits of specifiability 2503.05623, FPT filter reduction
  2309.06664, MZCC 2209.04567, output commitment 2204.00184, nondeterminism 2107.07111, covers
  2002.07153, constraints 2011.03471, improper reduction 1703.00812, procrustean graphs
  1807.08856, …).  None of them studies the complexity of minimal estimators for filters
  derived from a planar environment, or any reduction from general filters to beam worlds.
  Semantic Scholar was rate-limited (HTTP 429) throughout and could not be used.
* Known related facts: Tovar, Cohen, Bobadilla, Czarnowski, LaValle (ACM TOSN 2014) introduce
  beam-detector filters and pose filter reduction; O'Kane–Shell (T-ASE 2017) prove FM
  NP-complete for deterministic filters by 3-colouring; Saberifar–Mohades–Razzazi–O'Kane (JCSS
  2017) report hardness for special classes of *deterministic* filters (from the bibliography
  of the repository; full text not accessible here).  Book and Chandra (Acta Inf. 1976,
  "Inherently nonplanar automata") show that every regular language has a planar NFA but not
  always a planar DFA; their constructions do not preserve output-simulation minima, and the
  impossibility of planar DFAs is consistent with our need for nondeterminism (shadows) in
  Theorem 1 and for a special (tree-shaped) instance in Theorem 4.  Crossover gadgets by
  time-multiplexing are classical in planar reductions; the clocked crossover with shadow
  detection for *output simulation* is, as far as we found, new.

---

## 10. Computational evidence (all code from scratch in this folder)

Solver: `filt.py` (subset construction; exact SAT encoding of "a deterministic simulator with k
states exists", python-sat/Glucose4; sound symmetry breaking by fixing a fooling clique that is
*recomputed inside the filter under test* by BFS on pairs of information states).
`test_sat_vs_brute.py` validates the SAT encoding against brute force over all DFAs with ≤3
states.  Absorbing all-answer regions are collapsed to one state TOP (exact: any information
state containing absorbing regions whose answers cover C admits everything forever).

* **E0** `python3 test_sat_vs_brute.py 7 150` → `SAT == brute force on 150 random filters`.
* **E1 (Theorem 1, random filters).** `python3 test_universality.py S 60` for S=12,13 (120 checks
  each) and S=11 (44 checks): every line `SAT@min=True UNSAT@min-1=True` for both models, i.e.
  min(W) = min(F); also checks V_W(h(s)) = V_F(s) and the shadow/closet invariants on random
  strings.  Biased to harder instances: `python3 test_universality_hard.py 21 25` and `… 22 25`
  (only min(F) ≥ 3; 88 world checks, min(F) ∈ {3,4}, worlds up to 1000+ information states and
  80 crossings): all equal.  Total 372 world checks, 0 mismatches.
* **E2 (ablation: the gadgets are needed).** `python3 test_ablation.py 5 30` removes the shadows,
  the room closets, or the clock separation at crossroads: equality fails on random instances
  (e.g. min(F)=1 but min(W)=3 or 4 without shadows/closets, 2 without separation).
* **E3 (realisation).** `python3 test_realize.py 1 8`: grid worlds for 8 random filters and for
  the paper's ℓ=1 hard instance, both models; flood fill reproduces exactly the regions and
  transitions of W (largest: 6610 regions, 373 464 free cells, 71 760 beams).  `render.py`
  draws the directional world of the paper's running example F_ex (`world_Fex.png`; min(F_ex) =
  min(world) = 3).
* **E4 (the paper's hard instances as planar beam worlds).** `test_hard.py`: F(N,ℓ) built from the
  written Construction con:F.  ℓ=1 (edge, k=11): in both worlds the fooling clique of size 11 is
  verified inside the world and a simulator with 11 states exists (directional: by SAT;
  both: `test_hard_upper.py l1edge`, the self-loop extension of an 11-state simulator of F is
  checked to simulate the world exactly).  ℓ=2, C₄ (YES, k=21): clique 21 verified in the worlds
  (9454 / 17284 information states), and `test_hard_upper.py l2C4` verifies a 21-state simulator
  of each world.  ℓ=2, K₄ (NO): no 21-state simulator of F (SAT); for the worlds the lower bound
  is the (≥) half of Theorem 1 (SAT confirms ≤20 UNSAT in both worlds; the k=21 SAT call on the
  9128 / 16688-state worlds did not finish within our time budget).
* **E5 (Theorem 4)** `python3 oneway.py l1edge|l2C4|l2K4`: deterministic tree components; 11 /
  21 / >21 as stated in Section 5.
* **E6 (Proposition 5)** `python3 test_tree_np.py 3 25`: min(two-way W_G) = χ(G)+1 in both models
  for 25 random graphs.
* **E7 (Section 8)** `python3 test_reversible.py` (ℓ=1: 11), `python3 test_reversible2.py C4`,
  `python3 test_reversible2.py empty` (ℓ=2: k=21..29 UNSAT for both), `python3 rev_clique.py 20`
  (greedy cliques: C₄ 28, empty 28, K₄ 25).
* **E8 (Theorem 1(b))** `python3 test_single_output.py 4 20`: one answer per region, 40 checks, all
  equal.

---

## 11. Self-review (hostile referee)

* **What is proved from scratch here:** Theorem 1 (Lemmas 6–8, the (≥)/(≤) argument, Lemmas
  10–11 for the grid realisation), Theorem 1(b), Theorem 3 (directional), Proposition 5,
  Lemma 9.  **What is inherited:** every hardness *source* is a theorem of the paper (Thm main,
  Thm B, Thm A, Thm unary/Prop k1, Thm approx, Thm nocert, Thm union with Lemma FU-proj and Lemma
  source).  If one of those is wrong, the corresponding item of Corollary 2 / Theorem 4 falls,
  but Theorem 1 (min(F_W)=min(F)) does not.
* **Lemma 6 is the crux** and depends on the complete list of out-transitions of each region;
  that list was derived by hand from (B1)–(B5) and the label-distinctness facts (L1),(L2), and
  is checked mechanically (`check_blocks` in E1 compares V_W(h(s)) with V_F(s) and checks the
  shadow/closet invariants on random strings for every test instance).  A subtle point: in the
  directional model a room has *no* unbarred clock transition, so off-pattern unbarred clock
  letters at phase 0 crash rather than reach a closet (Lemma 7 handles this case); in the
  undirected model the room closet is needed exactly there.  The ablations (E2) show that
  each gadget is needed.
* **The grid layouts** of `realize.py` are not the ones in the proof of part (c) (that uses a
  visibility representation); they are an independent, mechanically verified explicit
  construction.  The size bound O((n+M)²) cells is polynomial but not small: the ℓ=1 hard
  instance needs ~3·10⁵ cells.
* **Physical meaningfulness, honestly:** the hard worlds are worst-case, built by a reduction,
  and use (i) aliasing (many beams with the same label in one room — this is unavoidable by
  Proposition 5 unless the start is unknown and motion one-way), (ii) holes (closet rings,
  parallel corridors), (iii) don't-care regions or, in variant (b), a zone partition with
  |C| copies of every gadget, (iv) 4 directional / 6 undirected beam labels.  The k=1 case
  ("can one fixed answer always be given?") is PSPACE-hard, which is a striking statement for
  simple-looking robot tasks.  Theorem 3's "accountable only after the entry gate" is a
  modelling choice; without it, global localisation with all regions initial changes the
  specification, and we have no theorem for that variant.
* **Computational evidence for Theorem 3 is weak** (only 4 tiny instances, min=1; the
  subset construction of the all-regions-initial world blows up), so Theorem 3 rests on its
  written proof.
* **Undirected global localisation** is mentioned as a remark only and not claimed.
* **Open:** reversible worlds without aliasing and unknown start (Section 8.2); simply connected
  environments with aliasing; the minimal number of beam labels (between 2 and 4 directional,
  2 and 6 undirected; 1 undirected label is coNP-complete).
