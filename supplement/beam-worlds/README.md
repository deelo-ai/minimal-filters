# Minimal estimators for robots in beam worlds: exact transfer of all hardness results, and a k=1 classification by physical features

> **Supports:** robotics paper Lemma 4.1, Thm 4.2, Cor 4.3, Prop 4.4, Thm 5.1.
>
> **Read the paper first;** this is the working report behind it, written during the research rounds
> (see [`docs/PROCESS.md`](../../docs/PROCESS.md)). The `refute*/` subfolders hold the checking agents' reports.
>
> **Internal labels used below:** Lemma 1 = Lemma 4.1; Theorem 1 = Thm 4.2; Proposition U = Prop 4.4; Theorem R = Thm 5.1.
>
> **Quick check** (from the repository root): `(cd supplement/beam-worlds/v2 && python3 -B onelabel.py 4 1000)`

Track **robot**, deepening pass. This file is self-contained. All code is in
`supplement/beam-worlds` (first pass) and in its subfolder `v2/` (this pass, with an independent solver).
The Lean files are in `lean/`. Section 10 lists the commands and their outputs.

## 0. What is new in this pass, and what changed

**Corrections required by the refuters (all applied):**

1. *One undirected label.* The first pass claimed this case is "coNP-complete (paper, one
   observation)". **That claim was false.** The correct statement is Proposition U: with a single
   undirected beam label, every world has min ≤ 2, and min = 1 is decided by intersecting three
   colour sets. The two-state part is machine-checked in Lean.
2. *Former Theorem 3 (entry gate).* It is now Remark 3. A uniquely labelled entry beacon
   re-localises the robot exactly, so this is the known-start problem in disguise. It is not a
   result about global localisation.
3. *Theorem 4.* The hypothesis now reads "the **outgoing** gates of each room carry pairwise distinct
   labels". The old wording ("all beams of a room") was false: a room can have two incoming gates
   labelled 0 and 1. The result is stated as what it is: the paper's union-of-DFAs theorem with
   r disconnected buildings, plus a routine tree realisation. The argument that replaces the witness DFAs is now written out.
4. *Proposition 5.* It now credits O'Kane–Shell and the paper's tree filter F_G.
5. *Corollary 2.* Every lower bound in it is now explicitly marked as inherited from the paper.
   The ε in the time and encoding bounds degrades by the polynomial degree of Theorem 1(c).

**New results:**

* **Theorem R: minimal estimators at k = 1 are classified by physical features.** The question
  is "can one fixed answer always be given?". The answer depends on the features of the world as follows:

  | sensor aliasing | start | motion | "min ≤ 1" |
  |---|---|---|---|
  | allowed | known | two-way | **PSPACE-complete** (Thm 1 + paper) |
  | none | known | any | **in P** (trivial) |
  | none | one of r docks | one-way gates (planar, 5 labels) | **PSPACE-complete** (Thm R(c), new) |
  | none | one of r docks, or any set of start regions | two-way (directional or undirected) | **coNP-complete** (Thm R(d), new) |

  So for unknown-start worlds without aliasing, **reversibility of motion alone lowers the
  k = 1 problem from PSPACE to coNP** (unless coNP = PSPACE). The first pass had this only
  as a heuristic ("irreversible information loss"); here it is a theorem at k = 1. The key
  combinatorial lemma (the probing characterisation, Lemma R2) is **machine-checked in Lean 4**
  (`lean/RevProbe.lean`, no `sorry`, standard axioms only).
* **Fewer labels, still exact.** Theorem 1 now needs only **5 undirected labels** (was 6). It
  uses a 3-letter clock with pattern c₀c₁c₀c₂. With directional beams it needs 4 labels, as before.
  Through the exact transfer, the paper's unary and binary results give a label table
  (Proposition L): undirected 1 label is in P; undirected 4 labels is coNP-hard; undirected 5
  labels is NEXP-complete; directional 3 labels is coNP-hard; directional 4 labels is
  NEXP-complete. **Negative finding:** the obvious way to save more labels does not keep the
  minimum. That way identifies the data letters with clock letters, which would give 2
  directional or 3 undirected labels; SAT finds counterexamples (Section 2.5).
* **Exact minima for the reversible ℓ=2 worlds.** The refuters asked for these. The two-way
  versions of the paper's union-of-DFAs instance have minimum **33** for C₄ (a YES instance),
  **29** for K₄ (a NO instance) and **≥ 35** for the edgeless graph (YES). The one-way minima are
  21 / ≥22 / 21 (computed for C₄ and K₄; 21 for the edgeless graph by the paper's theorem). Reversibility does not merely blur the YES/NO gap of the reduction: it
  **inverts** it on these instances. Two independent SAT codes agree.

---

## 1. The physical model

**Grid beam worlds.** A *world* is W = (Φ, B, R₀, κ).

* Φ ⊂ ℤ² is a finite set of free cells (an occupancy grid). The robot moves between
  4-adjacent free cells.
* B is a set of *beams*. A beam is a cell boundary between two 4-adjacent free cells and has a
  *label* λ ∈ Λ.
  * *Directional model*: each beam has an orientation. Crossing it along the orientation
    observes λ; crossing it against the orientation observes λ̄.
  * *Undirected model*: either crossing observes λ.
  * *One-way model*: each beam is a one-way gate, crossable only along its orientation, and the
    crossing observes λ.

  Several beams may share a label. This is *aliasing*.
* The *regions* are the connected components of free space minus the beams. R₀ ≠ ∅ is the set
  of possible start regions, and κ(R) ⊆ C, κ(R) ≠ ∅, is the set of admissible answers in region R.

**The derived filter** F_W has the regions as vertices, initial set R₀ and colours κ. Every
possible crossing from region R to region R' observing z gives a transition R --z--> R'.

**Lemma 1.** The set of regions consistent with the observation string s, starting anywhere in
R₀, is V_{F_W}(s).

*Proof.* Inside a region the robot reaches every cell without observing anything. A motion
alternates such moves with single crossings, and each crossing is a transition of F_W.
Induction on |s|. ∎

So a minimal estimator (union semantics) for W has min(F_W) states.

**BEAM-PFDM** asks: given W (explicitly) and k, is min(F_W) ≤ k? F_W is computable by flood
fill, so the paper's upper bounds apply: NEXP for k in binary, PSPACE for polynomial k.

**No aliasing** means:
* directional model: the *signed* labels readable when leaving a region are pairwise distinct;
* undirected model: the labels of the beams of a region are pairwise distinct;
* one-way model: the labels of the outgoing gates of a region are pairwise distinct.

In all three models F_W is then deterministic from every vertex.

---

## 2. Theorem 1 (exact universality), with 4 directional or 5 undirected labels

**Theorem 1.** There is a polynomial-time map F ↦ W from filters F = (V, V₀, Y, τ, C, c) with
V₀ ≠ ∅ to grid beam worlds W with one start region, such that **min(F_W) = min(F)**.

* (a) The directional model uses labels Y ⊔ {σ₀, σ₁}. The undirected model uses labels
  Y ⊔ {c₀, c₁, c₂}.
* (b) If F is vertex single-output and its initial vertices share a colour, then W can be
  chosen with |κ(R)| = 1 for every region R.
* (c) W has polynomially many free cells.

### 2.1 Construction

**Single start.** By the paper's Lemma merge, we may assume one initial vertex ι. This keeps
every simulator.

Let E be the set of transitions e = (u_e, y_e, v_e).

**Drawing.** Put the vertices as boxes on the x-axis. Each edge e gets a private tail port, a
private head port and a private height h_e. It is drawn up from its tail port to height h_e,
then horizontally, then down to its head port. Every intersection point (a *crossing*) lies on
exactly two edges: one in the vertical role, one in the horizontal role. The crossings along an
edge are linearly ordered from tail to head, and replacing each crossing by a vertex gives a
plane graph.

**Clock times.** Let m = 2 (directional) or m = 4 (undirected). The residues are:

| role | directional | undirected |
|---|---|---|
| vertical | ρ = 0 | ρ = 0 |
| horizontal | ρ = 1 | ρ = 2 |

For edge e with crossings x₁, …, x_r in order:
* τ_e(x₁) is the least integer ≥ 2 that is ≡ ρ(role of e at x₁) (mod m);
* τ_e(x_{i+1}) is the least integer > τ_e(x_i) that is ≡ ρ(role of e at x_{i+1}) (mod m).

Let T := 1 + max(1, all crossing times). The clock letters are:
* directional: L(t) = σ_{t mod 2};
* undirected: L(t) = λ(t mod 4), with λ(0), λ(1), λ(2), λ(3) = c₀, c₁, c₀, c₂.

Put L_e(1) := y_e and L_e(t) := L(t) for t ≥ 2. The block of y ∈ Y is
h(y) := y·L(2)·L(3)⋯L(T+1), and h extends to Y* by concatenation. Λ := Y ⊔ {clock letters}.
The facts used later are:

* **(L1)** Consecutive clock letters differ: L(t) ≠ L(t+1) for t ≥ 2. Also L(2) ∉ Y, since Y is
  disjoint from the clock letters.
* **(L2)** At every crossing, with e at time t and f at time s:
  * directional: L(t+1) ≠ L(s+1), by the different parities;
  * undirected: {t, s} ≡ {0, 2} (mod 4), so L(t) = L(s) = c₀ and {L(t+1), L(s+1)} = {c₁, c₂}.

  In both models, L(t+1) differs from the three other letters at the junction: the backward
  letters L(t), L(s) and f's forward letter L(s+1). (Directional backward letters are barred,
  so they differ from every unbarred letter.)

**Regions** (abstract vertices of W):

| region | what it is | colour |
|---|---|---|
| rooms | the vertices of F | c(v) |
| junctions J_x | one per crossing x | C |
| path pieces p_{e,t} | 1 ≤ t ≤ T, t not a crossing time of e | C |
| shadows q_{u,y,t} | u ∈ V, y ∈ Y, 1 ≤ t ≤ T | C |
| closets K_{u,y} and K_u | | C |

Write P_e(0) = u_e, P_e(T+1) = v_e, P_e(t) = J_x if t = τ_e(x), and P_e(t) = p_{e,t} otherwise.

**Beams** (a, λ, b). In the directional model a beam is oriented a → b; in the undirected model it is unordered.

* **(B1)** (P_e(t−1), L_e(t), P_e(t)) for every edge e and 1 ≤ t ≤ T+1.
* **(B2)** (u, y, q_{u,y,1}) and (q_{u,y,t−1}, L(t), q_{u,y,t}) for 2 ≤ t ≤ T.
* **(B3)** (K, λ, K) for every closet K and every λ ∈ Λ.
* **(B4)** For every shadow q = q_{u,y,t} and every signed letter w ≠ L(t+1): a door, so that
  crossing from q into K_{u,y} reads w. That is, (q, λ, K_{u,y}) if w = λ, and (K_{u,y}, λ, q) if
  w = λ̄. The signed letters are Λ ⊔ Λ̄ in the directional model and Λ in the undirected one.
* **(B5)** Directional: (K_u, λ, u) for every λ ∈ Λ, so that u → K_u reads λ̄. Undirected:
  (u, c_i, K_u) for every clock letter c_i.

**Out-transitions** (read off (B1)–(B5)):

* **Room u.**
  * On y ∈ Y it goes to P_e(1) for each edge e with u_e = u and y_e = y, and to q_{u,y,1}.
  * Its other transitions are backward into entering edges (on \overline{L(T+1)} in the directional model, on L(T+1) in the undirected one) and into K_u (on every barred letter in the directional model, on every clock letter in the undirected one).
  * So a room's Y-transitions are exactly the forward ones, and in the directional model a room has no unbarred clock transition.
* **Path piece p_{e,t}.** Forward on L(t+1). Backward on the reverse of L_e(t), which differs from L(t+1) by (L1).
* **Junction J_x.** Two forward letters and two backward letters, as in (L2).
* **Shadow q_{u,y,t}.** Forward on L(t+1), to q_{u,y,t+1} if t < T. On every other signed letter, a door to K_{u,y}. Also backward to its predecessor.
* **Closet.** Every letter loops.

### 2.2 On-pattern strings

Let Π be the set of strings w over unbarred letters such that, with t = ((i−1) mod (T+1)) + 1 for
each position i:
* w_i ∈ Y if t = 1;
* w_i = L(t) otherwise.

Every w ∈ Π can be written uniquely as w = h(s)·r with s ∈ Y*. The remainder r is either ε
(phase 0) or y·L(2)⋯L(t) with 1 ≤ t ≤ T (phase t).

**Lemma 6.** For w ∈ Π:
* at phase 0, V_W(w) = V_F(s);
* at phase t ≥ 1, V_W(w) = {P_e(t) : u_e ∈ V_F(s), y_e = y} ∪ {q_{u,y,t} : u ∈ V_F(s)}.

*Proof.* Induction on |w|.

* **Phase 0 → 1.** By the room out-transitions, the y-successors of a room are exactly the forward pieces P_e(1) with y_e = y, and the shadow q_{u,y,1}.
* **Phase t → t+1, 1 ≤ t ≤ T−1** (reading L(t+1)):
  * A path piece has the single L(t+1)-successor P_e(t+1), by (L1).
  * A junction J_x in V_W(w) is there as P_e(t) for an edge e active in this block. It cannot be there as P_f(s), because s ≠ t. Its only L(t+1)-successor is P_e(t+1), by (L2).
  * A shadow q_{u,y,t} has the single L(t+1)-successor q_{u,y,t+1}, because L(t+1) is its only letter without a door.
* **Phase T → 0** (reading L(T+1)):
  * P_e(T) is a path piece, because crossing times are ≤ T−1. It goes to v_e only.
  * Shadows q_{u,y,T} have no L(T+1)-transition.
  * So V_W = {v_e : u_e ∈ V_F(s), y_e = y} = V_F(sy). ∎

**Lemma 7.** Let w ∈ Π, and let z be a signed letter with wz ∉ Π and V_W(wz) ≠ ∅. Then a closet
lies in V_W(wzx) for every x.

*Proof.*
* **Phase t ≥ 1.** A shadow q_{u,y,t} lies in V_W(w), and z ≠ L(t+1), so the door on z leads to K_{u,y}.
* **Phase 0.** Here z ∉ Y.
  * Directional: if z is barred, every room u has u --z--> K_u. If z is an unbarred clock letter, no room has a z-transition, which contradicts V_W(wz) ≠ ∅.
  * Undirected: z is a clock letter, and every room u has u --z--> K_u.
* Closets loop on every letter, so once present they stay. ∎

**Corollary 8.** For w ∈ L(W):
* if w = h(s), then C(W, w) = C(F, s);
* otherwise C(W, w) = C.

Moreover, h(s) ∈ L(W) iff s ∈ L(F).

*Proof.* If w ∈ Π, use Lemma 6: at phase ≥ 1 a shadow, coloured C, is present. If w ∉ Π, let w₀
be its longest prefix in Π and apply Lemma 7. ∎

### 2.3 Proof of min(F_W) = min(F)

**(≥)** Let D' be a simulator of W with initial state q₀. Define D over Y by
δ_D(q, y) := δ_{D'}(q, h(y)). For s ∈ L(F) we have h(s) ∈ L(W) ⊆ L(D'), and
δ_D(q₀, s) = δ_{D'}(q₀, h(s)), whose colour lies in C(W, h(s)) = C(F, s). So D simulates F.

**(≤)** Let D be a simulator of F with m states, which we may take complete and single-output.
Let D' be D with a self-loop on every letter outside Y: clock letters and barred letters. This is
possible because Y is disjoint from the clock letters. For w = h(s), δ'(q₀, w) = δ(q₀, s), whose
colour lies in C(F, s). For every other w, C(W, w) = C by Corollary 8. ∎

**Part (b).** Replace every shadow chain and every closet by |C| copies, the copy for γ coloured
{γ}, and give junctions and path pieces one fixed colour. Lemmas 6 and 7 hold for every copy.
The union of the copies' colours is C, so Corollary 8 and the proof are unchanged.

**Part (c).** Use Lemmas 10 and 11, which are unchanged from the first pass (robot.md §3.6).
* Lemma 10: a planar beam multigraph with loops is realised as an O((n+M)²)-cell grid world, via a visibility representation (Rosenstiehl–Tarjan; Tamassia–Tollis). This is cited, not re-proved.
* Lemma 11: the beam multigraph of W(F) is planar. It is the plane graph of the drawing, with subdivided edges, with fans (shadow chains plus closet) and closets with loops glued at the rooms.

The explicit layouts of `realize.py` are a separate, mechanically flood-fill-checked layout, and serve as evidence.

### 2.4 Corollary 2 (transfer; all lower bounds inherited from the paper)

For BEAM-PFDM with one known start region:

1. **NEXP-complete** with k in binary, already with 4 directional or 5 undirected labels, and
   already for a yes/no task with one answer per region.
   * Source: paper Thm main, Thm B (|Y| = 2; threshold (|Y|+1)k+1), and Thm A with Theorem 1(b).
2. **PSPACE-complete for every fixed k ≥ 1**, with the same labels, and for k ≤ poly(n).
   * Source: paper Prop k1, Remark twoletters / Prop 2x2pspace.
3. **Not in NP ∪ coNP**; in PSPACE iff PSPACE = NEXP; no 2^{n^ε}-time algorithm for some ε > 0;
   no subexponential SAT/ILP encoding.
   * Source: paper Cor main, Thm nocert. The ε shrinks by the polynomial degree of Theorem 1(c).
4. **NEXP-hard to approximate** within any ρ < 3/2.
   * Source: paper Thm approx. Theorem 1 preserves the ratio exactly.

*Proof.* Compose each of the paper's reductions with Theorem 1, which is polynomial and keeps
min. Membership: flood fill, then the paper's upper bounds. ∎

The PSPACE-hardness at k = 1 is NFA universality (Meyer–Stockmeyer), made physical. It needs
aliasing; see Theorem R.

### 2.5 Labels: Proposition L, and a negative finding

**Proposition L.**
* (i) One undirected label: min ≤ 2, and min is computable in polynomial time (Prop U, Section 3).
* (ii) Undirected with 4 labels, or directional with 3 labels: coNP-hard for every fixed k.
  * Theorem 1 with |Y| = 1 transfers the paper's Thm unary-alph, which is coNP-hard for every fixed k with one colour per vertex.
* (iii) Undirected with 5 labels, or directional with 4: NEXP-complete (k binary) and
  PSPACE-complete for every fixed k (Corollary 2).
* Open: undirected with 2–3 labels, and directional with 1–2 labels.

**Negative finding (why not fewer).** A tempting saving identifies Y with clock letters:
* directional: Y = {σ₀, σ₁}, 2 labels;
* undirected: Y = {c₁, c₂}, clock c₀c₁c₀c₂ with L(2) = L(T+1) = c₀, 3 labels.

Lemmas 6–7 still hold for this variant. The (≤) direction breaks: a simulator can no longer
ignore clock letters, because they are also data, so it must count the phase. SAT confirms that
min is then *not* preserved: for example, min(F) = 2 or 4 but no simulator of W of that size
exists (`v2/logs/neg/*.log`: 95 failures among 181 checks, both models). We therefore claim only 4 and 5
labels.

The 3-letter undirected clock is necessary in its shape. With the period-3 pattern c₀c₁c₂,
(L2) fails, and SAT finds mismatches (`v2/logs/ablation_und5bad.log`).

---

## 3. Proposition U (one undirected label)

**Proposition U.** Let F be a filter over one letter ℓ whose transition relation is symmetric,
that is, F = F_W for any world with one undirected label, with aliasing and any start set
allowed. Write V_n = V(ℓⁿ) and C_n = C(V_n).
* If V₁ = ∅, then L(F) = {ε} and min(F) = 1.
* Otherwise min(F) = 1 if C₀ ∩ C₁ ∩ C₂ ≠ ∅, and min(F) = 2 if not.

So min(F) is computable in linear time, and **min(F) ≤ 2 always**.

*Proof.*
* **Monotonicity.** For n ≥ 0 we have V_{n+1} ⊆ V_{n+3}: if v ∈ V_{n+1} is reached from u ∈ V_n, then v → u → v by symmetry.
* **Two parity chains.** Hence C₁ ⊆ C₃ ⊆ ⋯ and C₂ ⊆ C₄ ⊆ ⋯. Since V₁ ≠ ∅ and V₂ ⊇ {u ∈ V₀ : u has a neighbour} ≠ ∅, every V_n is non-empty and L(F) = ℓ*.
* **Two states suffice.** Choose y ∈ V₀ with a neighbour z, so z ∈ V₁. Then y ∈ V_{2k} and z ∈ V_{2k+1} for all k (formalised in Lean: `OneLabel.two_states`). The two-state estimator answers a colour of y after an even number of crossings and a colour of z after an odd number; it is always correct.
* **When one state suffices.** One state suffices iff some colour lies in every C_n. By the two chains, ⋂_n C_n = C₀ ∩ C₁ ∩ C₂. ∎

This corrects the first pass. A symmetric unary filter is far from the paper's coNP-hard unary
instances, which need directed cycles of coprime lengths. Evidence: `python3 onelabel.py 4 1000`
compares the formula, a lasso enumeration and exact SAT on 1000 random symmetric unary filters
with aliasing and up to 3 initial vertices, with 0 mismatches.

---

## 4. Theorem R: minimal estimators at k = 1, classified by physical features

**Theorem R.** Consider BEAM-PFDM with k = 1 ("is there one fixed answer that is always
admissible?").

* **(a) Aliasing, known start, two-way:** PSPACE-complete (Corollary 2).
* **(b) No aliasing, known start:** in P. F_W is deterministic, and min ≤ 1 holds iff some colour
  lies in κ(R) for every region R reachable from the start.
* **(c) No aliasing, unknown start among r docks, one-way gates:** PSPACE-complete, already for
  worlds whose components are planar, with 5 labels and two answers, one answer per region.
* **(d) No aliasing, two-way (directional or undirected), any set of start regions:**
  coNP-complete. More generally, for every union of reversible deterministic filters,
  "min ≤ 1" is in coNP. Hardness holds already for components that are planar, with two
  answers and one answer per region.

Hence, for unknown-start worlds without aliasing, one-way motion makes the k = 1 question
PSPACE-complete, while two-way motion makes it coNP-complete. Unless coNP = PSPACE, reversibility
strictly lowers the complexity.

### 4.1 Reversible filters and probes

**Setting.** Σ is an alphabet with an involution z ↦ z̄:
* directional: λ ↦ λ̄;
* undirected: the identity.

F is *reversible deterministic* if δ(u, z) is at most one vertex, and δ(u, z) = v implies
δ(v, z̄) = u. Two-way worlds without aliasing are exactly of this kind.

**Notation.**
* The initial vertices are x₁, …, x_r, called *hypotheses*.
* L_i := {w : δ(x_i, w) defined}. These are prefix-closed languages.
* V(w) = {δ(x_i, w) : w ∈ L_i}.
* back(w) is w reversed, with every letter replaced by its involution image.
* Each δ(·, z) is injective: δ(u, z) = δ(u', z) = v gives u = δ(v, z̄) = u'.

**Lemma R1 (probes).**
* (i) If δ(x, w) = y, then δ(y, back w) = x.
* (ii) Hence δ(x, w·back w) = x whenever δ(x, w) is defined. So the probe w·back w either kills
  the run or returns it to its start.
* (iii) Lemma 9 (cancellation): if δ(x, u·z·z̄·v) is defined, it equals δ(x, uv).

*Proof.* (i) is by induction on w, using δ(s, z) = s₁ ⇒ δ(s₁, z̄) = s. (ii) follows from (i).
(iii) δ(δ(x, uz), z̄) = δ(x, u). Machine-checked: `RevProbe.run_back`, `run_probe`,
`run_cancel`. ∎

**Lemma R2 (characterisation; machine-checked as `RevProbe.refute_iff`).** Let Sup(i) := {j : L_i ⊆ L_j}; note i ∈ Sup(i). For a colour c, the following are equivalent:
* (1) some w ∈ L(F) has c ∉ C(F, w);
* (2) there are i and u ∈ L_i such that c ∉ c(δ(x_j, u)) for every j ∈ Sup(i).

*Proof.*
* **(1) ⇒ (2).** This direction needs no reversibility (Lean: `refute_imp_char_general`). Pick
  i with w ∈ L_i, and let u = w. For j ∈ Sup(i) we have w ∈ L_j, so δ(x_j, w) ∈ V(w), and c is
  not its colour.
* **(2) ⇒ (1).**
  * For every j ∉ Sup(i), choose v_j ∈ L_i ∖ L_j.
  * Let P be the concatenation of the probes v_j·back(v_j) over all j ∉ Sup(i), and let w = P·u.
  * By Lemma R1(ii), every probe returns x_i to x_i. It also returns every x_j with j ∈ Sup(i),
    because v ∈ L_i ⊆ L_j.
  * Every hypothesis outside Sup(i) is killed by its own probe, and once killed it stays killed.
  * Hence V(w) = {δ(x_j, u) : j ∈ Sup(i)}. It is non-empty and avoids c. ∎

**Lemma R3 (group structure).** Fix i and S = Sup(i) = {j₁, …, j_m}.
* Let A be the set of vertices δ(x_i, u), u ∈ L_i. Fix for each a ∈ A a word p_a with δ(x_i, p_a) = a, for example a BFS tree path.
* Call γ ∈ L_i *closed* if δ(x_i, γ) = x_i. Let Ω_j := {δ(x_j, γ) : γ closed}, the *fibre* of j, with Ω := ⊔_j Ω_j.

Then:

* (i) Every closed γ permutes each Ω_j, by π_γ(y) := δ(y, γ). The set H := {π_γ} is a subgroup
  of Sym(Ω). It is generated by π_{g_e} for the edges e = (a, z, b) of A, where
  g_e := p_a·z·back(p_b). All Ω_j can be computed by BFS, and |Ω| ≤ r·|V|.
* (ii) The tuples reachable over a are exactly the shifted images of the group:
  {(δ(x_j, u))_{j∈S} : u ∈ L_i, δ(x_i, u) = a} = {(δ(h(x_j), p_a))_{j∈S} : h ∈ H}.

*Proof.*
* **(i) π_γ maps each fibre into itself.** If y = δ(x_j, γ'), then γ'γ is closed. So γ'γ ∈ L_i ⊆ L_j, and δ(y, γ) = δ(x_j, γ'γ) ∈ Ω_j.
* **(i) π_γ is a permutation.** It is injective, as a composition of injections, on a finite set.
* **(i) H is a group.** π_{γγ'} = π_{γ'} ∘ π_γ, and π_{back γ} = π_γ^{-1} by Lemma R1. So H is a group.
* **(i) Generators.** Let γ = z₁⋯z_n be closed, through a₀ = x_i, …, a_n = x_i. Then g_{e₁}⋯g_{e_n} equals γ with defined factors back(p_a)·p_a inserted. By Lemma R1(ii), applied to the word back(p_a), these factors do not change any defined run. Every word involved is closed or a prefix of a closed word, so all runs on the fibres are defined. Hence π_γ = π_{g_{e₁}} ⋯ π_{g_{e_n}}.
* **(ii) ⊆.** Given u, the word γ := u·back(p_a) is closed. Also u·back(p_a)·p_a is defined from x_j, because it lies in L_i ⊆ L_j, and it ends at δ(x_j, u), again by Lemma R1(ii). So δ(x_j, u) = δ(π_γ(x_j), p_a).
* **(ii) ⊇.** Given h = π_γ, use u = γ·p_a. ∎

**Proof of Theorem R(d), membership.** min(F) ≥ 2 iff every colour c ∈ C is refuted by some
w ∈ L(F). Note ε ∈ L(F). Combining Lemmas R2 and R3, colour c is refuted iff there are a
hypothesis i, a vertex a ∈ A and h ∈ H such that c ∉ c(δ(h(x_j), p_a)) for all j ∈ Sup(i). An NP certificate for "min ≥ 2" lists such a triple (i, a, h) for every c, with h written as a permutation of Ω. The verifier checks:
* **Sup(i):** for each j, L_i ⊆ L_j is checked in polynomial time on the product of the two
  deterministic automata.
* **H and h ∈ H:** the generators of H come from BFS. Membership h ∈ H is decided by the
  Schreier–Sims algorithm in polynomial time (Sims 1970; Furst–Hopcroft–Luks 1980).
* **Colours:** the colour condition is evaluated directly.

So "min ≤ 1" ∈ coNP. Nothing restricts V₀, so this also covers *global localisation*: all
regions initial, accountable from time 0, two-way, without aliasing. ∎

**Proof of Theorem R(d), hardness** (from 3-SAT). Let φ have variables z₁…z_n and clauses
K₁…K_m, each on 3 distinct variables. The world has these components, each with one dock:
* **Base B.** One region, colour {1}, with a loop beam λ_k for every variable k.
* **Probe room P.** One region, colour {0}, with a loop beam π.
* **Clause cube Q_j.** Regions are the assignments β ∈ {0,1}³ to the variables of K_j. Region β has colour {1} if β satisfies K_j, and {0} otherwise.
  * For each variable k of K_j, the beams λ_k connect β with β ⊕ e_k. Directional: two beams, one in each orientation, so both crossings from β read λ_k and λ̄_k and lead to β ⊕ e_k. Undirected: one beam.
  * For each variable k not in K_j, a loop beam λ_k.
  * The dock is β = 000.

Signed labels are distinct in every region. Each component is planar: the cube with doubled
edges and loops is planar. Lemma 10 realises the components as grid worlds in r = m+2 separate
buildings.

* **Colour 1 is always refuted.** C(π) = {0}: only P has π.
* **When colour 0 is refuted.**
  * A refuting w must kill P, so w contains a λ-letter. Then π can no longer occur, since it would kill everything.
  * So w ∈ {λ, λ̄}⁺. B and all Q_j stay alive, because they are complete on these letters.
  * Each λ_k (or λ̄_k) flips variable k in every cube. So Q_j sits at the parity vector of w restricted to K_j.
  * All such vectors are reachable; for example λ₁λ₁ gives 000.
  * Hence colour 0 is refuted iff φ is satisfiable.
* **Conclusion.** min = 1 iff φ is unsatisfiable. ∎

The hard instances have n+1 labels and m+2 disconnected docks. The number of labels grows with
the instance.

### 4.2 Proof of Theorem R(c) (one-way, planar)

**Source problem.** Given complete DFAs A₁, …, A_m over {a, b}, deciding whether
⋂ L(A_i) ∩ {a,b}⁺ ≠ ∅ is PSPACE-complete. This is Kozen 1977. For the "+" variant, replace each
A_i by a DFA for a·L(A_i).

**Construction.**

* **Component W_i.** Draw A_i as in §2.1, with directional clock parity m = 2 and one common T
  for all components. Use one-way gates (B1) only:
  (P_e(t−1), L_e(t), P_e(t)), 1 ≤ t ≤ T+1. Colours:
  * rooms: {d} if accepting, {c} otherwise;
  * path pieces and junctions: {c}.

  The answer {c} can be replaced by {c, d} everywhere in this construction, including at K, and the proof is
  unchanged. The proof only uses whether c is present.

  The dock is the start state.
* **Clock component Z.** Rooms z₀, …, z_T with gates z₀ --a,b--> z₁, z_t --L(t+1)--> z_{t+1}
  for 1 ≤ t < T, and z_T --L(T+1)--> z₀. A sink K has a gate from each z_t on every letter that is
  neither forward at z_t nor π, and K loops on all letters. Colours: z_t {d}, K {c}. The dock is z₀.
* **Probe room P.** A π-loop, colour {c}, with its own dock.

**Properties of the world.**
* Labels: {a, b, σ₀, σ₁, π}.
* Outgoing labels are distinct in every room. Junctions use parity: L(t+1) ≠ L(s+1).
* Each component is planar: the drawing; a cycle plus a hub with loops; and a loop.

**Behaviour.**
* **On-pattern strings.** For w = h(s)·r ∈ Π, every W_i is alive, because A_i is complete. It
  sits at δ_i(s) at phase 0 and on its unique clocked path at phase t ≥ 1. At a junction, the gate
  labelled L(t+1) continues the current edge.
* **Off-pattern strings.** Let w₀ be the longest prefix in Π and z the next letter.
  * If z ≠ π, then Z enters K, and c ∈ C forever after.
  * If z = π and w₀ ≠ ε, then everything dies.
  * If w₀ = ε, then only P survives π*.

**Refutations.**
* Colour d is refuted by π.
* Colour c is refuted iff:
  * P is dead and Z is not in K, so w ∈ Π ∖ {ε};
  * w is at phase 0, since path pieces carry c;
  * every δ_i(s) is accepting.
  This happens iff some s ∈ {a,b}⁺ lies in every L(A_i).

**Conclusion.** min = 1 iff the intersection is empty. Membership in PSPACE is general. ∎

### 4.3 Evidence for Theorem R

All code is from scratch in `v2/`.
* Lemma R2 against the exact subset construction, on random reversible unions (partial
  injections; directional and undirected): 800 worlds, 0 mismatches.
* Lemma R3 (tuples equal group images): 0 mismatches; largest group 360.
* Ablation: without reversibility, (2) ⇒ (1) fails on 8 of 400 random unions of DFAs.
* Hardness reduction of (d): 700 formulas, about 1/3 unsatisfiable, both models, 0 mismatches.
* Reduction of (c): 200 DFA tuples, 0 mismatches, worlds up to 6090 information states. With one
  answer per region, another 200 tuples, 0 mismatches, worlds up to 12247 information states.

---

## 5. Remark 3 (entry beacon; formerly Theorem 3)

Add to the directional world of Theorem 1 a lobby O with answer set C and self-loops on all
labels, and one fresh *gate* beam (O, ⊢, ι). Make every region a start region. Then
min(F_{W_glob}) = min(F). The proof is in robot.md §4 and was verified by all three refuters,
including min(F) = 2 instances.

*Honest reading:* a uniquely labelled beacon re-localises the robot exactly, and everything before it is don't-care. So this is the known-start problem with an arbitrary prior position. It is **not** global localisation. For genuine global localisation, two-way and without aliasing (all regions initial, accountable from time 0), Theorem R(d) gives coNP membership at k = 1. For worlds with aliasing it remains open.

---

## 6. Theorem 4 (one-way, no aliasing in outgoing gates, unknown dock; restated)

**Theorem 4.** With k in binary, BEAM-PFDM is NEXP-complete on one-way worlds with the following properties:
* the **outgoing** gates of each room carry pairwise distinct labels, so F_W is deterministic from each dock;
* the robot starts at one of r docks, which lie in r **disconnected** buildings;
* each building is a tree of rooms with parallel gates;
* each region has one answer;
* there are ℓ+7 labels.

This is the paper's Theorem union(1) (acyclic unions of DFAs, F_U of Construction con:FU),
realised physically.

**Proof.** F_U is a union of 1+ℓ+R acyclic DFAs. Three transformations keep the colour of every information state, the language and therefore all simulators:

* **(i) Sink duplication.** Every arc into a vertex without out-arcs is redirected to a private copy of that vertex. The map "copy ↦ original" is a colour-preserving projection of information states.
* **(ii) Splitting the f-chain.** The f-chain of M_i is split by its two entry arcs. The projection is again colour-preserving.
* **(iii) Replacing the witness DFAs** (argument requested by refuter 2). In component N_r, the
  colours of ν^r_{π,j} and ν'^r_{π,j} are d_j and e_j. They depend only on the level j and the
  stage, not on π.
  * For every prefix p of length j reaching ν^r_{·,j}, component T reaches t_j, coloured d_j. In the second stage, T reaches w_j, coloured e_j.
  * So the ν-vertices of N_r never add a colour. The only colour contribution of N_r is o^{[r]}_1 (colour b₁), reached on α♯β iff D_r accepts it.
  * Hence D_r may be replaced by any DFA D'_r that accepts the same subset of {0,1}^ℓ♯{0,1}^ℓ and is layered like (U7). The colours do not change: every prefix defined in N_r has the form p ∈ {0,1}^{≤ℓ} or α♯q with |q| ≤ ℓ−1, every such prefix is also defined in T, and T supplies d_j or e_j there. The language does not change either, because the final step to o^{[r]}_1 depends only on acceptance. So the colours of all information states and L(F_U) are unchanged, and min is unchanged.
  * Lemma source's D_r checks a predicate on at most 7 fixed positions. Take D'_r to have states (position, values of the relevant positions read so far), trimmed to states with an accepting completion. Each state has a unique parent, so D'_r is an out-tree with parallel arcs, of size O(ℓ·2⁷).

After (i)–(iii), every component is a deterministic out-tree with parallel arcs. Realise it by
rooms and one-way gates, one gate per arc. Membership in NEXP: paper Thm nexp. ∎

*Evidence (first pass):* `oneway.py l1edge|l2C4|l2K4` gives minima 11 / 21 / >21 on tree
components. **Gap:** the experiments use trie NFAs; Lemma source's witness DFAs (step (iii))
were not built mechanically. Everything rests on the paper's Thm union, which this pass did not
re-verify.

---

## 7. Proposition 5 (no aliasing, known start)

F_W is deterministic, so BEAM-PFDM is in NP.

**Hardness.** It is NP-complete already for two-way trees of rooms in a simply connected polygon, in both models, with min(F_{W_G}) = χ(G)+1. This is O'Kane–Shell's colouring reduction (T-ASE 2017) and the paper's tree F_G (Thm np-classes), made two-way. The proof is in robot.md §6.

**Evidence.** 50 + 24 + 50 checks by the agent and the refuters, with 0 mismatches.

**Novelty.** Minimal; this is a table entry.

---

## 8. Reversible worlds at general k: data and open problems

**Exact minima** for the paper's ℓ=2 union-of-DFAs instance F_U made two-way: every arc is a directional beam, beams are distinguishable per room, and the start is unknown among the docks. Two independent SAT codes were used, each fixing a fooling clique of pairwise incompatible information states (sound symmetry breaking):

| graph (instance) | one-way min (paper) | two-way (reversible) min | info states |
|---|---|---|---|
| C₄ (YES) | 21 | **33** (≤32 UNSAT, 33 SAT) | 193 |
| edgeless (YES) | 21 | **≥ 35** (≤34 UNSAT) | 228 |
| K₄ (NO) | ≥ 22 | **29** (≤28 UNSAT, 29 SAT) | 169 |

On these instances the NO instance has the *smallest* reversible minimum. The minimum moves with the number of conflict edges, which kill information states, not with 3-colourability. This is data on three instances, not a theorem.

**Open problems.**
* **(O1)** For unions of reversible deterministic filters (two-way, no aliasing, unknown start), is min ≤ k for fixed k ≥ 2 (or poly k) in a class below PSPACE? It is in PSPACE, and NP-hard by Prop 5. Theorem R(d) gives coNP at k = 1.
  * For binary k: is it NEXP-hard?
  * A natural route to membership is to verify a given k-state estimator in NP. The estimator is not reversible, so probes change its state and Lemma R2 no longer applies directly. Rational subset membership in permutation groups is NP-complete (Lohrey–Rosowski–Zetzsche 2022), which suggests verification might be in NP. We have no proof.
* **(O2)** Label thresholds: undirected with 2–3 labels, and directional with 1–2.
* **(O3)** Genuine global localisation with aliasing.
* **(O4)** Simply connected environments with aliasing.

---

## 9. Lean 4 formalisation (`lean/`)

Run from `lean` (Lean toolchain v4.38.0-rc2):

* `lake env lean ../supplement/beam-worlds/lean/RevProbe.lean`
  * Reversible automata as partial transition functions with an involution on letters (covering both models).
  * Lemmas: `run_append`, `run_back` (Lemma R1(i)), `run_probe`, `run_cancel` (Lemma 9), `probes_cases`, `probes_kill`.
  * `refute_iff`: Lemma R2, both directions, for any finite set of hypotheses and any colouring.
  * `refute_imp_char_general`: (⇒) without reversibility.
  * Output: `refute_iff` depends on [propext, Classical.choice, Quot.sound]. The others depend on [propext, Quot.sound]. There is no `sorry`.
* `lake env lean ../supplement/beam-worlds/lean/OneLabel.lean`
  * `two_states`: y ∈ V_{2k} and z ∈ V_{2k+1}; this is the two-state part of Prop U.
  * `mono2`: V_{n+1} ⊆ V_{n+3}.
  * `isolated`: the case V₁ = ∅.
  * Output: axioms [propext] / [propext, Quot.sound] / none.

The combined output of both runs is saved in `lean/lean_output.txt`.

**Not formalised:**
* Lemma R3 (group structure) and Schreier–Sims;
* the reductions;
* Theorem 1;
* the derivation "min = 1 iff C₀∩C₁∩C₂ ≠ ∅" from the formalised facts (a two-line argument).

---

## 10. Computational evidence

### 10.1 New in this pass (folder `v2/`)

Commands are run from `v2/`. Machine time was shared with other jobs.

* **Solver validation.** `python3 t_core.py 1 150` → `checked 150 mismatches 0`. This compares the SAT minimum against brute force over all complete DFAs with ≤3 states.
* **Theorem 1 with 4/5 labels.** The builder `labels.py` is new and has its own random drawing.
  * Command: `python3 t_labels.py S N hard|single|multi 2 dir4,und5`. Each line checks SAT at min(F) and UNSAT at min(F)−1 in W.
  * Logs: `logs/labels_6_hard_2.log` (43 checks), `logs/labels_7_single_2.log` (part (b), 186 checks), `logs/labels_8_multi_2.log` (104 checks). Every check line says `SAT@min True UNSAT@min-1 True`: 333 checks, 0 failures, min(F) ∈ {2,…,5}, worlds up to ~2600 regions and 100+ crossings. The runs were stopped by hand on large SAT instances; instances skipped by the 2500-information-state cap are logged as `skip`.
  * Earlier logs, with larger instances: `logs/old/labels_*.log`, 161 checks, 0 failures.
* **Negative finding.** Logs `logs/neg/*.log` and `logs/ablation_und5bad.log`:
  * modes `dir2` / `und3` (data letters shared with clock letters): 95 failures among 181 checks;
  * mode `und5bad` (period-3 clock): 36 failures among 97.
* **Proposition U.** `python3 onelabel.py 4 1000` → `checked 1000 mismatches 0 histogram of minima {1: 862, 2: 138}`. Runs with seeds 1–3 give 1600 more checks, also 0 mismatches.
* **Lemmas R2 and R3.**
  * `python3 rev_k1.py 1 400 dir` → `claimA mismatches 0 claimB mismatches 0 instances with min>1 164 largest group 360`.
  * `python3 rev_k1.py 2 400 und` → `0 / 0, min>1 in 109, largest group 120`.
  * `python3 rev_k1_neg.py 1 400` → `claimA strictly larger (characterisation fails): 8`.
* **Theorem R(d) hardness.**
  * `python3 cnf_rev.py 1 200 dir` / `2 200 und` → 186 SAT / 14 UNSAT, 0 mismatches.
  * `python3 cnf_rev.py 11 150 dir` → 75/75, 0 mismatches.
  * `python3 cnf_rev.py 12 150 und` → 77/73, 0 mismatches.
* **Theorem R(c).**
  * `python3 oneway_k1.py 1 200` → `nonempty/empty 77 123 mismatches 0 max info states 6090`.
  * `python3 oneway_k1.py 2 200 single` (one answer per region) → `77 123 mismatches 0 max info states 12247`.
* **Reversible minima.**
  * `python3 rev_minima2.py K4 20 40` (own solver) → k=26..28 False, 29 True.
  * `python3 rev_minima2.py C4 20 40` → 28..32 False, 33 True.
  * `python3 rev_minima.py empty 21 45` (first-pass solver) → 27..34 False; stopped by the time limit at 35.
  * `rev_minima.py` agrees on C₄ and K₄.
  * Logs: `logs/revmin*.log`.

### 10.2 First pass (still valid; see robot.md §10)

* 372 world checks for the original 4/6-label construction.
* Flood-fill realisation, with up to 6610 regions.
* The paper's hard instances as worlds.
* Refuter re-implementations: 44 + 299 + 744 further checks, 0 mismatches.

---

## 11. Prior work and searches

**This pass.** arXiv API and abs pages; Semantic Scholar returned HTTP 429 again. Queries:
* "membership problems in finite groups";
* "intersection non-emptiness" AND permutation;
* "reversible automata" AND intersection;
* "inverse automata" AND intersection;
* "combinatorial filter" AND reversible / localization;
* "minimal filter" AND robot.

Several queries were rate-limited.

**Relevant hits and known results.**
* Lohrey, Rosowski and Zetzsche, *Membership problems in finite groups* (arXiv 2206.11756, MFCS 2022): rational subset membership in permutation groups is NP-complete.
* Membership and conjugacy in inverse semigroups (arXiv 2502.10103).
* Kozen 1977: DFA intersection non-emptiness is PSPACE-complete.
* Sims, and Furst–Hopcroft–Luks 1980: permutation group membership in polynomial time.
* Stallings / inverse-automata folklore for Lemma 9.

**Novelty.** I found no work on minimal estimators (or filter minimisation) for reversible or two-way worlds, and no k = 1 classification. The probing characterisation (Lemma R2) and its group-theoretic corollary are elementary, but I did not find them stated anywhere. That PSPACE-hardness for one-way unions is DFA intersection is folklore-level; the planar clocked realisation without aliasing is new as far as I can tell.

**First pass.** See robot.md §9: Tovar et al. (TOSN 2014), O'Kane–Shell (T-ASE 2017), Saberifar et al. (JCSS 2017), Book–Chandra (1976), Zhang–Shell.

---

## 12. Hostile self-review

* **Theorem R is about k = 1 only.**
  * For k ≥ 2 the reversible case is open (O1), and the separation "reversibility helps" is
    proved only at k = 1.
  * The k = 1 question is a natural robotics question ("is a sensorless constant answer ever enough?"), but it is the easiest one.
* **Physical honesty.**
  * In R(c), R(d) and Theorem 4, the unknown start is a dock among r disconnected buildings.
  * R(d)'s hard instances have n+1 labels, growing with the instance.
  * R(c) uses 5 labels.
  * Connecting the buildings changes the problem. In a connected reversible world, a single surviving hypothesis can roam into any region, and we have no reduction there.
* **Lemma R3 / NP membership** relies on the cited polynomial Schreier–Sims membership test. The
  group-image identity was checked on 800 random instances by explicit group enumeration, but Lemma R3 is not formalised in Lean.
* **Theorem 1** is unchanged in substance. The 5-label undirected variant changes only (L2): junction letters c₀/c₁/c₀/c₂. I re-checked every step of Lemmas 6–7 for this clock in §2.2, and ran the computational checks above.
  * Its significance remains "hardness is robust under planar physical realisation, *if aliasing is allowed*". It does not address natural instances.
  * The claim "Tovar et al.'s model" is withdrawn for the aliasing worlds. In their motivating example the beams are distinct and nondeterminism comes from anonymous agents. Multi-agent worlds are not covered.
* **Corollary 2 and Theorem 4 are transfers.** Every lower-bound source is a theorem of the paper.
* **Proposition U is elementary.** It corrects a false claim and fixes the lower end of the label threshold.
* **The negative finding is computational.** I do not claim that 2 directional or 3 undirected labels give anything; that case is open.
* **Reversible minima.** These are three instances; the empty-graph minimum is only a lower bound, 35.
