# Permutation and reversible beam worlds beyond k = 1

> **Supports:** robotics paper Thm 5.9, Cor 5.10, Thm 5.11.
>
> **Read the paper first;** this is the working report behind it, written during the research rounds
> (see [`docs/PROCESS.md`](../../docs/PROCESS.md)). The `refute*/` subfolders hold the checking agents' reports.
>
> **Internal labels used below:** Theorem G = Thm 5.9; Corollary G2 = Cor 5.10; Theorem B = Thm 5.11.
>
> **Quick check** (from the repository root): `(cd supplement/permutation-and-reversible-worlds && python3 -B test_revnexp.py 1 10 1 2)`
>
> `pfdm.tex` is the project's earlier report, which is not included; its labels map to the theory paper as in [`../INDEX.md`](../INDEX.md#labels-of-the-earlier-report-pfdmtex).

*Original title of the working report:* Track `reversible`: minimal estimators for two-way (reversible) beam worlds beyond k = 1

All code, logs and literature notes are in `supplement/permutation-and-reversible-worlds`.
Commands are run from that folder.

**Revision note (after three refuter reports).** This is the corrected version. The round-1 version
(`logs/r2/FINAL_round1_version.md`) is not kept in this folder. All three refuters accepted the core of B, Theorem G and the
negative finding B′. They found real errors in the *constants* and *write-up* of B, and overstatements in
the significance. The corrections:
1. **Directional constant was wrong.** The old P_max = (m+1)2^{#ε} + 2^m(m+1) + 6m + **7n** + 8 undercounts
   the simulator. The itemised count is 6m + **8n** + 7 for the fixed part, and P > old P_max does
   happen (e.g. 𝓕 = {\*}, n = 6: P = 63 > 62). §2.4 now gives an itemised count.
2. **Undirected case had no proved bound.** The undirected simulator is larger (e.g. 𝓕 = {\*}, n = 5:
   P_und = 94 > T = 63), so with the old threshold the separation was unproved. §2.5 now proves
   P_und ≤ P_dir + 6m + 6n + 5 via a parity-determinacy lemma, and the theorem uses one constant
   **P\* = (m+1)·2^{#ε} + (m+1)·2^m + 12m + 14n + 13** for both models, with n chosen so that T ≥ P\*.
3. **The par closets were misdescribed.** They are attached only to the clock rooms ℓ_t, t_e (as in the
   code), not to every room; they are in fact not needed for either bound (§2.5).
4. **Significance overstated.** B answers the *binary-k* direction listed in SYNTHESIS, not O1 proper
   (O1 asks about fixed/polynomial k, and stays open). The hardness instances need exponentially large
   optimal estimators. For G, the contrast "NEXP vs Σ₂P" at binary k is an artefact of min ≤ |V|, and G
   is about *permutation structure* (its proof never uses that z̄ inverts z, so it also covers one-way
   permutation worlds); it does not show that "dead ends, not reversibility" is the decisive feature.
5. `group_hard.py pad` now counts undirected padding mismatches too (they were already all correct).

New evidence for the corrected statement: the itemised count, the parity lemma and P_dir, P_und ≤ P\* were
checked at the threshold n (the n the theorem actually uses) on 201 random families with m ≤ 4, n up to 13,
and both simulators were checked **exactly against the world at the threshold n** on 51 of them (m ≤ 2,
n ∈ {6,7,8}, up to 2.4·10⁶ product pairs). 0 failures (§5.1).

## 0. Results at a glance

**Setting.** This is the round-1 robot track's setting, Theorem R(d) / open problem O1:
* two-way motion, with directional or undirected beams;
* no aliasing, so every region reads pairwise distinct labels when it is left;
* the robot starts at one of r docks.

The derived filter F_W is then a *union of reversible deterministic automata*. Each letter acts as a partial
injection δ_z, with δ_{z̄} = δ_z^{-1}. The round-1 classification was k = 1: coNP-complete.

| # | Statement | Status |
|---|---|---|
| **B** | **With k in binary, BEAM-PFDM on reversible alias-free worlds is NEXP-complete** (conditional on sso-upper N1). This holds for directional beams and also for undirected beams. It holds already when every building is a corridor (a path of rooms whose consecutive rooms are joined by several labelled doorways) with closets attached, and every region carries exactly one answer. The reduction is from SUBCUBE-HIT. It is exact up to an additive term: h·T+1 ≤ min ≤ h·T+P\*, with P\* = (m+1)2^{#ε} + (m+1)2^m + 12m + 14n + 13 ≤ T. | Proved (§2), constants corrected in this revision. Relies on sso-upper N1. Small-n checks on 470 instances (simulator exact, lower-bound structure verified; 12 exact SAT minima) plus 201 threshold-n count checks, 51 of them with exact simulator checks at the threshold n (§5.1). |
| **G** | **No-dead-end ("group") worlds**, where every letter is a *total* permutation of the regions. Here min(F) = min{[G:K] : K ≤ G a *colour-coherent* subgroup}, so a coset automaton of the motion group is always an optimal estimator. Hence min ≤ k is in **Σ₂P for every k** (trivially for binary k, since min ≤ \|V\|) and coNP-hard for every fixed k ≥ 1, in both beam models. | Proved (§3). Compared against exact SAT minima on 1050 random worlds (\|G\| ≤ 120, 0 mismatches); two refuters independently re-tested it with their own code on 943 + 800 + 450 worlds, 0 mismatches. |
| B′ | A first version of B with "layered DFA copies" as bit tokens is **wrong**. Reversible walks can zigzag through merge states of the DFA and create patterns outside the family. A concrete counterexample is in §2.6. The path tokens of B are the fix. | Negative finding, documented. |
| — | Reversible worlds *with* dead ends at **fixed k ≥ 2** (or polynomial k): still open. The problem is in PSPACE, and coNP-hard (k=1, R(d)) and NP-hard (Prop. 5). No improvement here. | Open (§6). |

**Answer to the track question (honest scope).**
* **Binary k:** reversibility plus absence of aliasing does **not** lower the complexity: NEXP-complete
  (Theorem B), the same as general filters, assuming sso-upper N1. This answers the binary-k direction
  listed in SYNTHESIS. It does **not** settle round-1 open problem O1 as stated in `supplement/beam-worlds/README.md`
  (fixed k ≥ 2 or polynomial k), which remains open.
* The hardness lives entirely in the regime where the optimal estimator is **exponentially larger than
  the world** (min ≥ hT with T ≥ (m+1)2^{#ε}). Nothing is shown about estimators of size polynomial in the
  map, which is the practically relevant regime.
* Round 1 observed that the old union-of-DFAs reduction inverts its gap on two-way worlds. This is an
  artefact of that reduction; the new reduction avoids it.
* **Permutation (group) worlds** — every letter total and injective — collapse: min ≤ |V| (track one
  hypothesis) and the exact minimum is the least index of a colour-coherent subgroup (Theorem G); fixed
  k is in Σ₂P. The proof of G uses only that letters are permutations, so it applies equally to one-way
  permutation worlds; it says nothing specific about two-way motion.
* I withdraw the round-1 slogan "dead ends, not reversibility, separate NEXP from PH". At binary k the
  contrast NEXP (B) vs Σ₂P (G) is just "unbounded optimum vs optimum ≤ |V|". At fixed k, the regime that
  matters, no separation is shown: reversible with dead ends is in PSPACE and coNP-hard; group worlds are
  in Σ₂P and coNP-hard.

Honest weighting:
* **B is the main result**, conditional on sso-upper N1, with exponential-size optima.
* **G is modest.** Its content is the subgroup characterisation and the Σ₂P bound for fixed k (the
  binary-k Σ₂P bound is trivial). The comparison baseline is reversible worlds with dead ends at fixed k,
  whose status is open; the PSPACE-completeness of general *aliasing* filters is not the right baseline.

---

## 1. Model and notation

A filter F = (V, V₀, Σ, δ, c) has:
* letters Σ with an involution z ↦ z̄. In the directional model z̄ is the reverse crossing; in the undirected model z̄ = z;
* partial injections δ_z with δ_{z̄} = δ_z^{-1} (*reversible*);
* answer sets c(v) ≠ ∅.

Union semantics:
* I(w) = δ_w(V₀) is the set of regions consistent with w;
* C(w) = ⋃_{v∈I(w)} c(v);
* a simulator (estimator) is a complete DFA D with an output colour per state such that out(D(w)) ∈ C(w) whenever I(w) ≠ ∅;
* min(F) is the least number of states of a simulator.

By the robot track's Lemma 1, a two-way beam world without aliasing, with the dock set as V₀, gives exactly such an F, and every such F arises.

* A **dead end** is a pair (v, z) with δ_z(v) undefined: the region v has no beam that can be crossed as z.
* A **group world** has no dead ends. Every δ_z is then a permutation of V.
  * Directional model: every region has, for every label λ, exactly one beam it can leave through forwards and exactly one it can leave through backwards. Examples are ring corridors and wrap-around (torus) grids.
  * Undirected model: every region has exactly one beam of each label, counting loops.

---

## 2. Theorem B: NEXP-completeness with k in binary

### 2.1 Source problem

SUBCUBE-HIT (sso-upper, Theorem N1).
* Input: a DFA presenting a family 𝓕 ⊆ {0,1,\*}^m, and K in binary.
* Question: is h(𝓕) ≤ K? Here h(𝓕) is the least size of a set of points of {0,1}^m that hits every pattern. A point σ *hits* p if σ_i = p_i wherever p_i ≠ \*.
* sso-upper N1 proves this NEXP-complete already for DFA presentations.

Make the DFA M layered (state = (layer, id)) and trimmed. Every state is then reachable and co-reachable, and the accepting states are exactly the states of layer m. An *edge at position t* is a pair f = (s, a) with s in layer t−1 and δ_M(s, a) defined. sym(f) = a.

**Compatibility.** For an edge e at position i and a position t, X_t(e) is the set of edges at position t that lie on some accepting path through e. Because M is layered, for t > i this is {f : target(e) reaches source(f)}. Also X_i(e) = {e}.

### 2.2 The world W(M, n)

Fix n ≥ 1 and put T := 2^{n+1} − 1, the number of binary words of length ≤ n.

**Letters.**
* P_f for every M-edge f ("pattern letters");
* #, r₀, r₁;
* queries K, q₁…q_m, ρ₁…ρ_n, κ₀…κ_n;
* in the directional model, every letter also has its reverse z̄.

All rooms have answer g, except the **closets** (sinks). Each closet has a single doorway and the answer written below.

**Buildings.** There is one dock per building. Every building is a corridor of rooms with closets attached.

1. **Clock λ.** Rooms ℓ₀…ℓ_m (the pattern part), then t₀…t_n (the trie part).
   * Every P_f with f at position t is a doorway ℓ_{t−1} → ℓ_t.
   * # is a doorway ℓ_m → t₀; r₀ and r₁ are doorways t_e → t_{e+1}.
   * Closets: K from ℓ_t gives answer 1 ("pattern phase"); K from t_e gives 0; κ_{e′} from t_e gives [e′ = e].
2. **Edge tokens ε_{i,e}**, for every position i and every edge e at position i with sym(e) ∈ {0,1}. Rooms π₀…π_m, then d₀…d_n.
   * For each t, the letters P_f with f ∈ X_t(e) are doorways π_{t−1} → π_t. Other pattern letters have no doorway.
   * # is a doorway π_m → d₀; r₀ and r₁ are doorways d_e → d_{e+1}.
   * Closets: q_i from d_e gives answer sym(e).
3. **Register tokens reg_{j,c}**, for j ≤ n and c ∈ {0,1}. Rooms π₀…π_m (every pattern letter is a doorway), # to d₀, then d₀…d_n.
   * r_{c′} is a doorway d_e → d_{e+1}, except that at e = j−1 only r_c exists.
   * Closets: ρ_j from d_e with e ≥ j gives answer c.

Each building is a path of rooms with parallel labelled doorways and pendant closets, so it is planar and trivially drawable on a grid. (In the undirected variant of §2.5 the clock rooms ℓ_t, t_e — and only those — get two extra closets par⁰, par¹.) In each room, the labels readable on leaving are distinct, because doorways out of a room have distinct letters, and the reversed letters of distinct incoming doorways are distinct. So the world has **no aliasing**, and F_W is reversible deterministic.

* Size: poly(m, n, |M|).
* Labels: ≤ 3|Q_M| + m + 2n + 5 (doubled with reverses).
* Docks: 1 + #ε + 2n.

Code: `revnexp2.py::build_world`. It asserts determinism and injectivity of every letter; `is_reversible` re-checks the involution property.

### 2.3 Lower bound: min ≥ h·T + 1

Let D be any simulator.
* For p ∈ 𝓕, let p̂ = P_{e₁}⋯P_{e_m} be its unique M-path.
* For a word v ∈ {0,1}^{≤n} of length e, let w_{p,v} := p̂ · # · r_{v₁}⋯r_{v_e}.

Along w_{p,v} every position t is crossed only through e_t. So the following tokens are alive:
* ε_{i,e_i} for every i with p_i ≠ \*, because E_t = {e_t} ⊆ X_t(e_i) (p's path passes through e_i);
* no other ε_{i,·}, because X_i(f) = {f};
* λ, at t_e;
* reg_{j,v_j} for j ≤ e, and both reg_{j,c} for j > e.

The query letters then give:
* (a) q_i with p_i ≠ \*: I(w q_i) is the single closet of ε_{i,e_i}, with answer p_i.
* (b) κ_{e′}: the answer [e′ = e].
* (c) ρ_j with j ≤ e: the answer v_j.

Let s = D(w_{p,v}) and σ(s) := (out(δ_D(s, q_i)))_i. By (a), σ(s) hits p. By (b) and (c), s determines (e, v). So the state sets {D(w_{p,v}) : p ∈ 𝓕} for different v are disjoint, and each has ≥ h(𝓕) elements, because their σ's hit 𝓕. Finally, D(ε) answers K with 1, while every trie state answers it with 0. Hence |D| ≥ h·T + 1. ∎

### 2.4 Upper bound: an explicit simulator with h·T + P_dir states

Let Σ_H be a minimum hitting set, so |Σ_H| = h. The states of D (code: `revnexp2.py::build_D`) are:

* **Tracker** (t, A): t ≤ m is the layer and A is the set of ε-tokens still alive. On a pattern letter P_f through position t′ (forwards or backwards), A loses every (i,e) with f ∉ X_{t′}(e). This is exactly the survival rule. There are ≤ (m+1)·2^{#ε} tracker states.
* **σ-world** (σ, pattern layer t) and (σ, e, v), for σ ∈ Σ_H. There are h(m+1) + **h·T** such states.
* **Context closets**, each recording what is needed to come back from it:
  * (K, λ-position);
  * (κ, e, answer);
  * (q, i, b);
  * (ρ, j, c).
* **Single-token states:**
  * H(λ-position): only λ is alive;
  * F(i,b): only ε_{i,·} tokens with symbol b are alive;
  * G(j,c): only reg_{j,c} is alive.
* **U**: everything is dead.

Transitions:
* The tracker follows the clock.
* At # it moves to (σ, 0, ε) with σ := choice(A), a point of Σ_H with σ_i = sym(e) for every (i,e) ∈ A (Lemma B.1).
* The σ-world keeps σ forever. It tracks the λ-position and the reduced register word v (r_c pushes, r̄_c pops).
* Every query letter goes to the closet state with the answer named above. From a closet state, its reverse letter goes to the corresponding single-token state, and every other letter goes to U.
* Letters that kill every token go to U.

**Lemma B.1 (no zigzag damage).** Suppose that when # is read in tracker state (m, A), the set A is non-empty. Then A contains at most one token per position, and there is p ∈ 𝓕 with p_i = sym(e) for every (i,e) ∈ A. So choice(A) exists.

*Proof.*
* Let E_t be the set of edges ever crossed at position t, in either direction. All positions have been crossed (E_t ≠ ∅), and ε_{i,e} is alive iff E_t ⊆ X_t(e) for every t.
* For (i,e) ∈ A we get E_i ⊆ X_i(e) = {e}, so A contains at most one token per position.
* For (i,e), (j,f) ∈ A with i < j we get f ∈ E_j ⊆ X_j(e), so target(e) reaches source(f).
* Order A by position. Then start reaches the first edge (M is trimmed), each edge reaches the next, and the last reaches an accepting state. Concatenating these paths gives an accepting path through all edges of A, that is, some p ∈ 𝓕 that agrees with sym on A.
* Σ_H hits p. ∎

**Lemma B.2 (simulation relation).** Assign to each D-state X a set Inv(X) of regions:

| D-state X | Inv(X) |
|---|---|
| tracker (t, A) | {ℓ_t} ∪ {π_t of ε ∈ A} ∪ {π_t of all regs} |
| (σ, t) | {ℓ_t} ∪ {π_t of ε_{i,e} with sym(e) = σ_i} ∪ {π_t of all regs} |
| (σ, e, v) | {t_e} ∪ {d_e of ε_{i,e′} with sym(e′) = σ_i} ∪ {d_e of reg_{j,v_j} : j ≤ e} ∪ {d_e of reg_{j,c} : j > e} |
| a closet state | the closets it names |
| H, F, G | the non-closet rooms of the tokens they name |
| U | ∅ |

Then:
* V₀ = Inv(start);
* δ_z(Inv(X)) ⊆ Inv(δ_D(X, z)) for every X and z;
* every non-closet D-state outputs g and its Inv contains no closet;
* every closet state's Inv consists of closets with its output.

Hence I(w) ⊆ Inv(D(w)) for all w, and D is a simulator.

*Proof.* This is a finite case check over letter types. The cases that need an argument are:
* **# from (m, A):** Lemma B.1.
* **r̄_c from (σ, e, v):** reg_{e,v_e} survives iff c = v_e, and it then lies in Inv(σ, e−1, v[:e−1]) as a register with j > e−1.
* **Monotonicity:** tokens never revive. So after the first #, every ε_{i,e} alive at any later time has sym(e) = σ_i, whatever pattern letters are read later. Backtracking only kills tokens, and the constraints it leaves are weaker.
* **Closet returns:** each closet state stores exactly the token family (and λ-position) that the reverse letter returns to.

The remaining cases are mechanical. The code checks the whole product exactly, as reachable pairs (D-state, I(w)), on every test instance. ∎

**Counting (itemised; corrected in this revision).** Every reachable state of D (code `build_D`) has
one of the following types; the bound on the number of each is immediate from what the state records.

| type | records | number |
|---|---|---|
| tracker (t, A) | layer t ≤ m, set A of live ε-tokens | ≤ (m+1)·2^{#ε} |
| (σ, pattern layer t) | σ ∈ Σ_H, t ≤ m | h(m+1) ≤ (m+1)·2^m |
| (σ, e, v) | σ ∈ Σ_H, v ∈ {0,1}^{≤n} | **h·T** |
| (K, pattern layer t) | t ≤ m | m+1 |
| (K, trie depth e) | e ≤ n | n+1 |
| (κ, e, answer) | e ≤ n, answer ∈ {0,1} | 2(n+1) |
| (q, i, b) | i ≤ m, b ∈ {0,1} | 2m |
| (ρ, j, c) | j ≤ n, c ∈ {0,1} | 2n |
| H(λ-position) | position in ℓ₀…ℓ_m, t₀…t_n | m+n+2 |
| F(i, b) | | 2m |
| G(j, c) | | 2n |
| U | | 1 |

So |D| = h·T + P_dir with

P_dir ≤ (m+1)·2^{#ε} + (m+1)·2^m + 6m + 8n + 7.

(The round-1 text had 6m + 7n + 8 here, which is wrong: the κ, K, ρ, G and H states contribute
2+1+2+2+1 = 8 per unit of n. Refuters 1–3 found this; e.g. 𝓕 = {\*}, m = 1, n = 6 gives P_dir = 63 > 62 =
old P_max. Logs `logs/r2/scale_n.log` show P_dir growing by exactly 8 per unit of n.)

### 2.5 The theorem

Put **P\* := (m+1)·2^{#ε} + (m+1)·2^m + 12m + 14n + 13**, and choose n minimal with
T = 2^{n+1} − 1 ≥ P\*(n). Since P\* is linear in n, n = max(#ε, m) + O(log(m + #ε)), polynomial in |M|.
(n occurs on both sides of T ≥ P\*(n); the inequality holds for all large n, and the minimal n is found
by trying n = 1, 2, ….)

**Theorem B.** In both the directional and the undirected model,
h(𝓕) ≤ K ⇔ min(F_{W(M,n)}) ≤ K·T + P\*, and in fact h·T + 1 ≤ min ≤ h·T + P\*.
Hence BEAM-PFDM is NEXP-hard, and so NEXP-complete (membership is the paper's general upper bound), on
reversible alias-free worlds with k in binary, assuming SUBCUBE-HIT is NEXP-hard (sso-upper N1). This holds
already when:
* every building is a corridor with closets;
* every region has one answer;
* the start is one of the docks.

*Proof.*
* Upper bound: min ≤ |D| = hT + P_dir ≤ hT + P\* (directional, §2.4), resp. min ≤ |D_und| ≤ hT + P\*
  (undirected, Lemma B.3 below).
* Lower bound: min ≥ hT + 1 (§2.3; for the undirected model see below).
* (⇒) h ≤ K gives min ≤ hT + P\* ≤ KT + P\*.
* (⇐) If h ≥ K+1, then min ≥ (K+1)T + 1 > KT + P\*, because T ≥ P\*.
* All numbers have poly(m, |M|) bits, and the world has size poly(|M|, n) = poly(|M|). ∎

**Undirected beams.** Every room x of the directional world has a *time* τ(x): its layer ℓ-index
(pattern part t, trie part m+1+e, closets one more than their room). Every forward letter increases τ by
exactly 1 (asserted in `undirected`). A forward doorway z leaving a room of time τ becomes the undirected
label z^{(τ mod 2)}, crossable both ways. Optionally (the tested code does this), each **clock room**
ℓ_t, t_e — and no other room — gets two closets reached by par⁰, par¹ with answer [p ≡ τ mod 2].

*Translation.* All docks have time 0, and every letter changes the time of every live hypothesis by ±1,
so after an undirected word u all live hypotheses have τ ≡ |u| (mod 2). At a room of parity π, the label
z^p is the forward z if p = π, and the backward z̄ if p ≠ π (the doorway's tail then has parity p). Hence,
for words u avoiding par, I_und(u) = I_dir(w(u)), where w(u) replaces the i-th letter z^p by z if
p ≡ i−1 and by z̄ otherwise. This is a bijection between undirected and directional words of each length.

*Lower bound.* Apply §2.3 to the translations u_{p,v} of w_{p,v} and to the translated query letters;
the information states, and hence the answers forced in (a), (b), (c) and by K, are identical. So
min_und ≥ hT + 1. The par closets play no role.

*Upper bound.* D_und (code `parity_product_par`) has states (d, x, π) for x ∈ D and π = |u| mod 2, and
query states (ps, pos, p, π). On z^p it moves x by z or z̄ as in the translation. On par^p from a state x
that tracks a λ-position pos (tracker, σ-states, H) it goes to (ps, pos, p, π), output [p = π]; from (ps,
pos, p, π) the letter par^p returns to (d, H(pos), π), every other letter goes to U. Correctness follows
from Lemma B.2 through the translation (I_und(u) ⊆ Inv(x)), plus the observation that par edges leave
only clock rooms, which lie in Inv(x) only for the λ-tracking states.

**Lemma B.3 (undirected count).** |D_und| ≤ hT + P_dir + 6m + 6n + 5 ≤ hT + P\*.

*Proof.* Call a D-state *timed* if it records a time: τ(T(t,A)) = τ(σ,t) = τ(H(ℓ_t)) = t,
τ(σ,e,v) = τ(H(t_e)) = m+1+e, τ(K,ℓ_t) = t+1, τ(K,t_e) = τ(κ,e,·) = m+2+e. The other states (q, ρ, F, G,
U) are *untimed*, and inspection of `build_D` shows the untimed states form a closed set (q → F, ρ → G,
F ↔ q, G ↔ ρ, all else → U). So a timed state is reached only along a path of timed states, and each
timed-to-timed transition changes τ by exactly ±1 (position letters ±1; K, κ into their closet +1, K̄, κ̄
out of it −1). Starting from τ = 0 at |w| = 0, every timed state x is reached only with |w| ≡ τ(x) (mod 2).
In D_und the parity component π equals |w(u)| mod 2 (the par detours add 2 letters and return to the same
λ-position), so **each timed state occurs with one parity only**, each untimed state with at most two, and
there are at most 2(m+n+2) query states (pos ranges over m+n+2 clock positions, p over {0,1}, π is
determined by pos). The untimed states number 2m + 2n + 2m + 2n + 1 = 4m + 4n + 1. Hence
|D_und| ≤ |D| + (4m+4n+1) + 2(m+n+2) = hT + P_dir + 6m + 6n + 5, and P_dir + 6m + 6n + 5 ≤
(m+1)2^{#ε} + (m+1)2^m + 12m + 14n + 12 < P\*. ∎

In particular the σ-trie part (σ, e, v) — the only part of size Θ(hT) — is not doubled. The par closets
are optional: without them the same D × parity (minus the query states) works and the same bounds hold.

(Round-1 errors here, found by the refuters: no bound on P_und was stated, and at the round-1 threshold
P_und could exceed T, e.g. 𝓕 = {\*}, n = 5: P_und = 94 > T = 63; and the text said every room gets par
closets, which is false for the code and would break the simulator — refuter 1's `und_allrooms.py`.)

### 2.6 Negative finding: why the edge tokens are path tokens (version 1 fails)

The first version used bit tokens τ_{i,b} that were *copies of the layered DFA M*, killed when a symbol ≠ b was read at position i. This is wrong.

In a reversible world a token can move forward along one edge into a merge state of M, and then backwards along a *different* in-edge. Its run then teleports to another branch while the bit tokens keep the symbols already read.

Counterexample (`logs/v1/v1_zigzag.log`, `dbg1.py`):
* 𝓕 = {\*\*\*, 0\*0, 001, 1\*1}, with h = 3.
* The walk 1, \*, (back along the 0-edge into the merge state (2,0)), \*, 0 ends accepted with live bits (1, –, 0).
* The pattern 1\*0 is not hit by the optimal hitting set {000, 001, 101}.

The edge tokens ε_{i,e} with compatibility sets X_t(e) remove the problem, by Lemma B.1. Pairwise compatibility in a layered DAG already implies a common path. With them the tokens are paths, which also gives planarity.

---

## 3. Theorem G: worlds without dead ends

Let every δ_z be a permutation of V. Let G = ⟨δ_z⟩ ≤ Sym(V), acting on the right (V₀^{hg} means "apply h, then g").
* L(F) = Σ*.
* I(w) = V₀^{π_w}, where π_w ∈ G is the permutation induced by w.
* The information automaton is the transitive G-set O = V₀^G.

Call K ≤ G **coherent** if for every g ∈ G there is a colour c with c ∈ C(V₀^{hg}) for all h ∈ K.

**Theorem G.** min(F) = min{[G:K] : K ≤ G coherent}.

*Proof of ≤.* Take the coset automaton on the right cosets Kg. It starts at K, maps Kg to K(gπ_z) on z, and outputs a common colour of the coset. After w it is at Kπ_w ∋ π_w, so its output is valid.

*Proof of ≥.* Let D simulate F with N states. Let R ⊆ Q_D × O be the set of pairs (D(w), I(w)). All pairs in R are "good" (out(d) ∈ C(o)), and R is closed under letters.

1. **The group H.** Let S be the finite monoid of pairs (t_w, π_w), where t_w is the action of w on R. Take an idempotent ε in the minimal ideal of S. Then π_ε = 1, and H := εSε is a group (the Suschkewitsch group of the completely simple minimal ideal). The map ψ : H → G, (t, π) ↦ π, is onto: for g = π_w, εwε ∈ H has ψ = g.
2. **H acts on Y_D.** Let Y = im t_ε. Every h ∈ H acts on Y as a bijection, and the action is coordinatewise. So H acts on the D-projection Y_D (|Y_D| ≤ N), and N₀ := ker ψ is normal in H.
3. **G acts on the N₀-orbits.** G ≅ H/N₀ acts on the set Y_D/N₀ of N₀-orbits.
4. **Colours are constant on orbits.** For d ∈ Y_D let O(d) = {o : (d,o) ∈ Y}. Then O is constant on N₀-orbits, O(d)^{ψ(h)} ⊆ O(d·h), and out(d) ∈ ⋂_{o∈O(d)} C(o).
5. **A starting pair.** The O-projection of Y is H-invariant and non-empty, so it is all of O. Pick (d*, V₀) ∈ Y.
6. **The subgroup K.** Let K := Stab_G([d*]). Its index is ≤ |Y_D/N₀| ≤ N.
7. **K is coherent.** Take g ∈ G and k ∈ K, with h_g, h_k ∈ H such that ψ(h_g) = g and ψ(h_k) = k. Then (d*·h_k h_g, V₀^{kg}) ∈ Y, and [d*·h_k h_g] = [d*]·kg = [d*·h_g]. So V₀^{kg} ∈ O(d*·h_g). Therefore c := out(d*·h_g) is admissible at every V₀^{kg}, k ∈ K. ∎

**Remark (scope).** The proof never uses that z̄ is the inverse of z; it only uses that each δ_z is a
permutation. So Theorem G and G1 hold verbatim for one-way worlds whose letters are permutations. G is
a statement about permutation structure, not about two-way motion.

**Corollary G1.** For group worlds, min ≤ k is in Σ₂P for every k, including k in binary.
* Guess generators of K (≤ log₂|G| ≤ |V| log |V| of them).
* Check K ≤ G and [G:K] ≤ k by Schreier–Sims (Sims 1970; Furst–Hopcroft–Luks 1980).
* Check coherence in coNP. Its complement is: ∃g, and for every colour c an h_c ∈ K, with c ∉ C(V₀^{h_c g}).

Also min ≤ |V| always, since K = Stab_G(v) for any v ∈ V₀ is coherent: track one hypothesis.

**Corollary G2.** For every fixed k ≥ 1, group-world BEAM-PFDM is coNP-hard, in both models.
* **k = 1.** A layered variant of the R(d) cube reduction works. Variable letters λ_k flip coordinates in every clause cube, and μ flips a layer bit in every token. The token T alternates between answers {1} and {0}. Layer-1 cube regions have answer {0}, and layer-0 cube regions have answer {1} iff the clause is satisfied. Every letter is a total involution, and min = 1 ⇔ φ is unsatisfiable.
* **Fixed k.** *Phase padding* by Z_k (directional), or by D_k with phase-tagged answers (undirected), multiplies min by exactly k. This follows from Theorem G: a coherent subgroup must fix the phase.

---

## 4. Landscape for two-way alias-free worlds (unknown dock)

| | k = 1 | fixed k ≥ 2 / poly k | k binary |
|---|---|---|---|
| general (dead ends allowed) | coNP-complete (round 1, R(d)) | in PSPACE; NP- and coNP-hard; **open** | **NEXP-complete (B)** |
| no dead ends (group worlds) | coNP-complete (G2) | **Σ₂P, coNP-hard (G1, G2)** | Σ₂P (trivially, since min ≤ \|V\|) |
| one-way, for comparison | PSPACE-complete (R(c)) | PSPACE-complete | NEXP-complete (Thm 4) |

---

## 5. Computational evidence (all code written from scratch in this track)

### 5.1 Theorem B

* `python3 test_revnexp.py SEED N m n [sat] [maxfam]`. For every random family 𝓕 it:
  * builds the trimmed layered DFA, asserting L(M) = 𝓕;
  * builds the world, asserting reversibility and determinism;
  * builds D from a brute-force minimum hitting set;
  * checks D **exactly** (`pfdm.check_simulator`: BFS over all reachable pairs (D-state, information state));
  * checks the lower-bound structure: the information states of the words p̂#r_v are pairwise incompatible across different v (a single query separates them), and inside one v the incompatibility graph has chromatic number h (SAT);
  * with `sat`, computes the exact minimum by a SAT encoding over the information automaton.
* Results (all logs in `logs/`), every summary line `bad=0`:

| run | instances | notes |
|---|---|---|
| `dir 41 100 2 2` | 100 | T = 7, h ≤ 3 |
| `dir 42 100 3 1` | 100 | |
| `dir 43 60 3 2` | 60 | |
| `dir 44 50 4 1` | 50 | |
| `dir 45 40 4 1` with families of up to 25 patterns | 40 | |
| `sat 46 12 1 1` | 12 | exact minima from SAT: 7 = 3+4 for h = 1 (7 instances), 11 = 6+5 for h = 2 (5 instances); all lie in [hT+1, \|D\|] |
| `und 51 60 2 2`, `und 52 60 3 1` (`test_und.py`) | 120 | undirected version: D × parity checked exactly; lower-bound structure = hT |
| `mutant 61 60 3 1` (`mutant_revnexp.py`) | 60 | the checker rejects all broken simulators: A (ignore the tracked pattern) 48/48, B (closets forget context) 60/60, C (no tracker) 48/48 |

* **Round-2 threshold checks** (`r2/count_check.py SEED N m [check]`, logs in `logs/r2/`). For each random
  family the script picks the *theorem's* n (minimal with T ≥ P\*), builds D and D_und, and checks: every
  itemised type count of §2.4; the parity lemma (each timed state occurs with one parity in D_und); P_dir ≤ P\*,
  P_und ≤ P\*, T ≥ P\*; with `check`, both simulators exactly against the world (BFS over all reachable pairs).

| run | families | n used | exact check | result |
|---|---|---|---|---|
| `count_check.py 11 40 1 check` | 40 (m = 1) | 6 | D and D_und, all 40 | bad = 0, worst P_und/P\* = 0.983 |
| `count_check.py 12 15 2 check` | 11 (m = 2; stopped by the 15-min timeout after 11 of 15) | 7–8 | D and D_und, up to 2.4·10⁶ pairs | bad = 0 |
| `count_check.py 13 60 2` | 60 (m = 2) | 7 | – | bad = 0, worst 0.924 |
| `count_check.py 14 60 3` | 60 (m = 3) | 7–10 | – | bad = 0, worst 0.776 |
| `count_check.py 15 30 4` | 30 (m = 4) | 9–13 | – | bad = 0, worst 0.610 |

* `r2/scale_n.py` (`logs/r2/scale_n.log`): four fixed families, n = 1…14. P_dir grows by exactly 8 and
  P_und by exactly 14 per unit of n; P_dir, P_und ≤ P\* in all 56 cases. This confirms both the refuters'
  diagnosis and that the corrected linear terms are tight.
* Version 1 runs (`logs/v1/`) hit the zigzag assertion (§2.6).
* Example line: `fam=['*1', '01', '1*', '10'] h=2 T=7 |D|=71 (trie-part 14, P=57) D_ok=True pairs=607 chi=14 chi==hT:True`.

### 5.2 Theorem G

`python3 group_test.py SEED N nmax dir|und`, on random unions of permutation automata with random answers and 1–3 docks. It compares:
* the exact SAT minimum;
* the minimum index of a coherent subgroup, found by enumerating all subgroups;
* (newest runs) an exact check of the coset automaton of the optimal K.

| run | worlds | mismatches | max \|G\| | minima histogram |
|---|---|---|---|---|
| `logs/group/g_101_300_5_dir.log` (with coset check) | 300 | 0 | 120 | {1:183, 2:38, 3:30, 4:29, 5:20} |
| `logs_g_11_300_5_dir` | 300 | 0 | 120 | |
| `logs_g_12_300_5_und` | 300 | 0 | 12 | |
| `logs_g_14_150_6_und` | 150 | 0 | 12 | |

* The runs `g_102` (und, 3 involutions, n ≤ 6) and `g_103` (dir, n = 6) were too slow, because subgroup enumeration in S₆ stalls, and I stopped them. g_102 reached about 75 worlds with no MISMATCH line; g_103 gives no usable data. Neither is counted above.
* (Round 1 reported an inline check "P ≤ P_max on 150 instances, ratio ≤ 0.86". It used only n ≤ 2 and only the directional model, so it could not see the 8n-vs-7n error or the undirected overhead. It is superseded by the threshold-n checks in §5.1.)
* `python3 group_hard.py cnf 1 150 / 3 150 / 4 200`: 500 formulas (23 unsatisfiable), 0 mismatches for "min = 1 ⇔ unsatisfiable". Every letter is asserted total and involutive.
* `python3 group_hard.py pad 2 80`: min(padded) = k·min in all 80 instances, directional (cyclic) and undirected (dihedral), with k ∈ {2,3} and min ≤ 4. (The round-1 script only *counted* directional mismatches; re-reading the histogram, all undirected entries also equal k·min.)
* Round 2, script fixed to count both models: `python3 group_hard.py pad 7 120` (`logs/r2/pad_7_120.log`): 120 instances (58 directional, 62 undirected), `mismatches (dir and und) 0`.

---

## 6. Literature

arXiv API queries are logged in `lit/arxiv_searches.txt`:
* "combinatorial filter" AND reversible;
* filter minimization AND group;
* permutation automata AND minimization;
* inverse automata AND minimization;
* reversible automata AND minimal;
* filter reduction AND robot.

Semantic Scholar was not reachable this round. Crossref and OpenAlex are blocked.

Relevant works:
* **Fleischer–Stober–Thumm–Weiß, *Membership and Conjugacy in Inverse Semigroups*** (arXiv 2502.10103, ICALP 2025). Intersection non-emptiness of inverse automata is PSPACE-complete even with two states. This is the closest known "dead ends cause hardness" phenomenon. In our filters dead hypotheses *relax* the constraints (union semantics), so their theorem does not transfer directly to fixed k.
* **Lohrey–Rosowski–Zetzsche, *Membership problems in finite groups*** (arXiv 2206.11756): rational subset membership in permutation groups is NP-complete.
* **Zhang–Shell, *A general class of combinatorial filters that can be minimized efficiently*** (arXiv 2209.04567): deterministic-input filters; it does not cover group or reversible structure.
* Lavado–Pighizzini–Prigioniero, *Minimal and reduced reversible automata*: minimisation *within* the class of reversible DFAs. This is a different problem.

The minimal-ideal argument of Theorem G is standard semigroup theory. I did not find the statement "optimal union-semantics estimators of permutation filters are coset automata" anywhere, and claim it as new with low confidence about priority. Refuter 3 ran independent arXiv searches (group-language separation, permutation-automata minimisation, incompletely specified machines, cover automata, combinatorial filters; `refute3/lit_arxiv.txt`) and also found no prior statement; this is not a complete literature search. Theorem B's ingredients (SUBCUBE-HIT, amplification, closets) come from round 1. The new parts are:
* the monotonicity principle (in reversible worlds, deaths only weaken point-hitting constraints);
* the compatibility path tokens that defeat zigzag teleportation.

---

## 7. Hostile self-review

* **B depends on sso-upper N1.** NEXP-hardness of SUBCUBE-HIT for DFA presentations is a round-1 result of this project, not externally refereed; the synthesis puts it at about 90%. My reduction uses only its statement.
* **B's upper bound is proved by a case analysis** (Lemma B.2) that I wrote out only for the non-mechanical cases. The full product check covers every case on 470 instances. Those instances are small: m ≤ 4, n ≤ 2, worlds with up to about 100 D-states.
  * The general proof is a finite letter-type case split.
  * The mutants show the checker is sensitive.
* **Exact SAT minima were computed only for m = 1, n = 1** (plus refuter 2's m = 2, n = 1 cases), which is tiny. In the threshold regime T ≥ P\* the instances are far too large for SAT. There the *upper* bound min ≤ hT + P\* is now checked by exact simulator verification for m ≤ 2 (51 instances), while the lower bound min ≥ hT+1 rests on the proof (and on small-n structure checks).
* **The round-1 constants were wrong** (7n instead of 8n; no undirected bound; par closets misdescribed). All three refuters caught this; my own round-1 test of P ≤ P_max used n ≤ 2, below the regime the theorem uses. Lesson recorded: test quantitative claims at the parameters the theorem actually uses.
* **Physical honesty for B.**
  * The start is one of 1 + #ε + 2n docks in disconnected buildings, as in round 1's R(d) and Thm 4.
  * The number of labels grows with the instance.
  * A single connected building is not covered.
* **G is weaker than it looks.** min ≤ |V| is trivial in group worlds, so "Σ₂P for binary k" carries no extra weight. The real content is:
  * the subgroup characterisation;
  * Σ₂P for fixed k. (Round 1 contrasted this with "PSPACE-complete for general filters"; refuter 3
    rightly notes that general *aliasing* filters are the wrong baseline. The fair baseline, reversible
    alias-free worlds with dead ends at fixed k, is open, so no separation at fixed k is claimed.)

  Also, group worlds (no dead ends at all) are a strong physical restriction, and the proof of G does
  not use reversibility beyond the letters being permutations.
* **The Σ₂P certificate** uses the standard polynomial-time Schreier–Sims machinery. This is cited, not re-implemented; the code enumerates groups explicitly.
* **No Lean formalisation this round.** Lemma B.1 and the coset bound are short, but unformalised.
* **Not addressed:**
  * fixed k ≥ 2 with dead ends;
  * whether group worlds at fixed k are Σ₂P-hard;
  * aliasing combined with group structure.

## 8. Open problems (sharpened)

1. Reversible worlds with dead ends at fixed k = 2. Is the problem PSPACE-hard, or in the polynomial hierarchy? A natural route to membership is to verify a candidate estimator in coNP. The obstacle: the estimator is not reversible, so probes move its state, and the "∃ alive" structure of union semantics differs from the "∀ alive" structure of inverse-automata intersection, which is PSPACE-complete (Fleischer et al.).
2. Are group worlds at fixed k Σ₂P-complete? For k = 2, coherence of index-2 subgroups means coherence of homomorphisms G → Z₂.
3. Theorem B with a single connected building, or with a bounded number of labels.
