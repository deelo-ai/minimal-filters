# Injective (alias-free) beam worlds: coNP verification and small estimators

> **Supports:** robotics paper Lemma 5.3, Thm 5.5, Cors 5.6–5.8.
>
> **Read the paper first;** this is the working report behind it, written during the research rounds
> (see [`docs/PROCESS.md`](../../docs/PROCESS.md)). The `refute*/` subfolders hold the checking agents' reports.
>
> **Internal labels used below:** Theorem V = Thm 5.5.
>
> **Quick check** (from the repository root): `(cd supplement/alias-free-worlds/code && python3 -B certcheck.py 1 400 rev)`

*Original title of the working report:* Track `rev-polyk` (round 3, revised after review): small estimators for injective (alias-free) worlds

Folder: `supplement/alias-free-worlds`. It contains:
* `code/`: Python written from scratch for this track, with logs in `code/logs/` and `code/logs3/`;
* `lean/Pump.lean` and `lean/lean_output.txt`;
* `lit/`: search logs;
* `refute1/`, `refute2/`, `refute3/`: the three independent refuters' code and logs (they found no break).



**Changes in this revision**, all prompted by the review:
1. Lemma 4(ii) now fixes p_β = q_β = ε. Before, the generating set was exact only in that case.
2. The soundness direction of Theorem V now inserts the correct walk, which realises δ_{r_α}^{-1}∘h_l.
3. The claims about novelty and significance are cut back:
   * Σ₂P for *group* worlds is round-2 Corollary G1.
   * Lemma 4 is the classical Schützenberger-group / strongly-connected-class machinery of computational semigroup theory.
   * "O1 settled" and "separates Σ₂P from NEXP" are withdrawn.
4. Conditional slogans now state their hypothesis ("unless coNP = PSPACE", "unless P = coNP").
5. C2 now assumes wall-to-wall beams, and its hypothesis is stated per survivor.
6. The one-way injective, binary-k entry now cites round-1 Theorem 4 (unconditional).
7. "Barrier" is renamed to "failed attempts".
8. The Lean table is corrected: `pump` exposes only ∃N, and the link to the estimator is informal.
9. **New evidence:** a genuine polynomial-time certificate *checker* with its own Schreier–Sims (`code/certcheck.py`). It is tested in both directions, completeness and soundness with explicit refuting words (§4.2).

---

## 0. Results at a glance

**Background problem O1** (round 1 `supplement/beam-worlds/README.md`; round 2 `supplement/permutation-and-reversible-worlds/README.md` §8.1). For unions of
reversible deterministic filters (two-way motion, no aliasing, unknown start), is "min ≤ k", with k fixed or
polynomially bounded, below PSPACE? Before this track the status was:
* in PSPACE in general;
* in Σ₂P for *group worlds* (no dead ends; round-2 G1);
* coNP-hard for every fixed k (R(d), round-2 G2 padding);
* NP-hard for every fixed k ≥ 4 (round-1 Prop 5 / O'Kane–Shell).

| # | Statement | Status |
|---|---|---|
| **V** | **Verifying a given estimator is in coNP.** Let F be an injective union filter (every letter is a partial injection, dead ends allowed; reversibility *not* needed) and D an explicit DFA with outputs. Then "D is **not** a simulator of F" has a polynomial certificate, checkable with Schreier–Sims in time poly(\|V\|, \|Σ\|, \|V₀\|, \|D\|). The certificate is a surviving dock, a path through the SCCs of survivor × D, and one permutation per SCC. | Proved (§2). The combinatorial lemmas are machine-checked in a generic form. Lemma 4 is standard semigroup theory (references in §7). Tested: <br>• certificate-shaped search vs BFS: 0 / 9,765 mismatches; <br>• new checker: 5,193 certificates extracted from refutations all accepted, and 5,630 accepted random certificates realised as explicit words that all refute D; <br>• three independent refuter codes: 0 mismatches. |
| **Σ₂** | **Σ₂P upper bound with dead ends.** For injective union filters, PFDM with k in unary (every fixed k, every polynomial bound) is in **Σ₂P**. This extends round-2 G1 from group worlds to worlds with dead ends and to injective one-way worlds. Together with the inherited lower bounds: coNP-hard for every k ≥ 1 and NP-hard for every fixed k ≥ 4. So it is not PSPACE-hard unless PSPACE = Σ₂P, and for fixed k ≥ 4 it is in neither NP nor coNP unless NP = coNP. | Membership proved (§3.1); hardness inherited. The exact class, between "NP- and coNP-hard" and Σ₂P, is **open**. |
| **C1** | **k = 1 is coNP-complete for unions of injective deterministic filters.** In robot terms these are one-way worlds in which no region has two incoming gates with the same label. Unless coNP = PSPACE, round-1 R(c)'s PSPACE-hardness therefore needs entry aliasing (merging). | Corollary of V (§3.2). The permutation special case is classical. |
| **C2** | **k = 1 when the survivor's component is acyclic: polynomial.** If every dock's component has an acyclic beam graph (e.g. wall-to-wall, pairwise non-crossing beams in a simply connected polygon), then min ≤ 1 is decidable in polynomial time by an explicit formula. | Proved (§3.3). Own test: 4,483 checks. Refuters' tests: 9,000 checks, and 1,500 antichain-profile checks. All 0 mismatches. |
| — | **Σ₂P-hardness** for fixed or polynomial k | **Open.** Three failed attempts are recorded in §6. They are not a barrier theorem. |

**One-paragraph answer.** For alias-free worlds with dead ends, *checking* a candidate estimator drops from
PSPACE to coNP. Hence *finding* one of polynomial size is in Σ₂P. The key step that round 2 missed is
this: probes that are closed walks of the product survivor × estimator, repeated to an idempotent power,
return both the survivor and the estimator state exactly. Every other token is then either fixed or
killed, so maximal killing is free, and the unkillable tokens move by a permutation group. The lower
bounds remain NP-hard and coNP-hard, and the true class is unknown.

---

## 1. Model

A filter F = (V, V₀, Σ, δ, c) is an **injective union filter** when:
* every δ_z is a partial injection on V;
* V₀ ⊆ V is the set of docks (tokens);
* every c(v) is a non-empty set of colours.

The semantics is union semantics:
* I(w) = δ_w(V₀), the set of surviving token positions. Tokens never merge, by injectivity.
* C(w) = ⋃_{v∈I(w)} c(v).
* A *simulator* is a complete DFA D = (Q, q₀, τ, out) with out(D(w)) ∈ C(w) whenever I(w) ≠ ∅.
* min(F) is the least \|Q\| over simulators.

Words act left to right: δ_{uv} = δ_v ∘ δ_u.

Reversible filters (δ_{z̄} = δ_z^{-1}) are the special case derived from two-way alias-free beam worlds (round-1 robot Lemma 1), in both the directional
and the undirected model. In a one-way world with no in-place observations, δ_z is injective iff no
region is entered by two z-gates.

**VER(F, D)** asks whether D is a simulator. **PFDM(F, k)** asks whether min(F) ≤ k.

---

## 2. Theorem V

Fix F and D.

**Base.** For a dock x (the intended survivor), B_x is the deterministic partial automaton on the pairs
(a, q) reachable from (x, q₀), with (a, q) --z--> (δ_z(a), τ(q, z)) when δ_z(a) is defined. Its size is at most \|V\|·\|Q\|.
Paths of B_x are exactly the words that keep x alive, together with D's run on them.

**Killable.** A position b is *killable at β* if some closed walk γ of B_x at β has δ_γ(b) undefined. Such
a walk stays inside the SCC of β.

**Lemma 1 (pumping; Lean `orbit`, `pump`).** Let g be a partial injection of a finite set A. For every b,
either the orbit of b dies within \|A\| steps, or b is periodic with period p ≤ \|A\|. Hence g^N with
N = \|A\|! fixes the periodic points and is undefined elsewhere.

*Proof.* If the orbit does not die, two of its first \|A\|+1 points coincide. Injective cancellation
(`piter_cancel`) then gives g^p(b) = b. ∎

**Lemma 2 (probe insertion; Lean `probe_insert`, `base_insert`, `refutation_preserved`).** Suppose B_x is
at β after u, γ is closed at β, and N is as in Lemma 1 for g = δ_γ. Then:
* u·γ^N·v drives B_x, and hence D, exactly as u·v does;
* every token is either dead after u·γ^N·v or at the same position as after u·v;
* every token whose position after u is killed by γ is dead.

So a refutation u·v (some token alive, out(q_end) ∉ C) stays a refutation after the insertion. **Killing by
base-closed pumped probes is free.** ∎

**Lemma 3 (invariance; Lean `killable_invariant`).** Let β and β' be in one SCC, with walks u: β→β' and
u': β'→β, and let δ_u(b) = c. Then b is killable at β iff c is killable at β'.

*Proof.*
* (⇐) If γ' kills c at β', then u·γ'·u' is closed at β and kills b.
* (⇒) Suppose γ kills b at β.
  * If δ_{u'}(c) is undefined, then u'·u kills c.
  * Otherwise let ρ = u·u', which is closed at β.
    * If the ρ-orbit of b dies at step m ≥ 1, then u'·ρ^{m−1}·u kills c.
    * If b is ρ-periodic with period p, then u'·ρ^{p−1}·γ·u kills c.

  All these walks are closed at β'. ∎

**Lemma 4 (unkillable tokens move by a group).** Let S be an SCC of B_x, β ∈ S, and T a set of positions
none of which is killable at β.

* **(i)** (Lean `unkillable_survives`.) Every walk inside S from β is defined on T, because it extends to
  a closed walk at β.
* **(ii)** For α ∈ S let Ω_α be the set of points δ_u(t) with t ∈ T and u a walk in S from β to α.
  * Every edge of S maps Ω_α injectively and totally into Ω_{α'}. The map is total by (i) and Lemma 3.
  * Composing around any cycle gives an injective self-map of a finite set. Hence every edge map is a
    bijection, and \|Ω_α\| is constant on S.
  * The closed walks at β act on Ω := Ω_β as a finite monoid of permutations, i.e. a group H.
  * Choose walks p_α: β→α and q_α: α→β in S, **with p_β = q_β = ε** (e.g. BFS trees rooted at β). Then
    H is generated by the permutations of p_α·z·q_{α'} (one per edge α --z--> α' of S) together with
    r_α := p_α·q_α.

  *Proof of the generating set.* Write a closed walk as γ = z₁…z_s, passing through β = α₀, α₁, …, α_s = β.
  Then
  γ ≡ (p_{α₀} z₁ q_{α₁})·r_{α₁}^{-1}·(p_{α₁} z₂ q_{α₂})·r_{α₂}^{-1}⋯(p_{α_{s−1}} z_s q_{α_s})
  as permutations of Ω. The reason is that q_{α_i}·r_{α_i}^{-1}·p_{α_i} acts as the identity
  Ω_{α_i} → Ω_{α_i}: as bijections, δ_{p_{α_i}} = δ_{q_{α_i}}^{-1}∘δ_{r_{α_i}}.
  The first and last factors need p_{α₀} = q_{α_s} = ε, which holds because α₀ = α_s = β.
  (Without this normalisation, conjugate by r_β and add it as a generator. Reviewers 1 and 2 caught this.)
* **(iii)** The tuples of positions of T reachable at α by walks in S from β are exactly
  {δ_{q_α}^{-1}(h(t))_{t∈T} : h ∈ H}.
  * ⊆: u·q_α is closed, so δ_u = δ_{q_α}^{-1}∘δ_{u q_α}.
  * ⊇: given h ∈ H, take a closed walk γ with δ_γ = δ_{r_α}^{-1}∘h, which exists because H is a group.
    Then δ_{γ p_α} = δ_{p_α}∘δ_{r_α}^{-1}∘h = δ_{q_α}^{-1}∘h. ∎

This is the classical structure of a strongly connected class of a transformation (here partial-injection)
semigroup acting on a set, also called its Schützenberger group:
* Lallement–McFadden 1990;
* Linton–Pfeiffer–Robertson–Ruškuc 1998 and 2002;
* the "holonomy" terminology follows Eilenberg/Zeiger.

I claim no novelty for Lemma 4.

**Theorem V.** D is not a simulator of F iff there exist:
* a dock x;
* SCCs S₁, …, S_m of B_x along a path of B_x, with entry states β₁ = (x, q₀), β₂, …, β_m;
* exit states α_l ∈ S_l with letters z_l such that α_l --z_l--> β_{l+1} ∉ S_l (for l < m), and an end
  state α_m;
* elements h_l ∈ H_l;

such that the following holds. Put A₁ = V₀∖{x}, and for each l:
1. T_l is A_l minus the positions killable at β_l.
2. U_l = δ_{q_{α_l}}^{-1}(h_l(T_l)).
3. A_{l+1} is the set of defined positions of δ_{z_l}(U_l).

The condition is that, with α_m = (a, q), out(q) ∉ c(a) ∪ ⋃_{u∈U_m} c(u).

*Proof.*
* **Soundness.** Build the word phase by phase. In phase l:
  1. for each live killable token, insert a pumped probe γ^N closed at β_l (Lemma 2);
  2. insert a closed walk realising δ_{r_{α_l}}^{-1}∘h_l;
  3. append p_{α_l} and z_l.

  By Lemmas 2 and 4, the survivor and D follow the certificate path, and the live tokens at the end
  are exactly U_m. So the word refutes D.
* **Completeness.** Let w refute D, and take x alive at its end.
  * At each SCC entry of the run of w in B_x, insert pumped probes for every killable token. By Lemma 2
    the result w\* still refutes D.
  * In w\*, the live set at entry l is A_l, and after the probes it is T_l.
  * Inside S_l nothing further dies (Lemma 4(i) with Lemma 3), and the segment u_l of w\* inside S_l
    gives h_l := δ_{u_l q_{α_l}}|_Ω ∈ H_l.

  The data form a certificate. ∎

**Corollary V′ (VER ∈ coNP).** There are m ≤ \|V\|·\|Q\| phases, and each h_l is a permutation of a
subset of V. The verifier works in polynomial time:
* the killable sets come from BFS in the pair graph (state of S_l, position);
* Ω_α, p_α, q_α and the generators come from BFS;
* membership h_l ∈ H_l is decided by Schreier–Sims (Sims 1970; Furst–Hopcroft–Luks 1980);
* the colours are checked directly.

No reverse letters are used. ∎

**What is new here.** The new ingredient is narrow. It is **free maximal killing by pumped probes that are
closed in survivor × estimator**, for partial injections under union semantics. Combined with Lemma 4,
this puts verification in NP-certificate form even with dead ends.

For *total* permutation letters (group worlds), the analogue was already known: round-2 G/G1, and the
folklore NP certificate (one group element) for intersection non-emptiness of permutation automata,
discussed e.g. by Blondin–Krebs–McKenzie, Comput. Complexity 2016.

The contrast with the "all tokens alive" problem is sharp. Intersection non-emptiness of inverse automata
is PSPACE-complete even with 2 states (Fleischer–Stober–Thumm–Weiß, arXiv 2502.10103). Union semantics
escapes this only because tokens may be killed.

---

## 3. Consequences

### 3.1 Σ₂P membership and the landscape

**Corollary Σ₂.** For injective union filters, PFDM(F, k) with k in unary is in Σ₂P: guess D (k states,
k·\|Σ\| transitions, k outputs), then decide VER in coNP.

Lower bounds, all inherited and not re-verified in this round:
* coNP-hard for every fixed k ≥ 1: R(d) for k = 1, and round-2 G2 phase padding in group worlds, which
  are injective;
* NP-hard for every fixed k ≥ 4, already with one dock: round-1 Prop 5 / O'Kane–Shell on two-way trees,
  min = χ + 1;
* for k ∈ {2, 3} only coNP-hardness is known (min ≤ 3 ⇔ 2-colourable is in P).

Consequences:
* not PSPACE-hard unless PSPACE = Σ₂P;
* for fixed k ≥ 4, in neither NP nor coNP unless NP = coNP.

With k in binary, the problem is NEXP-hard (round-2 Theorem B, conditional on sso-upper N1). B's hard instances have exponentially large
minima. So, unless NEXP ⊆ Σ₂P, the extra hardness at binary k comes from instances whose optimum is
super-polynomial. Earlier versions of this file said the budget encoding "separates" the classes; that is
withdrawn, since no such separation is known.

**Landscape (alias-free worlds, unknown dock):**

| | k = 1 | fixed k ≥ 2 / poly k | k binary |
|---|---|---|---|
| two-way, no dead ends (group worlds) | coNP-complete (G2) | in Σ₂P (round-2 G1); coNP-hard | in Σ₂P (G1) |
| two-way, dead ends allowed | coNP-complete (R(d)) | **in Σ₂P (new, via V)**; coNP-hard; NP-hard for k ≥ 4 | NEXP-hard (B, conditional on N1) |
| two-way, survivor components acyclic | **P (new, C2)** | in Σ₂P; NP-hard for k ≥ 4 (Prop 5 uses trees) | open |
| one-way, entry-alias-free (injective) | **coNP-complete (C1)** | **in Σ₂P (new)**; coNP-hard | NEXP-complete (round-1 Theorem 4: its out-tree worlds are injective) |
| one-way with entry aliasing | PSPACE-complete (R(c)) | PSPACE-complete | NEXP-complete |

Why round-1 Theorem 4's worlds are injective: after sink duplication, every room has a unique parent, and
the parent's outgoing labels are distinct. So no two z-gates enter one room (reviewer 1's observation).

### 3.2 Corollary C1 (k = 1, injective, not necessarily reversible)

With \|Q\| = 1, B_x is just x's reachable part of the world. Theorem V gives NP certificates for "colour c
is refuted", so min ≤ 1 is in coNP. Hardness comes from R(d) (reversible, hence injective).

**Automata form.** Non-universality of a union of partial-injection DFAs started from several initial
states has NP certificates. To see this, add a guard vertex with all-letter self-loops coloured "rej" and
colour the accepting states "acc"; "acc is refuted" is then non-universality. For permutation DFAs this is
classical, and priority for the partial-injection version is unverified.

R(c) uses junction rooms entered by several same-label gates, and an absorbing sink. Both are
non-injective. So, **unless coNP = PSPACE**, R(c)'s PSPACE-hardness at k = 1 requires entry aliasing.

### 3.3 Corollary C2 (acyclic components, k = 1)

**Statement.** Let x be a dock whose component, as an undirected multigraph with one edge per beam, has
no cycle, loop or parallel edge. Then every closed walk at x reduces freely to ε: the step back over an
edge a–b uses the unique letter mapping b to a, which is z̄ in the directional model and z in the
undirected one. By cancellation (round-1 Lemma R1(iii)), such a walk acts on *every* token, in any
component, as a partial identity. So H is trivial.

B_x is a single SCC because the world is reversible. Theorem V then reads:

> colour c is refuted with survivor x ⇔ ∃ vertex a in x's component with
> c ∉ c(a) ∪ ⋃_{y∈Sup(x)} c(δ_{p_a}(y)),

where:
* Sup(x) is the set of docks not killable at x;
* p_a is the tree path from x to a.

If this holds for every dock (all dock components acyclic), min ≤ 1 is in P. Other components may be
cyclic, as long as they contain no dock.

**Geometry.** If beams are wall-to-wall chords of a simply connected polygon and pairwise non-crossing,
then every beam separates the polygon. The region graph is then a tree. Beams that end in free space do
not separate and are not covered.

**Reading.** Unless P = coNP, the coNP-hardness at k = 1 needs cycles.

For k ≥ 2 on trees I claim nothing: the SCC-DAG of B_x can still encode a covering-type search.

### 3.4 Practical reading

Verifying a candidate estimator needs only:
* the products (dock component × D), each of size ≤ \|V\|·k;
* their SCCs;
* the killable sets.

All of this is polynomial. The only exponential part is the NP-type search over SCC paths and group
elements for a bad certificate, and the group part disappears on simply connected maps. A refutation is
human-readable: a dock, a route through components, and a loop pattern per component.

---

## 4. Computational evidence (own code, `code/`)

Run everything from `code/` (python3, python-sat).

### 4.1 Certificate-shaped search vs exhaustive BFS (round-3 original)

The programs:
* `world.py`: random worlds plus `check_sim`, an exact BFS over (D-state, alive set);
* `satmin.py`: SAT-exact minimum;
* `structref.py`: the search over survivors, SCCs of B_x, maximal killing, orbits computed from the
  Lemma-4 generators, and exits.

| run | pairs | result |
|---|---|---|
| `test_structref.py 1 300 rev`, `2 300 oneway` (random D) | 600 | 0 mismatches |
| `test_struct2.py 1 150 rev`, `2 150 oneway` (SAT-optimal D plus 6 mutants) | 1,267 | 0 |
| `test_struct2.py 11/12 400 rev`, `13/14 400 oneway` (`logs/big_*.txt`) | 7,028 | 0 |
| `test_struct3.py 24 150 oneway` (permutation-heavy, n ≤ 11; `logs/stress_ow_24.txt`) | 258 | 0 |
| `test_struct3f.py 41 80 rev`, `42 80 rev`, `43 80 oneway` (`logs/stressf_*.txt`, all completed) | 204 + 180 + 228 | 0 |
| **total** | **9,765** | **0 mismatches** |
| Ablation `test_struct2.py 3 150 rev wkill`, `4 150 oneway wkill` (kill with closed walks of the *world* component, ignoring D) | 1,295 | 185 false refutations |
| C2: `test_tree_k1.py 31 1500`, `32 300` | 4,483 colour checks | 0 |
| C2 ablation: `test_tree_ablation.py 33 400` (tree formula on cyclic worlds) | 800 | 24 mismatches |

Not counted:
* `test_struct3.py 21/22/23` was stopped without output;
* `exp_revD.py` timed out;
* the `log_s2_*_nokill.txt` ablation crashes by design.

### 4.2 New: a real polynomial-time certificate checker (`certcheck.py`, `test_bsgs.py`)

`certcheck.py` implements Corollary V′ literally. Given a certificate (x, [(β_l, h_l, α_l, z_l)]), it:
* recomputes the killable sets, Ω, the BFS trees with p_β = q_β = ε, and the Lemma-4 generators;
* asserts Lemma 4(i)/(ii) structurally (totality, constant \|Ω_α\|, q_α bijective);
* decides h_l ∈ H_l with its **own deterministic Schreier–Sims** (class `BSGS`);
* propagates A_l, T_l, U_l and checks badness.

Its Schreier–Sims was itself tested against brute-force closure:
* `python3 test_bsgs.py 1 3000`, `2 3000` (degree ≤ 7) and `3 300 8` (degree ≤ 8): group orders and
  random membership queries;
* 0 errors (`logs3/bsgs_3.txt`).

A first version had a bug, caught by this test and fixed.

Per (world, D) pair there are three tests.
* **(C) Completeness.** Every BFS refutation word is converted into a certificate exactly as in the
  completeness proof, once per possible survivor. The checker must accept it.
* **(S) Soundness.** Six random certificates are drawn. Their h_l are random products of generators or,
  with probability about 0.15, random permutations, mostly non-members. Each accepted certificate must
  correspond to a BFS non-simulator.
* **(W) Explicit words.** Every accepted certificate whose h_l were drawn as generator words is turned
  into an explicit word by the soundness construction. The word consists of pumped killing probes (with
  exponent a multiple of every period and at least \|V\|), the h-word, r_α^{ord−1}, p_α and z. Simulating
  it directly must refute D.

| run (`python3 certcheck.py SEED N MODE`) | pairs (non-sim) | (C) certs accepted | (S) accepted / drawn | (W) words refuting | max \|H\| at root |
|---|---|---|---|---|---|
| `1 400 rev`, `2 400 rev` | 800 (667) | 1,666 / 1,666 | 1,767 / 4,800 | 1,726 / 1,726 | 9! |
| `1 400 oneway`, `2 400 oneway` (non-reversible partial injections) | 800 (664) | 1,569 / 1,569 | 1,512 / 4,800 | 1,468 / 1,468 | 9! |
| `1 400 perm`, `2 400 perm` (permutations with 0–2 holes) | 800 (768) | 1,926 / 1,926 | 2,438 / 4,800 | 2,414 / 2,414 | 9! |
| `DMODE=sat certcheck.py 7 300 {rev,oneway,perm}` (D = SAT-optimal simulator or one-entry mutant) | 347 (22) | 32 / 32 | 22 / 2,082 | 22 / 22 | 9! |

Soundness failures: 0. Logs: `logs3/cc_*.txt`, `logs3/sat_*.txt`.

**Ablation `ABL=nomember`** (skip the Schreier–Sims membership test, i.e. accept any permutation of Ω):
* `ABL=nomember certcheck.py 5 200 rev` gives 1 soundness failure;
* the `DMODE=sat` rev run gives 1 more.

The checker without the group test accepts a certificate for a true simulator, so the membership test
matters. **Caveat:** this ablation is *weakly* sensitive (2 hits). Random non-members rarely produce a
bad colour, and most random D are non-simulators anyway, so (S) on simulators is a small-sample test.
The strongest evidence for soundness is (W): 5,630 explicit refuting words, every one verified by direct
simulation.

### 4.3 Independent replication by the three refuters (their code, no shared imports)

* **`refute1/indep.py`**: certificate search vs BFS over (q, alive set) on non-inverse-closed, reversible
  and permutation-heavy worlds. 27,000 pairs, 0 mismatches.
  * Dropping holonomy gives 63 mismatches in 4,800 pairs.
  * Dropping killing fires an assertion.
  * `refute1/c2test.py`: 9,000 C2 checks, 0 mismatches.
* **`refute2/cert.py`** compares the *antichain of minimal achievable answer-unions per D-state*, a
  stronger test than yes/no. 3,027 pairs, tuple orbits up to 15,120, 0 mismatches.
  * Ablations: `ABL=nogroup` gives 32 mismatches; `ABL=worldkill` gives 25.
  * `refute2/c2test.py 5 1500`: 0 mismatches; dropping Sup gives 318 / 1,500.
  * On random cyclic worlds the C2 formula happened to give 0 / 1,600 mismatches. Random labels make
    holonomy of unkillable tokens nearly always trivial, so random cyclic worlds exercise H only weakly.
    The perm modes of §4.2 are the stress test for H.
* **`refute3/lemma4.py`**: the generator-based orbit formula vs BFS over (base state, token tuple),
  600 / 600 agree, orbits up to 3,024.

**Honest limits.**
* Instances are small: n ≤ 11, ≤ 7 docks, k ≤ 5.
* The search programs enumerate orbits. Only `certcheck.py` uses Schreier–Sims, and it does so for
  checking, not searching.

---

## 5. Lean 4 (`lean/Pump.lean`)

Run with `cd lean && lake env lean ../supplement/alias-free-worlds/lean/Pump.lean`. The output is
in `lean/lean_output.txt`, and refuter 1 re-ran it (`refute1/lean_rerun.txt`): 0 errors, no
`sorry`/`admit`/`native_decide`/`axiom`.

| declaration | content | axioms |
|---|---|---|
| `orbit`, `pump` | orbit dichotomy; `pump` states **∃ N ≥ 1** with the idempotent property (the witness is \|A\|!, but the statement does not expose it) | propext, Classical.choice, Quot.sound |
| `run_pinj`, `run_append`, `run_rep` | words act as partial injections; append and power laws | standard |
| `probe_insert`, `base_insert`, `refutation_preserved` | Lemma 2 | standard |
| `killable_invariant` | Lemma 3 | standard |
| `unkillable_survives` | Lemma 4(i) | propext, Quot.sound |

**Scope.** These are *generic* pumping and invariance lemmas over an abstract deterministic `step` and an
abstract predicate `Good`. Nothing formal ties `step` to (survivor position, D-state), or `Good` to
out(d) and the colours; that link is informal. Not formalised:
* Lemma 4(ii)/(iii), which is standard and cited in §7;
* the assembly of Theorem V;
* Schreier–Sims.

---

## 6. Failed attempts at Σ₂P-hardness (not a barrier)

Three sketches, each with the obstruction it met.

1. **Barrington S₅ encoding.**
   * *Setup:* D is forced to S₅ permutations, choice letters encode ∃a, and world tokens check ∀b.
   * *Failure:* the refuter inserts commutators of block letters. These are closed for all tokens but move D.
   * *Complaint tokens:* a token recording dishonesty is either killed or returned to its pre-probe
     position by pumping (Lemma 1). It cannot permanently record an event.
2. **Assertion automaton** D = {OK, FAIL}.
   * *Failure:* FAIL must be a valid output after any false assertion, and the world does not know a.
   * Making FAIL always valid lets a 1-state estimator succeed.
   * *Lesson:* every colour D outputs must be justified by world information.
3. **Linear or normal-subgroup choices in group worlds.**
   * *Failure:* coherence of ker φ for φ: G → Z_p is linear algebra, so these choices give only coNP.
     This restates round-2 G/G1 facts.

Not tried:
* non-normal subgroup choices (round-2 O2);
* DP-hardness by disjoint composition, which looks routine but was not carried out.

These failures are not evidence against Σ₂P-hardness.

---

## 7. Literature

**Searches.** arXiv queries are logged in `lit/searches.txt` and `refute3/lit/searches3.txt`.
Semantic Scholar returned HTTP 429.

**Prior work this track builds on:**
* **Schützenberger groups of strongly connected classes / orbit algorithms.** Lallement–McFadden, *J. Symbolic Comput.* 10 (1990);
  Linton–Pfeiffer–Robertson–Ruškuc, "Groups and actions in transformation semigroups", *Math. Z.* 228
  (1998), and "Computing transformation semigroups", *J. Symbolic Comput.* 33 (2002). Lemma 4(ii)/(iii)
  is an instance of this theory. Cited by reviewer 3, not re-read by me.
* **Holonomy decomposition.** Eilenberg (Zeiger); see Egri-Nagy–Nehaniv, arXiv 1508.06345. Source of the word "holonomy" only.
* **Schreier–Sims.** Sims 1970; Furst–Hopcroft–Luks 1980.
* **Permutation automata.** Blondin–Krebs–McKenzie, *Comput. Complexity* 2016: intersection of
  permutation automata and the group-element certificate. Not re-read. Makes C1's permutation case
  classical.
* **Fleischer–Stober–Thumm–Weiß, "Membership and Conjugacy in Inverse Semigroups"**, arXiv 2502.10103.
  It proves intersection non-emptiness of inverse automata PSPACE-complete even with two states, and
  cites the PSPACE-completeness of inverse-semigroup membership (Birget–Margolis 2008). This is the
  "all alive" contrast.
* **Lohrey–Rosowski–Zetzsche**, arXiv 2206.11756: rational subset membership in groups. Not needed.

**Not found** (quick searches, so priority is uncertain):
* the partial-injection union-universality statement of C1;
* any estimator-verification result for injective worlds.

---

## 8. Hostile self-review (after the review round)

* **Is V correct?** Three reviewers re-derived it. The one real gap was the generating set when p_β ≠ ε,
  now fixed by normalisation (§2). The soundness walk is now stated correctly. `certcheck.py` tests the
  proof's two constructive directions literally: extraction of certificates, and construction of words
  from certificates. Both pass on 2,747 pairs with holonomy groups up to S₉.
* **Is V new?**
  * Only the free-killing step is new.
  * Lemma 4 is classical.
  * The no-dead-end case is round-2 G1 and permutation-automata folklore.
  * Σ₂P for unary k is new *only* for worlds with dead ends and for injective one-way worlds.
* **The hardness side is inherited.** Prop 5 and G2 were not re-verified here. k ∈ {2, 3} has only
  coNP-hardness. The exact class is open. "O1 settled" is withdrawn.
* **Conditional statements:**
  * "not PSPACE-hard" assumes PSPACE ≠ Σ₂P;
  * "aliasing is needed" assumes coNP ≠ PSPACE;
  * "cycles are needed" assumes P ≠ coNP;
  * the binary-k two-way NEXP-hardness is conditional on N1.
* **Robotics.**
  * The model assumes no aliasing. Real beam sensors alias, and then fixed k is PSPACE-complete
    (round-1 R(a)).
  * C2 fails for maps with loop corridors.
  * V is a worst-case upper bound; the practical search is still exponential in the holonomy part.
  * There is no real-world data.
