# SSO PFDM-DEC and minimal separating DFAs are NEXP-complete: the second proof

> **Supports:** theory paper §7.3 (second proof of Thm 1.1), Lemma 5.4 (colour compression), Thm 8.1 (UFAs; Bin′ is proved only here).
>
> **Read the paper first;** this is the working report behind it, written during the research rounds
> (see [`docs/PROCESS.md`](../../docs/PROCESS.md)). The `refute*/` subfolders hold the checking agents' reports.
>
> **Internal labels used below:** Lemma 7.1 = Lemma 5.4; Theorems 1–3 = the second proof of §7.3; `sso-upper` = [`../subcube-hit/`](../subcube-hit/).
>
> `pfdm.tex` is the project's earlier report, which is not included; its labels map to the theory paper as in [`../INDEX.md`](../INDEX.md#labels-of-the-earlier-report-pfdmtex).

*Original title of the working report:* SSO PFDM-DEC with binary k is NEXP-complete — and so is the minimal separating DFA for two disjoint finite languages given by unambiguous automata

Track `sso-hard`, deepened version. All files are in `supplement/sso-nexp-hardness`.
Notation follows the earlier report `pfdm.tex` (not included in this repository). This file is self-contained: the core proof of an earlier draft is reproduced in Sections 2–7 with the
refuters' corrections applied.

**What changed in this deepening round (summary).**
1. *Strengthening (new, Theorem 4 / §U):* the hard instances are **unambiguous**. The minimal complete DFA
   separating two disjoint finite languages given by **acyclic unambiguous NFAs (UFAs)** over {a,b} is
   NEXP-complete. Together with the easy observation that the problem is in NP as soon as one side is a
   DFA, this gives a sharp **DFA/UFA dichotomy** (Theorem 5): NP-complete vs NEXP-complete.
2. *Evidence without fooling-set assistance:* the refuters' main caveat (the NO-side SAT runs relied on
   fooling-set symmetry breaking) is removed. A prefix-tree SAT encoding with only generic
   first-occurrence symmetry breaking confirms `min(F) ≥ k` (UNSAT at k−1) **and** "SAT at k iff the
   tiling instance is solvable" on 158 instances, 95 YES / 63 NO, ℓ ≤ 3, T ≤ 3 (§8, E5).
3. *Lean 4 (new):* the general SSO lemmas the proof rests on — the characterisation "deterministic
   simulators of an SSO filter = closed monochromatic covers" (Lemmas 2.1–2.3), the conflict/fooling-set
   lemma (Lemma 2.2), and the colour-compression identity `min(F²) = min(F)+1` (Lemma 7.1, both
   directions, including that F² is SSO) — are machine-checked, no `sorry`, standard axioms only (§L).
   The reduction-specific Theorem 6.1 is **not** machine-checked.
4. *Corrections requested by the refuters:* Section 1 and Remark 9 are now explicitly labelled
   heuristic (Remark 9 is withdrawn as a result); the citation "Chen–Hofman–Ornak (ATVA 2021)" was wrong
   and is replaced by Kupferman–Lavee–Sickert, ATVA 2021 (arXiv:2107.01566); probes in Lemma 7.1 are
   added only from old vertices; Corollary 2 is noted to be promise-free; the novelty over
   `cor:sep` of pfdm.tex is stated precisely (disjointness / SSO / unambiguity, not the separating-DFA
   problem itself).

## 0. Statements

**Theorem 1.** PFDM-DEC with k in binary is NEXP-complete on string-single-output (SSO) input filters.
It stays NEXP-hard for SSO filters that are also acyclic, have one initial vertex, give every vertex one
colour, and have two observations and two colours.

**Corollary 2 (succinct Gold / disjoint separating DFA).** Given two acyclic NFAs A_0, A_1 over {a,b}
with L(A_0) ∩ L(A_1) = ∅ and k in binary, deciding whether some complete DFA with at most k states
accepts every word of L(A_1) and no word of L(A_0) is NEXP-complete. (Promise-free: disjointness of two
NFAs is decidable in polynomial time by a product emptiness test, so instances violating it can be
mapped to a fixed NO instance.)

**Corollary 3.** PFDM-DEC under intersection semantics, with k binary, is NEXP-complete.

**Theorem 4 (unambiguous inputs; new in this round).** Corollary 2 remains NEXP-hard when A_0 and A_1
are **unambiguous** (every word has at most one accepting run), acyclic, over {a,b}. Moreover A_0 and A_1
can be taken to be one and the same acyclic NFA N with a single initial state, differing only in their
sets of final states, such that N with the union of both final sets is still unambiguous. Unambiguity of
an NFA is decidable in polynomial time, so this is again promise-free.

**Theorem 5 (DFA/UFA dichotomy).** Let SEP be the problem of Corollary 2.
(a) If at least one of A_0, A_1 is a DFA, SEP is in NP (with k in binary), and it is NP-hard already
when both are DFAs (tries of explicit finite samples; Gold 1978).
(b) If A_0, A_1 are UFAs, SEP is NEXP-complete (Theorem 4), even for acyclic UFAs over {a,b}.
Hence, unconditionally (NP ≠ NEXP), the jump from DFA to UFA presentations is exponential.

Theorems 1–3 settle open question 3 of `sec:open` of pfdm.tex: union freedom (information states with
two admissible outputs) is not needed for NEXP-hardness. Previously known: NP-hard and in NEXP
(Cor. `cor:sso`). Membership in NEXP: Theorem `thm:nexp` of pfdm.tex (or directly: guess a DFA with
≤ k states, verify by product constructions in time polynomial in its size).

## 1. Why the old architecture does not adapt, and what replaces it (informal, heuristic)

*This section is motivation only; nothing in it is used in the proofs, and its impossibility claims are
heuristic and not proved.*

In the union reduction of pfdm.tex, the "colour" of an address u is the class state that u# reaches,
and the constraint between u and its neighbour x is read by the string u#x through a free leaf output.
In SSO the outputs of u#u and u#x must both be fixed by disjoint NFA languages that read u and then x,
which seems to force "diagonal vs. edges" to be separated by sequential polynomial NFAs — something one
does not expect for interesting graphs.

The new idea: **put the exponential witness into the *contents* of exponentially many cover sets, and
propagate it with coordinate-wise moves of the NFA's bit memory.** The NFA can move the memory set
M_g = {m_{i,g_i}} to M_{g⊕e_k} on a symbol f_k (flip bit k), because every memory vertex moves
independently. The deterministic simulator has exactly one state per address g (rigid trie), so content
flows by closure from the state of g to the *unique* state of g⊕e_k. The equality-type relation
"g' = g⊕e_k", which a sequential NFA cannot test, is supplied by determinism of the simulator plus
rigidity. A matching gadget forces each address state to absorb exactly one "tile" information state.
Hypercube adjacency with Gray codes embeds the 2^n × 2^n tiling grid.

## 2. Preliminaries

F = (V, V_0, Y, τ, C, c) is a filter, post(S,y) is the y-successor set, and V_F(s) is the
reached set. Every vertex below has exactly one colour, and we write c(v) for it. F is SSO iff
every reachable V_F(s) ≠ ∅ is monochromatic.

**Lemma 2.1 (cover sets of a simulator).** Let F be SSO and let F' = (Q, q_0, Y, δ, C, c')
be a deterministic output simulator. Let P ⊆ V × Q be the set of pairs reachable from
V_0 × {q_0}, as in Theorem `thm:product`, and let W_q := {v : (v,q) ∈ P}. Then:
(a) V_F(s) ⊆ W_{δ(s)} for every s ∈ L(F);
(b) if v ∈ W_q has a y-successor, then δ(q,y) is defined and post(W_q, y) ⊆ W_{δ(q,y)};
(c) every W_q is monochromatic.

*Proof (direct; machine-checked as `sso_pfdmDec_iff_cover`, direction ⇒).* Equivalently,
W_q = {v : ∃ s ∈ L(F), v ∈ V_F(s), δ(s) = q}. (a) is immediate. (b) If v ∈ W_q via s and v −y→ w,
then w ∈ V_F(sy), so sy ∈ L(F) ⊆ L(F'); by determinism the run of F' on sy passes through q, so δ(q,y) is
defined, equals δ(sy), and w ∈ W_{δ(q,y)}. (c) If v ∈ W_q via s, then ∅ ≠ c'(q) ⊆ C(F,s) = {c(v)} by SSO,
so c'(q) = {c(v)}; hence all members of W_q have the colour c'(q). ∎

**Definition (conflict).** Vertices u, v *conflict* if some y ∈ Y* and some u' ∈ post({u},y),
v' ∈ post({v},y) satisfy c(u') ≠ c(v'). Sets S, S' conflict if some u ∈ S and v ∈ S'
conflict.

**Lemma 2.2.** No W_q contains two conflicting vertices. Hence if V_F(s) and V_F(s')
conflict, then δ(s) ≠ δ(s').

*Proof (machine-checked as `cover_no_conflict`, `cover_index_ne_of_conflict`).* Let y = y_1⋯y_r witness the conflict of u, v ∈ W_q, and let u_1 ∈ post(u,y_1) lie on
the path to u'. By 2.1(b), δ(q, y_1) is defined and u_1 ∈ W_{δ(q,y_1)}. Iterating gives
u', v' ∈ W_{δ(q,y)}, which contradicts 2.1(c). The second claim follows from 2.1(a). ∎

**Lemma 2.3 (simulators from closed families).** Let F have single-coloured vertices (SSO is not needed here). Let 𝒲 be a family of
monochromatic subsets of V such that V_0 ⊆ W_0 for some W_0 ∈ 𝒲, and such that for every
W ∈ 𝒲 and y ∈ Y with post(W,y) ≠ ∅ a member h(W,y) ∈ 𝒲 with post(W,y) ⊆ h(W,y) is
designated. Then the DFA with states 𝒲, initial state W_0, δ(W,y) = h(W,y) (undefined when
post(W,y) = ∅), and colour c'(W) = the colour of W output simulates F.

*Proof.* Induction on |s| gives V_F(s) ⊆ δ(s) for s ∈ L(F). If sy ∈ L(F), then
post(δ(s), y) ⊇ V_F(sy) ≠ ∅, so δ(s)y is defined. The output on s is the colour of δ(s), which
is the unique colour of V_F(s). ∎

## 3. The intermediate problem HCT (hypercube tiling)

An HCT instance is (1^ℓ, T, A, Forb, Bad):
- tiles [T] = {0,…,T−1};
- a DFA A = (R, r_0, δ_A) over {0,1}, with r(g) := δ_A(r_0, g) for g ∈ {0,1}^ℓ (the *type* of g);
- Forb ⊆ [T] × R × [T] × R × [ℓ];
- Bad ⊆ [T] × R.

It asks whether some t : {0,1}^ℓ → [T] satisfies (t(g), r(g)) ∉ Bad for all g, and
(t(g), r(g), t(g⊕e_k), r(g⊕e_k), k) ∉ Forb for all g and k. Here e_k is the k-th unit
vector, and bit k of g is the k-th symbol read.

**Proposition 3.1.** HCT is NEXP-hard.

*Proof.* We reduce from Exp-Tiling (T, R_h, R_v, t_0, 1^n): tile the 2^n × 2^n grid with
t_0 at (0,0), where horizontal neighbours lie in R_h and vertical ones in R_v. This problem is
NEXP-complete [Fürer 1984; van Emde Boas 1997], and pfdm.tex uses the same source.

*Gray code.* Let G(i) = i ⊕ ⌊i/2⌋, written as n bits with the MSB first. G is a bijection
{0,…,2^n−1} → {0,1}^n. For i < 2^n−1 let τ(i) be the number of trailing ones of i. Then
i ⊕ (i+1) = 2^{τ+1} − 1, so G(i) ⊕ G(i+1) = (2^{τ+1}−1) ⊕ (2^τ−1) = 2^τ. Hence G(i)
and G(i+1) differ exactly in the bit at MSB-position β(G(i)) := n − τ(i) ∈ [n]. Put
β(G(2^n−1)) := ⊥. Since i_1 = G_1 and i_p = i_{p−1} ⊕ G_p, a DFA reading G(i) MSB first can
keep the current decoded bit and the length of the current run of ones (O(n²) states). It
therefore knows β(G(i)) at the end.

*The instance.* Let ℓ = 2n and write g = (a, b) with a, b ∈ {0,1}^n. Cell (i,j) gets
address cell(i,j) = (G(i), G(j)), a bijection between cells and addresses. The DFA A reads a
then b. Its final state records (β(a), β(b), [a = b = 0^n]), with O(n³) states. Bad := {(t,r) : r
says "origin", t ≠ t_0}. For k ≤ n (the a-part), put (t, r, s, r', k) into Forb iff
[β_a(r) = k and (t,s) ∉ R_v] or [β_a(r') = k and (s,t) ∉ R_v]. For k = n + κ (the b-part), use
the same rule with β_b, κ and R_h.

*Correctness.* If β_a(g) = k, then g ⊕ e_k = cell(i+1, j) when g = cell(i,j). If
β_a(g⊕e_k) = k, then g⊕e_k = cell(i−1, j). The same holds for the b-part. So every
HCT constraint is a vertical or horizontal grid constraint read in the correct orientation, or
it is vacuous. Conversely, for each grid pair, (cell(i,j), k = β_a(cell(i,j))) or the
horizontal analogue is a constraint that enforces it. The origin constraint is Bad. So
tilings and HCT solutions correspond via t(cell(i,j)) = tile(i,j). Everything is polynomial
in n + |T|. ∎

(The computational check of this proposition is in §7: E2.)

## 4. The construction F = F(ℓ, T, A, Forb, Bad)

Depth colours d_0, …, d_ℓ. Sink colours: one per sink, listed below. Bits a, a' ∈ {0,1}.
Positions i, k ∈ [ℓ]. Tiles t, s ∈ [T]. Types r ∈ R. "Junk index" ι ∈ [T−1].

**Vertices** (colour in brackets):
- Main trie: t_j (0 ≤ j ≤ ℓ) [d_j]; ι_0 := t_0 is the only initial vertex; q := t_ℓ.
  Memory m_{i,a,j} (1 ≤ i ≤ j ≤ ℓ) [d_j]. Flipped copies m'_{i,a} and q' [d_ℓ].
- D-trie (shared skeleton): s^D_j [d_j], m^D_{i,a,j} [d_j]; tile carriers p_{t,r,j}
  (0 ≤ j ≤ ℓ−1) [d_j]; leaf tiles τ_{t,r} [d_ℓ]; tags τ'_{t,r,k} [d_ℓ].
- Junk tries: s^J_{ι,j} (0 ≤ j ≤ ℓ) [d_j]; memory m^J_{i,a,j} [d_j] (shared across ι).
- u [d_ℓ].
- Sinks, each a vertex with its own colour and no transitions: o_0, o_1, X_0, X_1, Z_0,
  Z_1, K_0, K_1, M_main, M_U, S_u, M_{J,ι} (ι ∈ [T−1]), M_{D,t} (t ∈ [T]). That makes
  2T+10 sinks.

**Observations:** 0, 1; f_k (flip); σ_i (bit query); μ (marker test); κ; ξ_t; ζ_{t,r}; D_t;
J_ι; υ; and ω_x for each sink x.

**Transitions** (and no others):
- (M1) t_j −a→ t_{j+1}, t_j −a→ m_{j+1,a,j+1}, and m_{i,a',j} −a→ m_{i,a',j+1}, for j < ℓ.
- (M2) m_{i,a,ℓ} −f_k→ m'_{i, a⊕[i=k]}; q −f_k→ q'.
- (M3) m_{i,a,j} −σ_i→ o_a and m'_{i,a} −σ_i→ o_a; t_j −μ→ M_main (all j), q' −μ→ M_main;
  q −κ→ K_1.
- (D1) t_0 −D_t→ s^D_0 and t_0 −D_t→ p_{t,r_0,0}. Then s^D, m^D move like (M1). Also
  p_{t,r,j} −a→ p_{t,δ_A(r,a),j+1} if j+1 < ℓ, and −a→ τ_{t,δ_A(r,a)} if j+1 = ℓ.
- (D2) m^D_{i,a,j} −σ_i→ o_a; p_{t,r,j} −μ→ M_{D,t}.
- (D3) τ_{t,r} −f_k→ τ'_{t,r,k}; τ_{t,r} −ξ_{t'}→ Z_1 if t' = t and → Z_0 if t' ≠ t;
  τ_{t,r} −ζ_{t,r}→ X_1; τ_{t,r} −κ→ K_0 iff (t,r) ∈ Bad.
- (D4) τ'_{s,r',k} −ζ_{t,r}→ X_0 iff (t, r, s, r', k) ∈ Forb.
- (J) t_0 −J_ι→ s^J_{ι,0}. Then s^J_{ι,·} and m^J move like (M1).
  m^J_{i,a,j} −σ_i→ o_a; s^J_{ι,j} −μ→ M_{J,ι} (all j).
- (U) t_0 −υ→ u; u −μ→ M_U; u −σ_1→ S_u.
- (Ω) t_0 −ω_x→ x for every sink x.

**Threshold:** k := 3T·2^ℓ + 11.

F has O(ℓ² + T|R|ℓ) vertices and is computable in polynomial time. It is **acyclic**: (M1) and
(D1) raise depth, (M2) and (D3) lead from depth-ℓ vertices to vertices without flip
transitions, and every other transition ends in a sink. It has one initial vertex, and every
vertex has one colour.

## 5. Behaviour of F

Write M_p := {t_j} ∪ {m_{i,p_i,j} : i ≤ j} for p ∈ {0,1}^j with j < ℓ.
Write E_g := {q} ∪ {m_{i,g_i,ℓ}} and E'_g := {q'} ∪ {m'_{i,g_i}} for g ∈ {0,1}^ℓ.
Similarly D_{p,t} := {s^D_j} ∪ {m^D_{i,p_i,j}} ∪ {p_{t,δ_A(r_0,p),j}} for |p| = j < ℓ, and
D_{g,t} := {s^D_ℓ} ∪ {m^D_{i,g_i,ℓ}} ∪ {τ_{t,r(g)}}. Finally J_{ι,p} := {s^J_{ι,|p|}} ∪ {m^J_{i,p_i,|p|}}.

**Lemma 5.1 (reached sets).** Every non-empty reached set is one of the following:
- V(p) = M_p (|p| < ℓ), V(g) = E_g, and V(g f_k) = E'_{g⊕e_k};
- V(D_t p) = D_{p,t}, V(D_t g) = D_{g,t}, and V(D_t g f_k) = {τ'_{t,r(g),k}};
- V(J_ι p) = J_{ι,p}; V(υ) = {u}; V(ω_x) = {x};
- a single sink reached from one of the above by one test symbol (σ_i, μ, κ, ξ, ζ). In
  particular V(D_t g f_k ζ_{t',r'}) = {X_0} or ∅.

*Proof.* Induction on the length, by inspection of the transitions. Memory vertices move
independently, so a bit adds the vertex of the new bit and shifts the depth, and a flip f_k
maps {m_{i,g_i,ℓ}} to {m'_{i,(g⊕e_k)_i}}. The vertices at depth ℓ of the D- and junk-tries
have no flip transitions, except τ. Primed vertices and tags have no flip transitions, so a
second flip crashes. ∎

**Corollary 5.2.** F is SSO. Every set in Lemma 5.1 lies in a single depth colour or is a
single sink.

**Lemma 5.3 (rigid clique).** Let K consist of the following strings:
- all p ∈ {0,1}^{≤ℓ} (main trie, 2^{ℓ+1}−1 strings);
- J_ι p for p ∈ {0,1}^{≤ℓ} and ι ∈ [T−1] ((T−1)(2^{ℓ+1}−1) strings);
- D_t p for p ∈ {0,1}^{≤ℓ−1} and t ∈ [T] (T(2^ℓ−1) strings);
- υ, and ω_x for all 2T+10 sinks x.

Then |K| = 3T·2^ℓ + 11 = k, and the reached sets of any two members conflict.

*Proof.* Count: T(2^{ℓ+1}−1) + T(2^ℓ−1) + 1 + 2T+10 = 3T2^ℓ + 11. For conflicts, take two
distinct members.
- Different colours (different depth, or a sink): y = ε.
- Same depth, same kind, different prefixes: σ_i at a position where they differ, which
  gives o_0 against o_1.
- Same depth, different kind: μ gives different M-sinks. The kinds are main (t_j, q → M_main),
  junk ι (→ M_{J,ι}), D-trie t (p_{t,·,j} → M_{D,t}) and u (→ M_U); the D-trie appears only
  at depths < ℓ.

So any two members conflict. ∎

By Lemma 2.2, **every k-state simulator sends the k members of K to k distinct states, so
each of its states is δ(κ) for exactly one κ ∈ K.** Write Q_g := δ(g), J_{ι,g} := δ(J_ι g),
and so on.

**Lemma 5.4 (hosts).** In every k-state simulator:
- (a) If s ∈ L(F) and V(s) ∈ {E_g, E'_g}, then δ(s) = Q_g. More generally, any state q
  with W_q ⊇ E'_g is Q_g.
- (b) If s = D_t g, then δ(s) ∈ {Q_g} ∪ {J_{ι,g} : ι ∈ [T−1]}.
- (c) For t ≠ t', δ(D_t g) ≠ δ(D_{t'} g).

*Proof.* Every state is δ(κ) for some κ ∈ K, and W_{δ(κ)} ⊇ V(κ) by 2.1(a). By Lemma 2.2
everything in it must be conflict-free with V(κ).

(a) The set E_g or E'_g has colour d_ℓ, which excludes κ of smaller depth and the sinks.
Main leaves g'' ≠ g are excluded by σ_i (m or m' against m). Junk leaves are excluded by μ
(q, q' → M_main against s^J_{ι,ℓ} → M_{J,ι}). u is excluded by μ.

(b) The set D_{g,t} has colour d_ℓ. Leaves at other addresses are excluded by σ_i, and u
by σ_1 (m^D_{1,·,ℓ} → o_· against u → S_u).

(c) τ_{t,r(g)} and τ_{t',r(g)} conflict via ξ_t (Z_1 against Z_0). Apply Lemma 2.2. ∎

## 6. Correctness

**Theorem 6.1.** min(F) ≥ k always, and min(F) = k iff the HCT instance has a solution.

*Proof.* The lower bound follows from Lemma 5.3 and Lemma 2.2.

**(⇒)** Let F' have k states. Fix g. By 5.4(b,c), the T strings D_t g go injectively into the
T states Q_g, J_{1,g}, …, J_{T−1,g}, hence bijectively. So there is exactly one tile t(g)
with δ(D_{t(g)} g) = Q_g, and then W_{Q_g} ⊇ E_g ∪ D_{g,t(g)}.
- q and τ_{t(g),r(g)} must not conflict. They would conflict via κ (K_1 against K_0) if
  (t(g), r(g)) ∈ Bad, so (t(g), r(g)) ∉ Bad.
- Fix k' ∈ [ℓ] and g' := g⊕e_{k'}. Both q and τ_{t(g),r(g)} have f_{k'}-successors, so by
  2.1(b) the state p := δ(Q_g, f_{k'}) is defined and W_p ⊇ post(E_g ∪ D_{g,t(g)}, f_{k'})
  = E'_{g'} ∪ {τ'_{t(g),r(g),k'}}. By 5.4(a), p = Q_{g'}.
- Hence W_{Q_{g'}} contains both τ_{t(g'),r(g')} and τ'_{t(g),r(g),k'}. Under
  ζ_{t(g'),r(g')} these go to X_1 and, if (t(g'), r(g'), t(g), r(g), k') ∈ Forb, to X_0.
  By Lemma 2.2 the tuple is therefore not in Forb.

Since g'⊕e_{k'} = g and both g and k' are arbitrary, t solves HCT.

**(⇐)** Let t solve HCT. For each g fix a bijection π_g : [T−1] → [T] ∖ {t(g)}. Define the
family 𝒲 with one member per element of K:
- main prefixes: M_p (|p| < ℓ);
- main leaves: W_g := E_g ∪ D_{g,t(g)} ∪ E'_g ∪ {τ'_{t(g⊕e_k), r(g⊕e_k), k} : k ∈ [ℓ]};
- junk prefixes J_{ι,p} (|p| < ℓ), and junk leaves J_{ι,g} ∪ D_{g,π_g(ι)};
- D-prefixes D_{p,t} (|p| < ℓ);
- U := {u} ∪ {all tags τ'};
- each sink as a singleton.

Every member is monochromatic: leaves and U are entirely at depth colour d_ℓ, prefixes are
at their depth colour, and sinks are singletons. Also V_0 = {t_0} = M_ε. The designated hosts
h(W,y), for every member W and every y with post(W,y) ≠ ∅, are:

| member W | symbol y | post(W,y) | host |
|---|---|---|---|
| M_p, \|p\|=j<ℓ | a ∈ {0,1} | M_{pa} or E_{pa} | M_{pa} or W_{pa} |
| M_p | σ_i, μ | {o_{p_i}}, {M_main} | sink |
| M_ε only | D_t, J_ι, υ, ω_x | D_{ε,t}, J_{ι,ε}, {u}, {x} | that member |
| W_g | f_k | E'_{g⊕e_k} ∪ {τ'_{t(g),r(g),k}} | W_{g⊕e_k} (it contains the tag from its neighbour g) |
| W_g | σ_i | {o_{g_i}} (from m, m', m^D) | sink |
| W_g | μ | {M_main} (q, q') | sink |
| W_g | κ | {K_1}, since t(g) is not Bad | sink |
| W_g | ξ_{t'} | {Z_1} or {Z_0} (one tile) | sink |
| W_g | ζ_{t',r'} | {X_1} if (t',r') = (t(g),r(g)), with no X_0 because no tag in W_g is forbidden against the own tile (t solves HCT); otherwise ⊆ {X_0} | sink |
| junk leaf | f_k | {τ'_{π_g(ι), r(g), k}} | U |
| junk leaf | σ_i, μ, κ, ξ, ζ | one sink | sink |
| J_{ι,p} | a, σ_i, μ | next junk node (⊆ its member) or a sink | — |
| D_{p,t}, \|p\| < ℓ−1 | a | D_{pa,t} | D-prefix member |
| D_{p,t}, \|p\| = ℓ−1 | a | D_{g,t} with g = pa | W_g if t = t(g), else the junk leaf (π_g^{-1}(t), g) |
| D_{p,t} | σ_i, μ | {o_{p_i}}, {M_{D,t}} | sink |
| U | μ, σ_1, ζ | {M_U}, {S_u}, {X_0} | sink |

No other symbol has a transition from these vertices. For example, s^D_ℓ, primed vertices,
tags and q' have no flip transitions, and depth-ℓ vertices read no bits. By Lemma 2.3, 𝒲
gives a simulator with |𝒲| = |K| = k states. ∎

**Corollary 6.2.** SSO-PFDM-DEC with binary k is NEXP-hard on acyclic SSO filters with one
initial vertex and one colour per vertex. The number of colours is ℓ + 2T + 11.

## 7. Two colours and two observations

**Lemma 7.1 (SSO colour compression).** Let F be SSO with V_0 ≠ ∅ and colours C. Define
F² as follows:
- all old vertices get colour 0; add vertices ONE (colour 1) and ZERO (colour 0);
- for every *old* vertex v and κ ∈ C, add a probe v −!_κ→ ONE if c(v) = κ, and v −!_κ→ ZERO otherwise
  (no transitions leave ONE or ZERO);
- keep the old transitions.

Then F² is SSO with two colours, acyclic if F is, has the same initial vertices, and
min(F²) = min(F) + 1.

*Proof (machine-checked as `compress_iff` and `F2_sso`).* The reached sets are V_F(s) (colour 0); V(s!_κ) = {ONE} if κ is the colour of
V_F(s) and {ZERO} otherwise (all of V_F(s) has one colour); and longer strings crash. So F²
is SSO.

Upper bound: take a simulator of F, colour all its states 0, and add a state o of colour 1.
Set δ(q, !_κ) = o if q has colour κ, and the initial state (colour 0) otherwise.

Lower bound: let H simulate F². Let Q = {δ_H(s) : s ∈ L(F)}; all of these have colour 0. The
state δ_H(!_{C(F,ε)}) has colour 1, so it is not in Q, and |H| ≥ |Q| + 1. For
q = δ_H(s) with s ∈ L(F), exactly one κ, namely the colour of s, has δ_H(q, !_κ) of colour 1.
This makes the colour of q well defined. Restricted to Q, with this colouring, H simulates F:
δ_H(sy) = δ_H(δ_H(s), y) ∈ Q whenever sy ∈ L(F). ∎

**Lemma 7.2.** Bin (Construction `con:bin` of pfdm.tex) maps SSO filters to SSO filters.

*Proof.* By Lemma `lem:bin-reach`, each reached set of Bin(G) is one of:
{[v,ι,0] : v ∈ S} with S reachable in G, which has the colours of S, a single colour; or
{[v,ι,j]} with j ≥ 1, which has colour γ_0; or {X} or {X'}, which have colour γ_1. Theorem
`thm:B` gives min(Bin(G)) = (|Y|+1)·min(G) + 1 and preserves acyclicity, the initial
vertices and vertex single-output. ∎

*Proof of Theorem 1 and Corollaries 2 and 3.* Compose: Exp-Tiling → HCT (3.1) → F (Thm 6.1:
min = k or ≥ k+1) → F² (min + 1) → Bin(F²) (min ↦ (|Y|+1)·min + 1). All steps are exact,
so the threshold maps to (|Y²|+1)(k+1)+1, which is computable in binary. The result is SSO,
acyclic, has one initial vertex, one colour per vertex, two observations and two colours.

For Corollary 2: as in the proof of Cor. `cor:sep`, let A_j accept with the colour-j
vertices. SSO gives L(A_0) ∩ L(A_1) = ∅ and L(A_0) ∪ L(A_1) = L(F). Simulators with at most
k states correspond to complete separating DFAs with at most k states. Acyclic NFAs accept
finite languages.

For Corollary 3: on SSO input C_∩ = C on L(F), so the simulators coincide (Thm `thm:product`).

Membership in NEXP holds by `thm:nexp`. ∎

## U. Unambiguity (Theorem 4)

An NFA N = (V, V_0, δ, Fin) is *unambiguous* if every word has at most one accepting run (a run starts in
V_0, follows δ, and ends in Fin). For a filter we write V(s) for its reached sets.

**Lemma U.0 (a sufficient condition).** Let N have a single initial vertex and let P ⊆ V. Suppose
(i) *(local injectivity)* for every reachable set S = V(s), every symbol y and every vertex w, at most one
v ∈ S has v −y→ w; and (ii) *(spine exactness)* every non-empty reached set meets P in at most one vertex.
Then N with final set P — and with any subset of P as final set — is unambiguous.

*Proof.* By (i) and induction on |s|: for every s and w there is at most one run on s ending in w (two runs
on sy ending in w have their penultimate vertices in V(s) and both have a y-edge to w, so these coincide,
and the prefixes coincide by induction; the base case uses |V_0| = 1). An accepting run on s ends in
V(s) ∩ P, which has at most one element by (ii). ∎

**The spine of F.** For the filter F of §4 let
P := {t_j : 0 ≤ j ≤ ℓ} ∪ {q'} ∪ {s^D_j : 0 ≤ j ≤ ℓ} ∪ {τ'_{t,r,k}} ∪ {s^J_{ι,j}} ∪ {u} ∪ {all sinks}.
(Recall q = t_ℓ.)

**Lemma U.1.** F satisfies (i) and (ii) of Lemma U.0 with this P, and every non-empty reached set meets P
in *exactly* one vertex.

*Proof.* (ii) By Lemma 5.1: M_p ∩ P = {t_{|p|}}, E_g ∩ P = {q}, E'_g ∩ P = {q'}, D_{p,t} ∩ P = {s^D_{|p|}},
D_{g,t} ∩ P = {s^D_ℓ}, {τ'} ∩ P = {τ'}, J_{ι,p} ∩ P = {s^J_{ι,|p|}}, {u}, and singleton sinks; the
memory vertices m, m', m^D, m^J, the carriers p and the leaf tiles τ are not in P.
(i) We list every (symbol, target) pair with more than one source vertex and check that no reached set
contains two of the sources.
- (a, p_{t,r,j+1}) and (a, τ_{t,r}): sources p_{t,r',j} with δ_A(r',a) = r; every reached set contains at
  most one carrier p.
- (a, m^J_{j+1,a,j+1}): sources s^J_{ι,j} for all ι; a reached set contains at most one s^J.
- (σ_i, o_a): sources m_{i,a,j}, m'_{i,a}, m^D_{i,a,j}, m^J_{i,a,j}; each reached set in Lemma 5.1 contains
  memory vertices of one kind only (M_p, E_g: m; E'_g: m'; D: m^D; J: m^J) and for each index i exactly
  one of them.
- (μ, M_main): sources t_j (all j) and q'; at most one per reached set. (μ, M_{D,t}): sources p_{t,·,·}; at
  most one. (μ, M_{J,ι}): sources s^J_{ι,·}; at most one.
- (κ, K_0), (ξ_{t'}, Z_·), (ζ, X_1): sources leaf tiles τ; at most one per reached set (D_{g,t}).
- (ζ, X_0): sources tags τ'; the only reached sets containing tags are the singletons {τ'_{t,r,k}}.
- (f_k, m'_{i,b}): the source is m_{i, b⊕[i=k], ℓ}, unique for fixed k. All other (symbol, target) pairs —
  bits along the tries, (f_k, q'), (f_k, τ'), (κ, K_1), (σ_1, S_u), (μ, M_U), and the symbols D_t, J_ι, υ,
  ω_x from t_0 — have a single source vertex.
F has the single initial vertex t_0. ∎

**Probing only the spine.** Let F^P be F² of Lemma 7.1 but with probes v −!_κ→ ONE/ZERO added only for
v ∈ P. Its reached sets coincide with those of F²: on Y-strings both equal those of F, and
V(s !_κ) = post(V(s) ∩ P, !_κ) is {ONE} or {ZERO} — the same set as in F² — because V(s) ∩ P is a single
vertex of the (unique) colour of V(s). Identical reached sets give identical specifications, hence
min(F^P) = min(F²) = min(F) + 1. With P^♮ := P ∪ {ONE, ZERO}, F^P satisfies (i) (the new targets ONE,
ZERO are entered from the single spine vertex of a reached set) and spine exactness.

**Binarising only the spine.** Let Bin'(G) be Construction `con:bin` with (B2) restricted to
[v, ι, m−1] −a→ X for v ∈ P^♮ (X −a→ X' unchanged). By Lemma `lem:bin-reach`(b), every non-empty reached
set of Bin(G) consisting of phase-(m−1) vertices has the form {[v, ι, m−1] : v ∈ S} with S a non-empty
reached set of G = F^P, which contains a spine copy; so by induction on the word, Bin'(G) and Bin(G) have
the same reached sets, the same specification, and min(Bin'(G)) = min(Bin(G)) = (|Y_G|+1)·min(G) + 1 by
Theorem `thm:B`. Put P^B := {[v, ι, j] : v ∈ P^♮} ∪ {X, X'}. Then Bin'(G) satisfies (i) and spine exactness
for P^B: reached sets are {[v,ι,j] : v ∈ S} (meeting P^B in the copies of S ∩ P^♮, one vertex), {X} or
{X'}; for local injectivity, (a, [v,ι,j+1]) has the unique source [v,ι,j]; (a, X) has sources
[v, ι, m−1] with v ∈ P^♮, at most one per reached set; (b, [w,0,0]) has sources [v, ι, j] with
y_j ∈ τ_G(v,w), at most one per reached set by local injectivity of G; (b, [v,1,0]) has the unique source
[v,0,m−1]; (a, X') has the unique source X.

*Proof of Theorem 4.* Compose Exp-Tiling → HCT → F → F^P → N := Bin'(F^P). N is acyclic, has one initial
vertex and two colours 0, 1, and min(N) = (|Y_G|+1)(min(F)+1)+1, so min(F) = k iff min(N) ≤ k_N :=
(|Y_G|+1)(k+1)+1, and otherwise min(N) ≥ k_N + |Y_G| + 1. Let A_j be N with final set P^B ∩ c^{-1}(j).
Every non-empty reached set of N meets P^B in exactly one vertex, whose colour is the colour of the
(monochromatic) set; hence L(A_j) = {w : V_N(w) ≠ ∅ has colour j}, which are exactly the two languages of
Corollary 2 (disjoint, union = L(N), finite). By Lemma U.0 with final sets P^B, P^B ∩ c^{-1}(0) and
P^B ∩ c^{-1}(1), N, A_0, A_1 are all unambiguous. Complete DFAs with ≤ k_N states separating L(A_1) from
L(A_0) correspond to simulators of N with ≤ k_N states (as in the proof of Corollary 2: a simulator is
completed by redirecting undefined transitions anywhere, and conversely a complete separating DFA,
coloured by acceptance, output-simulates N). Unambiguity is decidable in polynomial time (square
automaton), so the restriction is promise-free. ∎

## D. The dichotomy (Theorem 5)

(a) Suppose A_1 is a DFA with n_1 states. Completing it with a sink gives a complete DFA with n_1 + 1
states accepting exactly L(A_1), which separates since L(A_0) ∩ L(A_1) = ∅. So if k ≥ n_1 + 1 the answer is
YES. Otherwise k ≤ n_1 is polynomial: guess a complete DFA D with ≤ k states and verify
L(A_1) ⊆ L(D) (emptiness of A_1 × complement(D), complement of a complete DFA being free) and
L(A_0) ∩ L(D) = ∅ (emptiness of A_0 × D), both in polynomial time even if the other side is an NFA. If
A_0 is the DFA, use the complement of its completion (n_0 + 1 states). NP-hardness for DFA inputs:
Gold's minimum consistent DFA problem for explicit finite samples S_+, S_- (Gold 1978; Angluin 1978) is
the special case where A_1, A_0 are the prefix-tree DFAs of S_+ and S_-.
(b) is Theorem 4 (hardness) together with NEXP membership.
Since NP ≠ NEXP (time hierarchy), the two cases are provably different. ∎

*Remark.* For poly-bounded k, SEP is in NP for every NFA presentation (Cor. `cor:sso` of pfdm.tex), so it is
the binary encoding of k combined with an ambiguity-free but non-deterministic presentation that yields
NEXP. Equivalently in filter terms: hardness persists even for SSO filters whose every information state
contains exactly one "landmark" (spine) vertex, reached along a unique history.

## L. Machine-checked part (Lean 4 + Mathlib)

File: `lean/SSO.lean` (508 lines), on top of the existing definitions in
`lean/Pfdm/Filter.lean` (Zhang–Shell filters, union semantics,
output simulation, `PFDMDec`). Check with
```
cd lean
\
  lake env lean ../supplement/sso-nexp-hardness/lean/SSO.lean
```
Output (saved in `lean/lean_output.txt`): only deprecation warnings, and
```
'Pfdm.sso_pfdmDec_iff_cover' depends on axioms: [propext, Classical.choice, Quot.sound]
'Pfdm.cover_no_conflict' depends on axioms: [propext]
'Pfdm.cover_index_ne_of_conflict' depends on axioms: [propext]
'Pfdm.F2_sso' depends on axioms: [propext, Quot.sound]
'Pfdm.compress_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
```
No `sorry`, `admit`, `native_decide` or new axiom. Statements:
- `sso_pfdmDec_iff_cover`: for F with single-coloured vertices and SSO, `PFDMDec F.toSpec k` ⇔ there is a
  closed monochromatic cover (`ClosedCover`: sets W i, one containing V_0, a colour o i with
  `col v = o i` on W i, and successor indices h i y with `post (W i) y ⊆ W (h i y)`) with at most k
  members (Lemmas 2.1 and 2.3; `pfdmDec_of_cover` is the ⇐ direction without SSO).
- `cover_no_conflict`, `cover_index_ne_of_conflict`: Lemma 2.2 (conflicting vertices never share a cover
  member; strings with conflicting reached sets reach different members).
- `F2_sso`, `compress_iff`: F² is SSO, and `PFDMDec F².toSpec (k+1) ↔ PFDMDec F.toSpec k` when V_0 ≠ ∅
  (Lemma 7.1 in full).

**Not machine-checked:** Proposition 3.1 (Gray-code embedding), the construction of §4 and Lemmas
5.1–5.4, Theorem 6.1, Lemma 7.2 / Theorem `thm:B` (Bin), §U, and all complexity-theoretic statements.

## 8. Computational evidence (own code, this folder)

Code (all from scratch): `sso_red.py` (builder of F, SSO check by subset construction, pairwise conflict
check, brute-force HCT), `sat_sim.py` (product-test SAT encoding with fooling-set symmetry breaking),
`test_red.py`, `tiling_to_hct.py`, `test_e2e.py`; new in this round: `v2/apta_sat.py`, `v2/test_apta.py`
(fooling-set-free exact SAT), `v2/unamb.py`, `v2/test_unamb.py` (unambiguity pipeline).

- **E1** `python3 test_red.py small 0 30`, `... small 30 60`, `python3 test_red.py l3 0 12`: SAT at k (with
  fooling-set symmetry breaking) agrees with brute-force HCT on 72/72 instances (ℓ ∈ {2,3}, T ∈ {2,3}).
  Outputs: `RESULTS.txt`, `log_small_a.txt`, `log_small_b.txt`, `log_l3_a.txt`.
- **E2** `python3 tiling_to_hct.py 1 300`: Exp-Tiling ⇔ HCT by brute force, 300/300.
- **E3** `python3 test_e2e.py 5 8 F`, `11 10 F`, `7 6 C`: end to end, 24/24 agree (F and F²).
- **E4 (independent refuters, three separate code bases in `refute1/`, `refute2/`, `refute3/`)**: 70 + 264 +
  91 instances, 0 mismatches; YES instances additionally certified by building the explicit (⇐) family and
  checking closure directly; Gray-code step checked up to n = 4 (400/400); colour compression and Bin
  checked on random SSO filters with unassisted exact SAT.
- **E5 (new: no fooling-set assistance).** `v2/apta_sat.py` builds the prefix tree of the finite language
  L(F) (one node per string, labelled by its unique colour — F is acyclic and SSO) and encodes "some
  complete-on-the-tree DFA with ≤ k states is consistent" with only the standard first-occurrence
  (BFS-order) symmetry breaking, which is sound for every input. Command
  `python3 v2/test_apta.py l T N seed0` checks, per instance, SAT@k = [HCT solvable] **and** UNSAT@k−1
  (i.e. min(F) ≥ k, the lower bound of Lemma 5.3, verified without using K), and on NO instances also
  reports SAT@k+1. Logs `v2/log_apta_*.txt`:
  - (ℓ,T,k) = (1,1,17): 30/30 OK (10 YES, 20 NO); (1,2,23): 30/30 (26/4); (1,3,29): 20/20 (20/0);
    (2,1,23): 30/30 (10/20); (2,2,35): 37/37 (25/12; `log_apta_2_2_20_400.txt` is from the interrupted
    earlier session, 17 of 20 seeds finished, plus `log_apta_2_2_20_417.txt`, 20/20); (3,1,35): 9/9
    (2/7, 900 s timeout hit before seed 10); (2,3,47): 2/2 (2/0, timeout).
  - **Total: 158 instances (95 YES, 63 NO), 0 FAIL.** On every instance UNSAT at k−1 was confirmed
    without symmetry breaking derived from K.
  Interesting by-product: on some NO instances SAT@k+1 is also UNSAT (min(F) ≥ k+2), consistent with the
  theorem (which claims only ≥ k+1).
- **E6 (new: Theorem 4 pipeline).** `python3 v2/test_unamb.py l T N seed0` (log `v2/log_unamb.txt`): on 102
  random HCT instances (ℓ ≤ 3, T ≤ 3) it checks: F SSO; spine exactness; (F, P) unambiguous;
  spec(F^P) = spec(F²) (joint subset construction); F^P SSO, spine-exact, unambiguous;
  spec(Bin'(F^P)) = spec(Bin(F^P)); Bin'(F^P) SSO, spine-exact, unambiguous; A_0 and A_1 both unambiguous.
  102/102 OK, 0 FAIL (Bin' has up to ≈12 000 vertices). Sanity checks in the same run: F² with all
  vertices final and Bin with all vertices final are ambiguous (so the spine restriction is necessary).
  Exact minimisation of the two-colour unambiguous instances by unassisted SAT did not finish within
  10 minutes even for ℓ = T = 1 (the probes multiply the prefix tree), so for these the equality of minima
  rests on the spec-equality check plus Lemma 7.1 (machine-checked) and Theorem `thm:B`.
- **Lean** (§L).

## 9. Prior work and searches

- NEXP membership and NP-hardness of SSO PFDM-DEC: pfdm.tex (Thm `thm:nexp`, Cor. `cor:sso`), which lists
  binary-k SSO as open. The separating-DFA reformulation for general (non-disjoint-free) NFA pairs with
  free outputs is `cor:sep` of pfdm.tex; the novelty here is that the two languages are *disjoint* (exact
  specification / SSO) and can be given by *unambiguous* acyclic automata.
- Explicit inputs: Gold 1978 and Angluin 1978 (minimum consistent DFA, NP-complete); Pfleeger 1973
  (incompletely specified machines). Martens, arXiv:2306.03533 (minimal distinguishing DFAs NP-complete),
  and CSL 2026 (LIPIcs.CSL.2026.44). Kupferman, Lavee, Sickert, *Certifying DFA bounds for recognition
  and separation*, ATVA 2021, arXiv:2107.01566 (separation by a k-state DFA, NP-complete for DFA
  inputs). [The earlier citation "Chen–Hofman–Ornak (ATVA 2021)" was an error.] Related: minimising
  UFAs is NP-complete (Björklund–Martens, "The tractability frontier for NFA minimization"); DFA state
  complexity of an NFA is PSPACE-hard.
- Source problem: Exp-Tiling is NEXP-complete (Fürer 1984; van Emde Boas 1997).
- Searches this round: arXiv API queries (`unambiguous AND separating AND automata`,
  `unambiguous AND DFA AND minimization AND complexity`, `NEXPTIME AND DFA`,
  `succinct AND DFA AND identification`, `"consistent DFA"`, `"incompletely specified" AND minimization`,
  `separating AND DFA`; log `lit/arxiv_deep.txt`), Semantic Scholar (rate-limited, 429), and two web
  searches ("minimal separating DFA unambiguous finite automata complexity NEXPTIME", "DFA minimization
  from unambiguous automaton complexity"). Together with the three refuters' searches (logged in
  `refute*/`), no NEXP-hardness result for separating DFAs of NFA/UFA-presented disjoint languages was
  found. I believe Theorems 1, 4, 5 are new, but absence of evidence from keyword searches is not proof.

## 10. Remarks and honest assessment

**Remark 9 (withdrawn as a result; heuristic only).** The earlier "two-level architectures collapse to
Σ2P" sketch is *not* a theorem: the class of instances was never defined and closure obligations for the
non-class states were not handled. It is retained only as intuition for why the old reduction used union
freedom, and is not claimed.

**What is not claimed.** The gap is additive (min = k vs. ≥ k+1; after Bin the ratio still tends to 1),
so nothing new on approximation; whether SSO admits a constant-factor NEXP-hard gap (e.g. via a PCP for
NEXP feeding a gap version of HCT) is open — the obstacle is that one extra simulator state could
repair many violated constraints at once. Fixed or polynomial k remains NP-complete (Cor. `cor:sso`).

**Significance (honest).** For automata theory: a clean succinct analogue of Gold's theorem with a sharp
representation dichotomy — DFA-presented samples: NP-complete; UFA-presented (even acyclic, binary,
finite, disjoint) samples: NEXP-complete — which is unconditional separation of the two cases. For the
filter-minimisation community: exact specifications (SSO: every reachable information state has one
admissible output — the "no don't-care in outputs" case) are already as hard as the general problem;
the hardness of filter reduction stems from the *existence* of nondeterministic merging of
information states, not from output freedom. This does not supply a concrete robot model; the
robotics relevance remains structural.

**Self-assessed weak points.** (1) Theorem 6.1 (the gadget-heavy core) is checked by hand by four readers
(author + three refuters) and by computer for ℓ ≤ 3, T ≤ 3, but not in Lean. (2) §U is a new argument in
this round, checked by computer on 102 instances but read adversarially only by me. (3) Gray-code step
relies on a standard DFA argument, checked up to n = 4. (4) Theorem `thm:B` (Bin) is used as proved
in pfdm.tex; it is not in the Lean library, and was checked computationally by refuter 2 on 39 random SSO
filters (min(Bin) = 3·min + 1). (5) The unambiguous two-colour instances were not minimised by unassisted
SAT (too large); their minima follow from spec equality (checked) plus the proved lemmas.
