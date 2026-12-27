# fm(df → smo) and fm(df → sso) under the relaxed reading R1

> **Supports:** robotics paper Thm 3.4, Obs 3.5, Prop 3.10.
>
> **Read the paper first;** this is the working report behind it, written during the research rounds
> (see [`docs/PROCESS.md`](../../docs/PROCESS.md)). The `refute*/` subfolders hold the checking agents' reports.
>
> **Internal labels used below:** Theorem T1 = Thm 3.4; Lemma S = Lemma 3.2.
>
> **Quick check** (from the repository root): `(cd supplement/wafr22-smo-relaxed && python3 -B validate.py 5 300)`

*Original title of the working report:* Track semR1: the relaxed reading R1 of Zhang–Shell (WAFR 2022), fm(df→smo) and fm(df→sso)

All files are in `supplement/wafr22-smo-relaxed`.

## 0. Results at a glance

| # | Statement | Status |
|---|---|---|
| **T1** | Under **R1** (output compatibility required only for s ∈ L(F), language inclusion L(F) ⊆ L(F'), union semantics), **fm(df→smo) is PSPACE-complete**. Hardness already holds for the question "min ≤ k" with exactly min(F) ≥ k always (so it is hard to decide whether a filter can be shrunk by a prescribed number of states). | **proved**. The generic lemmas and the "wildcard lemma" (core of the NO direction) are machine-checked in Lean. The reduction was checked exactly (SAT + CEGAR, sound and complete) on 168 random padded instances, with 0 disagreements. Three independent round-2 refuters re-implemented the construction from this text and re-checked it with their own solvers (two raw-NFA CEGAR solvers that do not use Lemma S, and one exhaustive hosting enumerator): 330 + 165 + 65 = 560 further padded instances, 0 disagreements |
| T1′ | The *unpadded* version of the same construction is **wrong**: 27 of 28 NO instances have min ≤ k. The failure is exactly the predicted "wildcard" (one track whose blocker hides in the joker). The padding step in the proof is necessary, not cosmetic | computational, explained |
| O | ZS22b's own example F_nd (Sec. 3, "F_nd will process strings 'da' and 'ea', and assign them outputs") violates the literal reading R2. ZS22b's Def. 3, read literally, is R2, so the paper is internally inconsistent. **R1 is the reading under which ZS22b's own examples are correct**, and T1 settles their Theorem 2 claim for fm(df→smo) under that reading. Note that their Lemma 9 proof only shows hardness of *checking*, so before T1 the claim had no proof | text check |
| **S** | fm(df→sso) under R1 is NP-hard (semantics Prop. 10) and in PSPACE (ZS22b Lemma 7). **Exact complexity: still OPEN.** Two observations explain why the known technique does not transfer: (B1) two vertices reached by a common string carry equal colours after every common continuation; (B2) when the budget equals the number of reached states with pairwise disjoint colour sets, the SSO question collapses to the deterministic question (in NP). This covers the budgets of Theorem P of `semantics` and of T1, but **not** reductions with slack above the rigid count | open; B1, B2 proved (Lean-checked core) |

My honest verdict: the smo half of the task is settled (PSPACE-complete). The sso half is **not** settled. I explain why the two existing reductions (at their budgets) cannot settle it. This is not a barrier against all reductions.

**Round-2 changes.** Following the refuters:
* Claim O was softened (Def. 3 read literally is R2).
* B2 is now stated only for the exact-budget case. The earlier sentence "every rigid-counting reduction fails" was an overgeneralisation and is withdrawn.
* B1 is presented as an observation, with its hypotheses made explicit.
* The grid remark was downgraded (it is essentially Prop. G of `semantics`).
* B1 and B2 are now Lean-checked (`lean/SSOBarrier.lean`).
* The Semantic Scholar citation check is now complete.
* The independent re-checks are recorded in §2.4.

## 1. Definitions used

* A filter F = (V, V0, Y, τ, C, c) follows ZS22b Def. 1. Here c(v) ≠ ∅, and transitions may be partial and multi-output.
* V_F(s) is the set of reached states, L(F) = {s : V_F(s) ≠ ∅}, and C(F,s) = ∪_{v ∈ V_F(s)} c(v) (union semantics).
* F is deterministic (df) with partial δ, initial state q0 and colour sets c(q).
* **R1.** F' output simulates F iff
  * (1) L(F) ⊆ L(F'), and
  * (2) C(F',s) ⊆ C(F,s) for every s ∈ L(F).

  Under union semantics, (2) says: every vertex u ∈ V_{F'}(s) has c'(u) ⊆ c(δ(s)).
* fm(df→smo): given df F and k, is there a filter F' (any, nondeterministic) with |V(F')| ≤ k that output simulates F?
* fm(df→sso): the same question, with F' required to be string single-output: |C(F',s)| = 1 for all s ∈ L(F') (ZS22b Def. 4).
* For a vertex u of F' put **Q(u) := {δ(s) : s ∈ L(F), u ∈ V_{F'}(s)}**. Two facts hold for every F' that simulates F under R1:
  * **colour_sub:** q ∈ Q(u) ⇒ c'(u) ⊆ c(q).
  * **step:** if u --a--> u' in F', q ∈ Q(u) and δ(q,a) is defined, then δ(q,a) ∈ Q(u').

  Proof of step: take s with δ(s) = q and u ∈ V'(s). Then sa ∈ L(F) and u' ∈ V'(sa). Note that **no** hypothesis L(F') ⊆ L(F) is used. This is exactly what changes from R2.

**Lemma S (saturation, R1; from `semantics` §1, re-proved).** Take a family 𝒰 of subsets of Q and define the NFA N_𝒰:
* its vertices are the members;
* its initial vertices are the members containing q0;
* the output of U is a colour in ∩_{q∈U} c(q);
* it has an edge U --a--> W iff ∅ ≠ U·a ⊆ W, where U·a = {δ(q,a) defined : q ∈ U}.

Then min_smo(F) = the least |𝒰| over colour-consistent 𝒰 whose N_𝒰 *survives* on L(F) (V_N(s) ≠ ∅ for all s ∈ L(F)).

Proof:
* (≥) 𝒰 = {Q(u)} works. Every edge u --a--> w used by an L(F)-run has ∅ ≠ Q(u)·a ⊆ Q(w), by step.
* (≤) By induction, U ∈ V_N(s) ⇒ δ(s) ∈ U. So colours are compatible, and survival gives inclusion. ∎

## 2. Theorem T1: fm(df→smo) under R1 is PSPACE-complete

**Membership.**
* If k ≥ |V(F)|, answer yes (F simulates itself).
* Otherwise guess F' with ≤ k < |V(F)| vertices.
* Check L(F) ⊆ L(F') by an on-the-fly subset construction (NPSPACE = PSPACE).
* Check compatibility by reachability in the product of F and F' over pairs (δ(s), u ∈ V'(s)).

**Source problem.** UNION-UNIV: given complete DFAs B_1..B_m over Γ (initial states init_i, final sets Fin_i), is ∪ L(B_i) = Γ*? This is PSPACE-complete: it is the complement of DFA-intersection non-emptiness for the complemented DFAs (Kozen 1977).

**Padding (needed, see §2.4).** Let Σ = Γ ∪ {e}. B'_i has states S_i × {0,1}:
* (p,j) --a--> (δ_i(p,a), j) for a ∈ Γ;
* (p,j) --e--> (p, 1−j);
* Fin'_i = Fin_i × {0,1}.

Then L(B'_i) = π^{-1}(L(B_i)), where π erases e. So union-universality is preserved.

**Padding property:** if w ∈ Γ* is a NO-witness, then w and we are NO-witnesses of the padded instance. For every i, the end states of B'_i on w and on we are different: (δ_i(w),0) and (δ_i(w),1). From here on, B_1..B_m denote the padded DFAs, S_i their state sets and Σ their alphabet.

**Construction F = F(B_1..B_m).** "Non-final" means p ∉ Fin_i.

| state | colour set | transitions |
|---|---|---|
| q0 | {ρ0} | # → z0; ν_{i,p} → r_{i,p}; σ_{i,p} → b_{i,p} (p non-final); ν_acc → r_acc; ν_β → β |
| z0 | {ρ_{i,init_i} : i ≤ m} | c → z* (c ∈ Σ); $ → z$ |
| z* | {ρ_{i,p} : all i, p} | c → z* (c ∈ Σ); $ → z$ |
| z$ | {acc} | — |
| r_{i,p} (rigid) | {ρ_{i,p}} | c → r_{i,δ_i(p,c)} (c ∈ Σ); $ → r_acc iff p final |
| r_acc (rigid) | {acc} | — |
| β (rigid, "joker") | {γ} | — |
| b_{i,p}, p non-final ("blocker") | {ρ_{i,p}, γ} | t → r_{i,p}; $ → β |

The budget is **k := 3 + Σ_i |S_i|**, the number of rigid states (q0, r_acc, β and the r_{i,p}). F is deterministic, partial and polynomial. Its colour sets are pairwise disjoint singletons on the rigid states.

**Theorem T1.** Every R1 simulator of F has ≥ k vertices. Moreover, min(F) ≤ k iff ∪ L(B_i) = Σ*.

### 2.1 Lower bound and rigid labelling

All rigid states are reached by F-strings (ε, ν_{i,p}, ν_acc, ν_β), hence by L(F') strings. By colour_sub, Q(u) contains at most one rigid state (their colour sets are disjoint singletons and c'(u) ≠ ∅). So |V(F')| ≥ k.

If |V(F')| = k, pigeonhole gives:
* every vertex u carries exactly one rigid state ρ(u);
* every rigid state lies in Q(u) for exactly one vertex, called its *home*;
* c'(u) = colour set of ρ(u).

Lean: `rigid_unique`, `rigid_confined`. Write u_0 for the home of q0, H(i,p) for the home of r_{i,p}, u_acc for the home of r_acc, and u_X for the home of β.

Immediate consequences when |V(F')| = k:
* (a) The only initial vertex is u_0, because q0 ∈ Q(v) for every initial v.
* (b) Every #-successor v of u_0 has z0 ∈ Q(v), so ρ(v) = r_{i,init_i} for some i, by colour_sub.
* (c) For c ∈ Σ, every c-successor of H(i,p) contains r_{i,δ_i(p,c)} (step), so it is H(i,δ_i(p,c)). Hence V'(#w) ⊆ {H(i, δ_i(init_i,w)) : i ≤ m}. Every vertex in it contains z0 or z* in its Q-set.
* (d) b_{i,p} ∈ Q(u) implies c'(u) ⊆ {ρ_{i,p}, γ} ∩ {col ρ(u)}, so u ∈ {H(i,p), u_X}. This is the hypothesis `hhost`.

### 2.2 NO ⇒ min > k

Assume |V(F')| = k. Call a non-final track (i,p) *open* if H(i,p) contains some z ∈ {z0, z*} in its Q-set **and** H(i,p) has a $-successor.

**Wildcard lemma** (Lean: `wildcard`). At most one track is open.

Proof. Let (i,p) be open, with z ∈ Q(H(i,p)).
1. If b_{i,p} ∈ Q(H(i,p)), then a $-successor v would satisfy β ∈ Q(v) and z$ ∈ Q(v) (step), so c'(v) ⊆ {γ} ∩ {acc} = ∅. That is impossible (`no_edge_of_conflict`). So b_{i,p} ∉ Q(H(i,p)).
2. By (d), every F-string ending in b_{i,p} reaches only u_X, and b_{i,p} ∈ Q(u_X).
3. σ_{i,p}t ∈ L(F) ⊆ L(F'), so u_X has a t-successor v (`edge_of_confined`), and r_{i,p} ∈ Q(v) by step.
4. If (i',p') ≠ (i,p) were also open, then by the same argument b_{i',p'} ∈ Q(u_X), so r_{i',p'} ∈ Q(v) as well. Two rigid states in one Q-set is a contradiction (`rigid_unique`). ∎

Now let w ∈ Γ* be a NO-witness of the *original* instance. By padding, pick w' ∈ {w, we} such that, for every i, δ_i(init_i, w') is non-final and (i, δ_i(init_i,w')) is not the unique open track (if one exists). The string #w'$ is in L(F) and hence in L(F'). So some vertex of V'(#w') has a $-successor. By (c) that vertex is H(i, q) with q = δ_i(init_i,w') and z ∈ Q(H(i,q)). Since q is non-final, (i,q) is open. This contradicts the choice of w'. Hence min(F) ≥ k+1. ∎

### 2.3 YES ⇒ min ≤ k

The family is:
* I = {q0};
* A = {r_acc, z$};
* X = {β} ∪ {all b_{i,p}};
* T_{i,p} = {r_{i,p}, z*} ∪ ({z0} if p = init_i) ∪ ({b_{i,p}} if p non-final).

It has exactly k members. Each is colour-consistent: ρ0, acc, γ and ρ_{i,p} respectively.

Saturated edges:
* I --#--> T_{i,init_i} for every i.
* I --ν_{i,p}--> T_{i,p}, I --σ_{i,p}--> T_{i,p} and X, I --ν_acc--> A, I --ν_β--> X.
* T_{i,p} --c--> T_{i,δ_i(p,c)} for c ∈ Σ.
* T_{i,p} --t--> T_{i,p} if p is non-final.
* T_{i,p} --$--> A if p is final. If p is non-final, T_{i,p}·$ = {z$, β} lies in no member, so there is no $-edge.
* X --$--> X.
* X·t contains the r's of all non-final tracks. If there are ≥ 2 non-final tracks this lies in no member; otherwise there is a harmless edge to the single T.

Survival on L(F):
* #w reaches {T_{i,δ_i(w)} : all i}, and #w$ survives iff some δ_i(w) is final, i.e. by universality.
* ν-strings follow their track.
* σ_{i,p}t survives via T_{i,p}, and σ_{i,p}$ survives via X.

Lemma S(ii) applies. The minimiser is vertex single-output. ∎

**Corollary.** fm(df→smo) under R1 is PSPACE-complete. It is PSPACE-hard even to decide min(F) ≤ |V(F)| − (3 + #non-final tracks), on instances where min(F) ≥ that bound always holds.

### 2.4 Evidence (own code, from scratch)

* `r1core.py` is an exact R1 minimiser.
  * It runs SAT (pysat/CaDiCaL) over families via Lemma S, with CEGAR: a candidate family is checked by an exact subset BFS on F × 2^𝒰, and any counterexample string s ∈ L(F) is added as an exact path-set encoding of V_N(s).
  * It is sound and complete: it terminates because there are finitely many families.
* Validation against two independent brute-force solvers:
  * `python3 validate.py 5 300` → `bad 0 dist (bruteforce_min, sat_min): {(1,1):214,(2,2):60,(3,3):21,(4,4):5}`. This compares against brute force over all families.
  * `python3 validate_raw.py 11 150` → `bad 0 dist (k, raw, lemmaS-sat): {(1,T,T):104,(2,T,T):134,(1,F,F):46,(2,F,F):16}`. This compares against brute force over **all raw nondeterministic filters** with ≤ 2 vertices (arbitrary edges, initial sets and colours), so it also checks Lemma S independently.
* Reduction checks with `red_smo.py SEED REPS pad MAXST` and `red_smo_hard.py SEED REPS`. Each line reports universality (by brute-force BFS), survival of the intended family, min ≤ k and min ≤ k−1.
  * `pad_s1.txt`: `{(F,F,F,F):18,(T,T,T,F):22}`
  * `pad_s2.txt`: `{(F,F,F,F):15,(T,T,T,F):25}`
  * `pad_s3.txt`: `{(T,T,T,F):23,(F,F,F,F):17}`
  * In total, 120/120 instances have min ≤ k ⇔ universal and min ≥ k.
  * `pad4_s6.txt` (`red_smo.py 6 25 pad 4`: m ≤ 3, up to 4 original states, k ≤ 15): 24/24 agree (stopped after 24 instances).
  * Targeted instances:
    * `hardyes_s7.txt` (`red_smo_hard.py 7 12 yes`: m = 2, 2+2 states, union universal but no single DFA universal) gives `{(T,T,T,F):12}`.
    * `hardno_s8.txt` and `hardno_s9.txt` (`red_smo_hard.py 8|9 6 no`: m = 2, shortest NO-witness of length 2) give `{(F,F,F,F):6}` each.
  * **Total: 168/168 padded instances satisfy min ≥ k and (min ≤ k ⇔ universal).**
  * The targeted runs use the solver with a sound symmetry-breaking constraint: members are sorted by their least element, with empty members last. Any family can be sorted this way, so no solution is lost. It was re-validated: `validate.py 6 200` gives bad 0, and `validate_raw.py 12 80` gives bad 0.
* `pad4_s5.txt` is an empty file: that run (`red_smo.py 5 25 pad 4`) was killed before printing anything. It is not hidden contrary evidence; it is simply not counted.
* **Independent re-checks by the round-2 refuters** (their code, which does not import `r1core.py`; directories `refute1/`, `refute2/`, `refute3/`):
  * `refute1/`:
    * `myred.py` rebuilds the construction from this text.
    * `rawsolve.py` is a CEGAR SAT solver directly over raw nondeterministic filters (no Lemma S). It agrees with `r1core.min_le` on random filters for k ≤ 5 (`xval.py 1 60`, `xval.py 7 40`: bad 0).
    * Padded runs `runred.py 211..214 40 pad 3`, `311/312 30 pad 4`, `runred_big.py 401..403 30 pad 5` (k ≤ 13), `runred_long.py 501 10 no 3` (NO-witness length ≥ 3) and `502 10 yes 0`: **330/330** agree (min > k−1 always, min ≤ k ⇔ universal).
  * `refute2/`:
    * `build.py` and `rawsolve.py` are a second independent builder and raw-filter solver, validated by brute force for k ≤ 2 (`val.py 101 200`, `val.py 102 200`: bad 0).
    * `red.py 11 40 pad 4`, `12 40 pad 5`, `17 15 pad 6` (k ≤ 15), plus targeted hard-YES and hard-NO runs: **165/165** agree.
  * `refute3/`:
    * `enum_check.py` enumerates all colour-consistent hostings of the non-rigid states into the k rigid-labelled vertices. By the pigeonhole of §2.1 this is exact for "min ≤ k".
    * `pad 1000 40 6`, `pad 5000 12 8`, `padbig 7000 16 8` (13 finished): **65/65** agree.
  * Grand total over all independent code: 168 (own) + 560 (refuters) padded instances, 0 disagreements.
* **Necessity of padding**: `python3 red_smo.py 4 60 nopad 3` (`nopad_s4.txt`) gives `{(F,F,T,F):27,(T,T,T,F):32,(F,F,F,F):1}`. So 27 of 28 NO instances wrongly have min ≤ k. `inspect1.py 58` prints the cheating family: the blocker b_{0,0} lives only in the joker {β, b_{0,0}}, so T_{0,0} = {r_{0,0}, z0, z*} is the open track. That is exactly the wildcard the lemma allows, and the padding removes it. The refuters reproduced this with their own code: `refute1/runred.py 102 30 nopad 3` gives 8 of 9 NO instances wrongly ≤ k; `refute2/red.py 16 30 nopad 4` gives 8 of 11; `refute3/enum_check.py nopad 1 40 4` gives 22 of 27.
* **Lean** (`lean/R1Core.lean`, on top of the repository formalisation `lean/Pfdm/Filter.lean`, with no `sorry`). It proves, for an arbitrary filter F' : `Pfdm.Filter V Y C` and an arbitrary deterministic partial specification under the R1 hypotheses `hinc` (L(F) ⊆ L(F')) and `hcol`:
  * `step`, `colour_sub`;
  * `no_edge_of_conflict` (blocking), `edge_of_confined` (forced survival);
  * `rigid_unique`, `rigid_confined` (budget pigeonhole: every rigid state has exactly one home);
  * **`wildcard`** (the lemma of §2.2).

  Command:
  `cd lean && lake env lean ../supplement/wafr22-smo-relaxed/lean/R1Core.lean`

  Output (`lean/lean_output.txt`): the four printed theorems depend only on [propext, Classical.choice, Quot.sound] (`edge_of_confined`: [propext, Quot.sound]).

  *Not formalised:* the concrete construction, the verification of the hypotheses `hhost`, `hbt`, ... for it (§2.1(d), done by hand above), the padding and Kozen.

### 2.5 Why the R2 proof (`semantics` Theorem P) breaks under R1, and what replaces it

Under R1 an undefined transition costs nothing. A vertex of F' can only die on a letter a if two of its residents have a-images with disjoint colours. A resident whose strings have no other home can never be such a "killer" (§2.4 of `semantics`). T1 solves this with three devices:
* **Blockers** b_{i,p}: non-rigid, with two possible homes. Their $-image clashes with z$.
* **A joker** u_X: it absorbs the blockers' $-continuations.
* **The letter t**: it forces blockers back into their track.

The residual freedom is a single "open" track (the wildcard lemma, tight by T1′). The padding then defeats it.

## 3. fm(df→sso) under R1: what is proved, and why it is still open

Known: NP-hard (`semantics` Prop. 10, colouring transfer; its minimiser is deterministic, hence SSO) and in PSPACE (ZS22b Lemma 7). The SSO property itself can be checked in P (pairs product).

**(B1) Coexistence observation** (Lean: `SSOBar.coexist`). Let F' be SSO, s a string, and u, v ∈ V'(s). For every x with paths u --x--> u' and v --x--> v', the vertices u' and v' carry the same single colour.
* Proof: u', v' ∈ V'(sx), so sx ∈ L(F'), and |C(F',sx)| = 1. ∎
* This is a direct restatement of SSO; I list it as an observation, not a barrier theorem.
* Consequence for simulators: suppose q ∈ Q(u) and q' ∈ Q(v) via strings s, s' with u, v **both in V'(s'') for a common string s''**, and suppose δ(q,x), δ(q',x) are **defined** and u, v have x-paths. Then c(δ(q,x)) ∩ c(δ(q',x)) ≠ ∅. (By `step` along the x-paths, δ(q,x) ∈ Q(u') and δ(q',x) ∈ Q(v'). By `colour_sub`, c'(u') ⊆ c(δ(q,x)) and c'(v') ⊆ c(δ(q',x)). And c'(u') = c'(v') is a single colour, by B1 applied to s''.)
* Informally: nondeterminism in an SSO simulator can separate co-reached runs only by which strings die, not by colours.

**(B2) Exact-budget collapse** (Lean core: `SSOBar.reach_subsingleton_of_disjoint`, `SSOBar.succ_unique_of_disjoint`). Suppose F has exactly k reached states with pairwise disjoint colour sets, and F' is an SSO R1 simulator with **exactly k** vertices. Then:
* every reached set V'(s) has at most one element;
* every reachable vertex has at most one a-successor for each a.

Hence the reachable part of F' (which contains a unique initial vertex, since ε ∈ L(F)) is a deterministic simulator with ≤ k vertices. So min_sso(F) ≤ k ⇔ min_det(F) ≤ k. For a deterministic F' the R1 check is in P, so this question is in NP.
* Proof: by the pigeonhole of §2.1, distinct vertices of F' carry colour sets of distinct rigid states, which are pairwise disjoint. The Lean lemmas then give |V'(s)| ≤ 1 and unique successors from reachable vertices. ∎
* Scope (corrected in round 2): B2 applies **only when the budget equals the number of pairwise colour-disjoint reached states**. It covers the budgets of Theorem P of `semantics` (k = 1 + Σ|S_i|) and of T1 (k = 3 + Σ|S_i|). So for the instances of T1 and Theorem P, the sso question at the stated budget is the deterministic question, which is in NP. It says **nothing** about reductions whose budget exceeds the rigid count (slack from same-colour non-rigid states). An earlier version claimed that "every rigid-counting reduction" fails; that was an overgeneralisation and is withdrawn.
* Computational confirmation (refuter, `refute2/b2test.py 44 10 4 hardyes`, using an independent SSO-restricted and det-restricted raw solver): on 10 T1 instances that are union-universal with no single DFA universal, (smo ≤ k, sso ≤ k, det ≤ k) = (T, F, F) every time. So T1's YES instances are not YES for sso at the same budget, and T1 does not transfer to sso.

**What a proof would need.** A PSPACE-hardness proof for sso must:
* realise "∃ track" by co-reached vertices of *one* colour, distinguished only by death patterns (B1);
* obtain its lower bound from extended-fooling / complementary-liveness arguments, as in the grid G_n of `semantics` Prop. G, not from rigid colours (B2).

I tried two such designs:
* uniform-colour tracks with per-DFA probe letters;
* blockers and joker with all of them in one colour class.

In both, tracks of *different* DFAs cannot be kept apart: they are co-reached, so no conflicting common future may exist, and cross-DFA merging can create budget slack. I did not close this gap.

An NP upper bound via "WLOG the simulator is unambiguous" is not available. Here "unambiguous on L(F)" means |V'(s)| ≤ 1 for s ∈ L(F), which essentially means deterministic on L(F). The grid G_n of `semantics` Prop. G has SSO simulators with ambiguity 2 and O(n) states, while every simulator unambiguous on L(G_n) needs ≥ n² states: a unique vertex per cell string must keep both its t_1- and t_2-edges, and so it hosts one cell. This is only a restatement of the known SSO/det gap of Prop. G, not a new result.

**Status: fm(df→sso) under R1 is NP-hard and in PSPACE. The exact complexity is open.** My conjecture is PSPACE-complete via grid-type gadgets, but I have no evidence beyond the analogy.

## 4. Literature check

* arXiv full-text search for "combinatorial filters" (export.arxiv.org API, Dec 2026) returns 2002.07153, 2107.07111, 2011.03471, 2209.04567, 2309.06664, 2204.00184 (ZS22b itself), 1703.00812 and 1807.08856. None revisits fm(df→smo) or fm(df→sso), or either reading.
* Semantic Scholar's citation endpoint for arXiv:2204.00184 returned HTTP 429 on my 4 attempts (`s2cit.json`). A refuter's retry succeeded (`refute3/s2cit.json`): exactly 2 citing papers, "A general class of combinatorial filters that can be minimized efficiently" (2022, arXiv 2209.04567) and "A fixed-parameter tractable algorithm for combinatorial filter reduction" (2023, arXiv 2309.06664). Both are by Zhang–Shell and both concern deterministic filter minimisation. Neither revisits the nondeterministic-output problems.
* Background:
  * Kozen 1977 (intersection non-emptiness);
  * Jiang–Ravikumar 1993 (DFA→NFA minimisation PSPACE-complete, under existential acceptance and an exact language). Their result does not transfer: R1 allows language extension, and union-semantics compatibility constrains *all* runs;
  * Björklund–Martens (NP-hardness for restricted-ambiguity NFA minimisation), relevant only to the sso discussion and cited from memory.

To my knowledge (arXiv search plus the complete S2 citation list), no prior source proves T1.

## 5. Hostile re-read

1. **Multi-output input.** F has multi-output vertices (z0, z*, b_{i,p}) as don't-cares. ZS22b's df class allows this (their F_inp is multi-output). I did not obtain a vertex-single-output hard family.
2. **Alphabet and colours.** The alphabet and the number of colours are polynomial, not constant. No reduction to 2 observations or 2 colours was attempted.
3. **Union semantics** is essential (colour_sub). Under intersection semantics the argument would need redoing.
4. **NO direction, every step.** Each step of §2.2 uses only `colour_sub`, `step`, `edge_of_confined`, `no_edge_of_conflict`, the budget pigeonhole and the host fact (d). All of these except (d) are Lean-checked in generality. (d) is a two-line colour computation. I re-checked the padding choice of w': at most one open track, and for each i the two candidate end states differ.
5. **YES direction** rests on Lemma S(ii). The explicit family was checked to survive on every universal instance in all runs (column `intended_survives`), independently of the SAT search.
6. **Solver trust.** `min_le` was validated against two brute-force solvers. One of them uses no Lemma S at all and quantifies over raw nondeterministic filters, but only up to 2 vertices. The refuters' raw-filter CEGAR solver closes this up to k = 5, and their three independent pipelines agree on 560 more reduction instances. The instances are still small (≤ 24 filter states, k ≤ 15): evidence, not proof.
7. **The sso half is not settled.** I am reporting that plainly rather than as a near-result.
8. **Non-formalised steps of the NO direction.** These are exactly two: the host fact (d) (a two-line colour computation on the concrete F), and the padding choice of w'. Everything else is an instance of the Lean lemmas.

## 6. Files

`r1core.py` (solver), `validate.py`, `validate_raw.py`, `red_smo.py`, `red_smo_hard.py`, `inspect1.py`, outputs `pad_s{1,2,3}.txt`, `pad4_s6.txt`, `nopad_s4.txt`, `hardyes_s7.txt`, `hardno_s{8,9}.txt`, `lean/R1Core.lean`, `lean/lean_output.txt`, `lean/SSOBarrier.lean`, `lean/sso_output.txt`, (the raw arXiv response `arx_cf.xml` and the failed `s2cit.json` are not kept), the refuters' `refute1/`, `refute2/`, `refute3/` (independent code and outputs).

Lean command for the SSO file (same toolchain as above): `lake env lean ../supplement/wafr22-smo-relaxed/lean/SSOBarrier.lean` in the formal dir. Output: `coexist` depends on [propext, Quot.sound]; the other two on [propext, Classical.choice, Quot.sound]. There is no `sorry`.
