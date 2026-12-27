# Unambiguous automata: an independent second proof of NEXP-hardness

> **Supports:** theory paper Thm 8.1 (second proof), Lemmas 8.3–8.4, Thm 8.5; checks of Thm 6.2.
>
> **Read the paper first;** this is the working report behind it, written during the research rounds
> (see [`docs/PROCESS.md`](../../docs/PROCESS.md)). The `refute*/` subfolders hold the checking agents' reports.
>
> **Internal labels used below:** Lemma U.0 = Lemma 8.3; Lemma S.1 = Lemma 8.4; Theorem S.3′ = Thm 8.5; `sso-hard` Thm 6.1 = the SSO reduction of [`../sso-nexp-hardness/`](../sso-nexp-hardness/); `sso-upper` = [`../subcube-hit/`](../subcube-hit/).
>
> **Quick check** (from the repository root): `(cd supplement/ufa-hardness-second-proof && python3 -B test_bin2.py 101 25)`
>
> `pfdm.tex` is the project's earlier report, which is not included; its labels map to the theory paper as in [`../INDEX.md`](../INDEX.md#labels-of-the-earlier-report-pfdmtex).

*Original title of the working report:* Track ufa-indep (round 2, after refutation): an independent re-derivation of sso-hard Thm 6.1 and §U (UFA hardness), and a second proof of UFA hardness through the sso-upper route

All files are under `supplement/ufa-hardness-second-proof`. All code was written independently, from the *text* of `supplement/sso-nexp-hardness/README.md`, `supplement/subcube-hit/README.md` and
the earlier report `pfdm.tex` (not included in this repository). The round-1 version of this file, `FINAL_round1.md`, is not kept in this folder; superseded, see docs/PROCESS.md. New round-2 code and logs are
`sepexact.py`, `sep_gap.py`, `test_n1sep.py`, `test_bin2.py`, `test_Fno.py`, `lean/SubcubeHelly.lean` and `logs2/`.
The refuters' code is in `refute1/`, `refute2/` and `refute3/`; it is cited only where marked.

## What changed after refutation

| Refuter point | Action |
|---|---|
| **Broken (non-fatal):** "m=1, all 7 families: min_sep = hT+1" was false. My own log shows min_sep = 16 = hT+2 for the two h=2 families. | **Fixed and strengthened.** I proved the lower bound **min_sep ≥ h(T+1)** (Thm S.3′, §3; the Helly step is Lean-checked). The exact minimum, computed on 119 families (m ≤ 4, h ≤ 6), is **min_sep = h(T+1) every time**. This includes 7 families whose largest pairwise-disjoint subfamily is smaller than h; there the bound is certified by a genuine UNSAT, not by a pinned clique. The m = 2 runs that I killed in round 1 now finish in under a second. |
| The alphabet is m + 2n′ + O(1), not m + n′ + O(1). | Fixed: {0,1,*,#,K} ∪ {q_i}_{i≤m} ∪ {κ_e}_{e≤n′} ∪ {ρ_j}_{j≤n′}, so m + 2n′ + 6 letters. |
| "NFA presentations are generally ambiguous" generalised from a sample chosen to share patterns. "DFA presentation is essential" was too strong. | Reworded (§3, end). The ambiguity I observed comes from union branches that share a pattern. Determinism is sufficient for *this* construction. Nothing is claimed about whether NFA-presented SUBCUBE-HIT can be embedded unambiguously in some other way. |
| The route-2 evidence is weaker than "proved" suggests: the threshold was checked only at m = 1, and never on genuine N1 instances. | The threshold is now checked on 119 random families (above). On genuine N1 tiling families (m = 14) the exact min_sep computation **did not finish**: about 1 GB of memory and over 10 min for the first instance, after which I killed it. This is reported as not done. Route 2 is now described as "proved by hand, conditional on sso-upper N1 + Lemma N.2; unambiguity checked on N1 instances; threshold checked on random families only". |
| "Slightly stronger form (one final state each)" is cosmetic. | Dropped. |
| The dichotomy is a succinctness phenomenon (unary k ⇒ NP for every NFA presentation). Cite the succinct/OBDD literature. MPR 2017 is unresolved. | Added (§2, Theorem 5 remark; §5). MPR 2017 is still unread, so priority is **unresolved**. |
| No NO-instances at ℓ = 4 for Thm 6.1. | Added 12 NO instances at ℓ = 4 (9 at T=2, 3 at T=3); all agree. |
| thm:B was checked only on ≤ 6-vertex filters with min ≤ 4. | 110 more filters with 7–16 vertices and min(G) up to 5. In each, UNSAT at (\|Y\|+1)min(G) and SAT at (\|Y\|+1)min(G)+1, by the lemma-free APTA encoding. |
| Most "UNSAT@k−1" certificates for Thm 6.1 are explicit cliques, not SAT searches. | Stated in §4. |

## 0. Verdict

| Item | Verdict |
|---|---|
| sso-hard Prop 3.1 (Exp-Tiling → HCT, Gray code) | **Correct.** Re-derived. Code checks: the decoder agrees with the Gray code for n ≤ 5; tiling ⇔ HCT on 300 + 200 random instances. |
| sso-hard Lemmas 5.1–5.4, **Theorem 6.1** | **Correct; no error found.** Re-derived lemma by lemma (§1). Own builder: 283 + 15 random HCT instances (ℓ ≤ 4, T ≤ 3, k ≤ 155; 82 NO, of which 17 at ℓ = 4 (12 new)) and 42 end-to-end tiling instances, 0 failures. The lemma-free APTA check covers k ≤ 59 only. |
| sso-hard §U (**Theorem 4**), Lemma U.0, U.1, F^P, Bin′ | **Correct; no error found.** U.0 is in Lean. Its multi-initial-vertex generalisation is a trivial remark, not a contribution. The pipeline was checked on 78 instances. **Over {a,b} the result rests on pfdm.tex thm:B**, which is hand-proved and SAT-checked on 170 small filters but not machine-checked. |
| Theorem 5 (DFA side in NP / UFA side NEXP-complete) | Correct as stated. It is a *succinctness* dichotomy: hardness needs k in binary. With k in unary the problem is NP-complete for every NFA presentation (§2). |
| **Second proof of UFA hardness via sso-upper** (Thm S.4) | **Proved by hand**, conditional on sso-upper N1 and Lemma N.2 (re-read and spot-checked, not fully re-derived). It is independent of Thm 6.1/HCT over polynomial alphabets. Unambiguity (Lemma S.1) was checked on random and genuine N1 families, and independently by two refuters. The threshold uses the new bound min_sep ∈ [h(T+1), hT+P_max+2]; the exact value h(T+1) was found on 119 random families, but on **no** genuine N1 instance. |

## 1. Re-derivation of sso-hard Theorem 6.1 (independent proofs)

Notation as in sso-hard §4. I write V(s) for the reached set and W_q for the cover sets of a simulator. Lemmas 2.1–2.3
are the cover characterisation. I re-proved them (the proofs in sso-hard §2 are correct), and they are also in
sso-hard's Lean file.

**Lemma 5.1 (reached sets).** I proved it by induction on the length of s. Main points:
- A bit a from M_p adds exactly m_{j+1,a,j+1} (only t_j spawns it) and shifts every m_{i,·,j} to depth j+1. So
  V(pa) = M_{pa}, and at depth ℓ, V(g) = E_g.
- Flip f_k sends m_{i,a,ℓ} to m′_{i,a⊕[i=k]} and q to q′, so V(gf_k) = E′_{g⊕e_k}.
- Primed vertices have only σ_i and μ edges, so a second flip or a bit crashes.
- D_t from t₀ gives {s^D_0, p_{t,r₀,0}}. The carrier tracks the A-state, so V(D_t g) = D_{g,t} with τ_{t,r(g)}.
- The only flip-capable vertex there is τ, so V(D_t g f_k) = {τ′_{t,r(g),k}}. Its only edges are ζ_{t,r} → X₀ for
  Forb tuples.
- Junk, u and the ω-symbols are immediate. Every test symbol leads to a set of sinks, and I checked that this set is
  always a single sink: e.g. ξ from D_{g,t} meets one τ only; κ from E_g gives K₁ only.

This gives SSO (Cor. 5.2). My code computes all reached sets (`filt.reached`) and confirms SSO on every instance.

**Lemma 5.3 (rigid clique, |K| = k).**
- Count: T(2^{ℓ+1}−1) + T(2^ℓ−1) + 1 + (2T+10) = 3T·2^ℓ + 11.
- Conflicts between distinct members:
  - different colours: ε;
  - same kind, same depth, different prefixes: σ_i at a differing position (o₀ against o₁);
  - same depth, different kind: μ. Main → M_main, junk ι → M_{J,ι}, D-trie t → M_{D,t} (this also separates
    D_t p from D_{t′} p), u → M_U.

  The D-strings in K have length ≤ ℓ−1, where every carrier still has its μ edge. My code computes the conflict
  relation by backward closure of the colour-difference relation, independently of the text, and verifies that all
  C(k,2) pairs of K conflict, on every instance.

**Lemma 5.4.**
- (a) Let W_q ⊇ E_g or E′_g, and q = δ(κ) with W_q ⊇ V(κ). Colour d_ℓ leaves the candidates E_{g″}, J_{ι,g″} and u.
  These are excluded as follows: g″ ≠ g by σ_i (m or m′ against m), junk by μ, u by μ.
- (b) D_{g,t} against E_{g″} or J_{ι,g″} with g″ ≠ g: σ_i (m^D against m or m^J). Against u: σ₁ (S_u against o).
- (c) ξ_t sends τ_{t,·} to Z₁ and τ_{t′,·} to Z₀.

**Theorem 6.1 (⇒).** The T strings D_t g are pairwise conflicting by (c), and they map into the T states
{Q_g, J_{1,g}, …, J_{T−1,g}} by (b). So there is a bijection, and a unique t(g) has δ(D_{t(g)} g) = Q_g.
- κ separates q from τ_{t,r} when (t,r) ∈ Bad, so (t(g), r(g)) ∉ Bad.
- Both q and τ_{t(g),r(g)} have f_{k′} edges. By Lemma 2.1(b) the successor state contains E′_{g⊕e_{k′}}
  ∪ {τ′_{t(g),r(g),k′}}, and by (a) this state is Q_{g⊕e_{k′}}, which also contains τ_{t(g′),r(g′)}.
- ζ_{t(g′),r(g′)} then gives X₁ against X₀ exactly when (t(g′), r(g′), t(g), r(g), k′) ∈ Forb.
- Quantifying over all (g, k′) covers every ordered HCT constraint, because (g⊕e_{k′})⊕e_{k′} = g.

**Theorem 6.1 (⇐).** I re-checked every row of the host table, including the rows the table glosses:
- W_g under μ: only q and q′ have μ (s^D_ℓ has none, depth-ℓ carriers do not exist), so the image is {M_main}.
- W_g under κ: only K₁, because t(g) is not Bad. A junk leaf may give K₀; that is a single sink, so it is fine.
- W_g under f_k: the image is E′_{g⊕e_k} ∪ {τ′_{t(g),r(g),k}}. This is ⊆ W_{g⊕e_k}, since W_{g⊕e_k} contains the
  tags τ′_{t((g⊕e_k)⊕e_k), …, k} = τ′_{t(g),r(g),k}.
- W_g under ζ_{t(g),r(g)}: X₁ from τ, and X₀ from some tag τ′_{t(g⊕e_k),r(g⊕e_k),k} iff
  (t(g), r(g), t(g⊕e_k), r(g⊕e_k), k) ∈ Forb, which a solution excludes.
- Junk leaves under f_k go into U (all tags).
- D-prefix bits at depth ℓ−1 go to W_g or to the junk leaf π_g^{-1}(t).

The member count equals |K| = k. **No gap found.**

**Prop 3.1.** Bit k of G(i) ⊕ G(i+1) is at MSB position n − τ(i), where τ(i) is the number of trailing ones of i.
The DFA decodes i_p = i_{p−1} ⊕ G_p MSB first and keeps the current run of ones. β_a(g) = k means g ⊕ e_k is the
next row, and β_a(g⊕e_k) = k means it is the previous row. Both cannot hold at once, since G(i+2) ≠ G(i).
Implemented in `tiling.py` with my own decoder state (pos, decoded bit, run length, β_a, zero flags).

## 2. Re-derivation of §U (Theorem 4)

**Lemma U.0 (generalised; Lean).** Let an NFA be *locally injective on reached sets*: for every word s, letter y and
vertex w, at most one v ∈ V(s) has v −y→ w. Then for every s and w there is at most one run on s ending in w. This
holds **for any set of initial vertices**: the base case is the one-vertex run. If furthermore |V(s) ∩ P| ≤ 1 for
all s, then the NFA with any final set Fin ⊆ P is unambiguous.

File `lean/UnambLemma.lean` contains `run_unique_of_locInj` and `unambiguous_of_spine`. The output in
`lean/lean_output.txt` shows they depend on `[propext, Classical.choice]` only. There is no sorry. Command:
```
cd lean
lake env lean \
  ../supplement/ufa-hardness-second-proof/lean/UnambLemma.lean
```

**Lemma U.1 (F is locally injective; spine P meets every reached set exactly once).** I re-derived the
multi-source (symbol, target) list. My additions to the text's list are:
- (a, m_{j+1,a,j+1}) has the single source t_j, since m_{j+1,·,j} does not exist;
- (ξ_{t′}, Z₀/Z₁) has sources τ_{·,·}, at most one per reached set;
- (f_k, τ′_{t,r,k}) has the single source τ_{t,r}.

The list is complete. The code checks local injectivity *exhaustively* over all reached sets, not only the listed
pairs.

**F^P.** V(s !_κ) = post(V(s) ∩ P, !_κ). This is the same singleton as in F², because V(s) is monochromatic and
meets P. So the reached sets are literally equal, hence the specifications are equal, and min(F^P) = min(F²) =
min(F) + 1.

**Bin′ (spine-restricted Bin).** Generic statement, which I proved: if G is locally injective and P meets every
non-empty reached set of G exactly once, then Bin′_P(G) has the same reached sets as Bin(G), is locally injective,
and P^B meets each of its reached sets exactly once.
- *Reached sets.* By lem:bin-reach(b), every set reached by Bin(G) is {[v,ι,j] : v ∈ S} for a reached set S of G,
  or {X}, or {X′}. The a-edge to X is used only from phase m−1, and S contains a spine vertex. So the induction
  goes through.
- *Local injectivity.*
  - (b, [w,0,0]): the sources in {[v,ι,j] : v ∈ S} are the v ∈ S with v −y_j→ w, so at most one.
  - (a, X): the sources are spine copies at phase m−1, so at most one.
  - All other edges have a single source.

So Theorem 4 holds as stated. Final sets P^B ∩ c^{-1}(j) give L(A_j) = {w : V(w) ≠ ∅ has colour j}, because the
unique spine vertex carries the set's colour.

**Theorem 5.**
- (a) Completing a DFA side gives a separator with n+1 states. So either the answer is trivially YES or k ≤ n, and
  then one guesses a DFA and checks it with two product-emptiness tests.
- (b) is Theorem 4.

NP ≠ NEXP holds by the nondeterministic time hierarchy. Correct. As the synthesis says, (a) is easy; the content
is (b).

**Remark (what Theorem 5 is and is not).** Following refuter 3, this is a *succinctness* dichotomy:
- If k is given in unary, or is polynomially bounded, the problem is in NP for *every* NFA presentation. Guess a
  k-state DFA D and check L(A₁) ⊆ L(D) and L(A₀) ∩ L(D) = ∅ with two product constructions.
- It is NP-hard already for explicit finite samples (Gold 1978).

So the UFA half of Theorem 5 really says this: unambiguous presentations can force exponentially large minimal
separators, and a succinct version of Gold's theorem then holds at that scale. The DFA side is in NP only because a
DFA presentation always gives a separator with n+1 states. I withdraw the round-1/synthesis slogan "ambiguity-free
nondeterminism already costs an exponential" as a conceptual claim. The precise statement is Theorem 5 itself.

## 3. A second proof of UFA hardness through the sso-upper route

**Construction.** Let N be a *layered DFA* over {0,1,*} that accepts a family 𝓕 ⊆ {0,1,*}^m. F_N is the filter of
sso-upper §3 (re-implemented in `upper.py`). Its alphabet is {0,1,*,#,K} ∪ {q_i : i ≤ m} ∪ {κ_e : e ≤ n′} ∪
{ρ_j : 1 ≤ j ≤ n′}, so it has m + 2n′ + 6 letters. Its vertices are o₀, o₁, the clock clk_t (t ≤ m), the DFA
copies z_q, the tokens tok(q,i,a), and λ_e, lit(e,i,b), reg(e,j,c) for e ≤ n′. The edges are:
- the clock: clk_t −{0,1,*}→ clk_{t+1}, clk_t −K→ o₁ and clk_m −#→ λ₀;
- z_q −s→ z_{δ(q,s)}, with a spawned token z_q −a→ tok(δ(q,a), level, a) for a ∈ {0,1};
- tokens follow N, and final tokens go tok(q_f,i,a) −#→ lit(0,i,a);
- lit(e,i,b) −{0,1}→ lit(e+1,i,b) and lit(e,i,b) −q_i→ o_b;
- λ_e −c→ λ_{e+1} together with reg(e+1,e+1,c); reg propagates;
- reg(e,j,c) −ρ_j→ o_c, λ_e −K→ o₀, and λ_e −κ_{e′}→ o₁ if e′ = e, o₀ otherwise.

The separation instance is A₁ = (F_N, {o₁}) and A₀ = (F_N, {o₀}). Write T = 2^{n′+1} − 1 for the number of strings
v ∈ {0,1}^{≤n′}, and h = h(𝓕) for the hitting number.

**Lemma S.1.** If N is deterministic, F_N is locally injective on reached sets. That is, for every word s, letter y
and vertex w, at most one v ∈ V(s) has v −y→ w.

*Proof.* A prefix cell V(w) has the form
{clk_{|w|}} ∪ {z_{δ(w)}} ∪ {tok(δ(w), i, w_i) : w_i ∈ {0,1}}. All tokens in a cell carry the same DFA state δ(w).
It contains at most one z-vertex, since N is deterministic, and at most one token with each label (i,a). The
possible collisions are:
- (c, z_{q″}): the sources are the z_q with δ(q,c) = q″, at most one per cell.
- (c, tok(q″,i,a)):
  - if level(q″) = i, the source must be a spawn from a z-vertex, at most one;
  - if level(q″) > i, the source is the token with label (i,a), at most one.
- (#, lit(0,i,a)): the source is the final token labelled (i,a), at most one.
- (q_i, o_b): the sources are lit(e,i,b), and a trie cell holds one e and at most one literal per i.
- (ρ_j, o_c): the source is reg(e,j,c), one per cell.
- (K, o₁): the clock, one per cell. (K or κ, o₀/o₁): λ_e, one per cell.

All remaining edges have a single source. ∎

**Corollary S.2.** A₁ and A₀ are acyclic, disjoint UFAs on one shared graph.
- By Lean U.0 with P = Fin = {o_j}: a reached set never contains both o₀ and o₁, because F_N is SSO.
- The variant `build_FN_single` merges clk_t and z_q into c_{t,q}, using a completed DFA. It has a single initial
  vertex and the same specification (checked on 50 families) and is still locally injective.

**Theorem S.3′ (separation bound, strengthened).** h(T+1) ≤ min_sep ≤ hT + P_max + 2, where min_sep is the
minimum number of states of a complete DFA D with L(A₁) ⊆ L(D) and L(D) ∩ L(A₀) = ∅.

*Proof of the lower bound.* Call u and u′ *in conflict* if some s has us ∈ L(A₁) and u′s ∈ L(A₀), or the other way
round. Conflicting words must be in different states of D. Consider the words p (a pattern p ∈ 𝓕 written as a string
over {0,1,*}) and p#v with v ∈ {0,1}^{≤n′}. Since δ(p) is final:
- V(p) ∋ clk_m;
- V(p#v) = {λ_{|v|}} ∪ {reg(|v|,j,v_j)}_j ∪ {lit(|v|,i,p_i) : p_i ≠ *}.

The conflicts are:
1. p against p′#v′: the suffix K gives o₁ against o₀.
2. p#v against p′#v′ with |v| ≠ |v′|: κ_{|v|}. With |v| = |v′| and v_j ≠ v′_j: ρ_j.
3. p#v against p′#v (same v) with p_i, p′_i ∈ {0,1} and p_i ≠ p′_i: q_i.
4. p against p′ with p_i ≠ p′_i fixed: #q_i.

Fix v. By (3), the map p ↦ D(p#v) has classes of pairwise-intersecting subcubes. By the Helly property for
subcubes, each class has a common point, so the classes give a hitting set and there are at least h of them (Lean:
`hitting_le_classes`). By (2), the state sets used for different v are disjoint. That gives at least hT states.
By (4) and the same argument, the prefixes p use at least h further states, and by (1) these are disjoint from the
hT trie states. So min_sep ≥ h(T+1). ∎

Lean check of the Helly/counting step (`subcube_helly`, `hitting_le_classes`; axioms propext, Classical.choice,
Quot.sound; no sorry; output in `lean/helly_output.txt`):
```
cd lean
lake env lean \
  ../supplement/ufa-hardness-second-proof/lean/SubcubeHelly.lean
```

*Upper bound.* This is sso-upper's, re-checked in round 1: min_sep ≤ min(F_N) ≤ (#prefix cells) + hT + 2.

The round-1 lower bound hT+1 was correct but weak, and my round-1 table misreported the computed value (see "What
changed"). **Observation:** min_sep = h(T+1) exactly on all 119 families computed (§4). I do not claim this in
general, because the upper bound in general carries the prefix term.

**Threshold.** Suppose T > P_max + 1, as in sso-upper, where n′ = O(m).
- If h ≤ K, then min_sep ≤ KT + P_max + 2.
- If h ≥ K+1, then min_sep ≥ (K+1)(T+1) > KT + P_max + 2.

Combined with sso-upper **N1** (SUBCUBE-HIT is NEXP-hard for families given by a poly-size layered DFA, Lemma N.2):

**Theorem S.4.** DISJOINT-SEP is NEXP-hard for two acyclic UFAs that share one transition graph with one initial
state, each with one final vertex, over an alphabet of m + 2n′ + 6 letters.

*Binary alphabet.* Let G = C(ii)(F_N): all old vertices get colour 0, new sinks O₁, O₀ are added, and o_j −$→ O_j.
Then min(G) = min_sep + 1. G is locally injective, and the spine {clk_t, λ_e, o₀, o₁, O₀, O₁} meets each cell
exactly once. Bin′ then gives UFAs over {a,b} exactly as in §2, with min = (|Y_G|+1)(min_sep+1)+1, **via thm:B**.

**Independence, stated precisely.**
- Over polynomial alphabets, route 2 uses Exp-Tiling, sso-upper N1 + Lemma N.2 (which I re-read and spot-checked
  but did not fully re-derive), Theorem S.3′ and Lemma S.1 (both by hand), Lean U.0 and the Lean Helly lemma.
- It does **not** use sso-hard Thm 6.1, HCT, or Bin.
- Over {a,b}, both routes go through thm:B and the Bin′ spine lemma, so there is no independent binary proof.
- Route 2 is **less** well checked on real instances than route 1. The threshold was never computed on a genuine
  N1 family (§4).

**NFA presentations.** If N is a union of DFAs whose branches share a pattern, two token chains reach the same
literal, and F_N is ambiguous. I observed this in 23/25, 5/7 and 28/30 *pattern-sharing* random unions. Refuter 1
found that unions with disjoint branches are often unambiguous. So determinism is a sufficient condition for this
construction. Nothing is claimed about whether NFA-presented SUBCUBE-HIT, which is a different problem in
sso-upper's landscape, admits some other unambiguous embedding.

## 4. Computational evidence

Commands are run with cwd = this folder. Round-1 logs are in `logs/`, round-2 logs in `logs2/`. All code is my own
unless it is marked as refuter code.

| Check | Command | Result |
|---|---|---|
| Thm 6.1 on random HCT instances. Per instance: SSO, spine, local injectivity, (F,P) unambiguous, K pairwise conflicting, cover-SAT@k ≡ HCT; APTA@k−1 UNSAT and APTA@k ≡ HCT. | `python3 test_F.py l T 4 N seed cover,apta,k1` for (l,T) ∈ {1,2,3}×{1,2,3} | 250 instances, 0 FAIL |
| Same, cover encoding only, larger | `test_F.py 3 3 4 15 800 cover`, `4 2 4 12 900 cover`, `4 3 4 6 950 cover` | 33/33 OK (k up to 155) |
| **New:** NO-biased at ℓ = 4 | `python3 test_Fno.py 4 2 4 10 1901 cover`, `test_Fno.py 4 3 4 5 1902 cover` | 15/15 OK: 9 NO and 1 YES at T=2 (k=107); 3 NO and 2 YES at T=3 (k=155) |
| Totals for Thm 6.1 | — | 298 instances (216 YES / 82 NO). The APTA (lemma-free) checks reach k ≤ 59 only (ℓ ≤ 3). Most "UNSAT@k−1" certificates are an explicit k-clique of tree-inconsistent nodes: a valid certificate, but not a SAT search. 25 needed a real SAT proof of UNSAT@k−1, and 28 NO instances a real proof of UNSAT@k. Above k = 59 the checks depend on the cover lemmas (Lean-checked in sso-hard) and on K-pinning. |
| Exp-Tiling → HCT | `python3 tiling.py 1 300 1 4`, `tiling.py 2 200 2 3` | decoder = Gray code for n ≤ 5; 300/300 and 200/200 agree |
| End to end, tiling → F | `test_e2e.py 11 30 1 3 apta`, `test_e2e.py 12 12 2 2 cover` | 30/30 and 12/12 |
| Mutation tests (do the checks have power?) | `python3 mutate.py` | dropping D4: 8/60 disagree; dropping the κ-gadget: 6/60; dropping the junk tries: 48/60 |
| §U pipeline | `python3 test_unamb.py l T 4 N seed domin` | 78/78 OK |
| thm:B, round 1 | `python3 test_bin.py 7 60` | 60/60 (≤ 6 vertices, min(G) ≤ 4) |
| **thm:B, new** | `python3 test_bin2.py 101 25`, `test_bin2.py 102 25`, `test_bin2.py 103 30 12 16 3`, `test_bin2.py 104 30 12 16 4` | 110/110: UNSAT at (\|Y\|+1)·min(G) and SAT at (\|Y\|+1)·min(G)+1. Filters have 7–16 vertices, \|Y\| ≤ 3 and min(G) ∈ {1..5}, with 5 instances at min(G) = 5 (e.g. Bin minimum 16 for \|Y\| = 2). Both minima use the lemma-free APTA encoding. Refuter 2 independently checked 74 more (`refute2/test4*.py`). |
| Route 2, m = 1, all 7 families (round 1) | `python3 test_upper.py 1 2 0 31 bin,min,all` | **min_sep = h(T+1)**: 8 for h = 1 and 16 for h = 2. (Round 1 wrongly reported hT+1.) Unambiguity holds for A₀, A₁ and the binary Bin′(C(ii)). |
| **Route 2, exact min_sep (new)** | `python3 sepexact.py 2 1 30 41`, `sepexact.py 2 2 20 42`, `sepexact.py 3 1 15 43`, `sepexact.py 3 1 25 51 14`, `sepexact.py 4 1 15 52 12` | 105/105 have min_sep = h(T+1) (h ≤ 6, up to 74 cells). The proved clique of size \|D\|(T+1) is pinned. Its pairwise conflict is re-verified by code, and UNSAT at the clique size is a real SAT search (the cover needs one extra member for ε). |
| **Route 2, cases with \|D\| < h (new)** | `python3 sep_gap.py 3 1 12 61`, `sep_gap.py 4 1 8 62` (both cut at 400 s) | 7/7 have min_sep = h(T+1) = 12 with \|D\| = 2 < h = 3. The S.3′ bound is not implied by the pinned clique here, so the SAT search certifies it (49–226 s each). The n′ = 2 variant (`sep_gap.py 3 2 6 63`) finished no instance within 400 s. |
| Route 2, random families (round 1) | `test_upper.py 1 2 25 21 bin,min`; `test_upper.py 2 3 30 23 bin` | 25/25, 30/30 OK |
| Route 2 on genuine N1 tiling families | `test_n1.py 9 40 1 4 1 h`; `test_n1.py 6 20 1 4 1 hu`; `test_n1.py 8 6 2 2 1 hu`; `test_n1.py 5 2 1 2 1 hub` | h ≥ K and (h = K ⇔ tiling) on 68; A₀, A₁ unambiguous on 28; binary Bin′ unambiguous on 2 (≈ 4·10⁵ vertices) |
| **Exact min_sep on a genuine N1 family (new; FAILED to finish)** | `python3 test_n1sep.py 8 4 1 2 1` | m = 14, K = 8, n′ = 1, 328+ cells, 6.5·10³ vertices. The cover encoding at k ≈ 33 used about 1 GB and did not finish within the 600 s budget on a shared machine. **No min_sep value was obtained on any genuine N1 instance.** |
| Single-initial-vertex variant | `test_single.py 2 2 30 3`, `test_single.py 3 2 20 4` | 50/50 |

**Encodings (`sat.py`, `sepexact.py`).**
- **APTA** uses no filter lemma. Its symmetry breaking pins a clique of tree-inconsistent nodes.
- **Cover** is the closed monochromatic cover encoding, based on sso-hard Lemmas 2.1–2.3, which are Lean-checked.
  - `sepexact.py` computes min_sep as min(C(ii)(F_N)) − 1. So it also relies on C(ii), which I re-derived by hand.
  - The refuters' *direct*, lemma-free prefix-tree separation SAT (`refute1/r3.py`, `refute2/sepsat.py`) gave the
    same values: 4 families (refuter 1) and 21 families at m = 2 (refuter 2), all equal to h(T+1).

**Unambiguity test.** I use the trimmed square automaton: an NFA is ambiguous iff the trimmed square has a useful
pair (p,q) with p ≠ q. Refuters 1 and 2 independently confirmed Lemma S.1 by exact run counting:
- 25 + 8 + 30 families (refuter 1);
- 350 families × 3 presentations, including the *minimal* layered DFA, which is not a trie (refuter 2).

## 5. Literature

**Searches this session** (logs in `lit/`, `lit2/`; refuter 3's in `refute3/lit/`).
- arXiv API, round 1: unambiguous/separating/minimal-DFA/don't-care/incompletely-specified queries.
- arXiv API, round 2: succinct ∧ OBDD ∧ complexity; separating ∧ automaton ∧ unambiguous ∧ minimal (0 hits);
  title "don't care" ∧ automata.

**Relevant hits.**
- arXiv:2211.08787 (minimisation of ω-automata with don't-care words, NP-hardness);
- 2405.18871 (DFAMiner);
- 2605.15294 (active learning of minimal separating DFAs);
- 2109.09155 (UFA lower bounds).

None claims NEXP-hardness of minimal separating DFAs for NFA- or UFA-presented languages.

**Not reachable.** Moreira–Pighizzini–Reis, TCS 658 (2017): Semantic Scholar returned 429 on every attempt in
both rounds, the publisher is blocked, and crossref and openalex are blocked too. **Priority with respect to MPR 2017
is unresolved.**

**Related genre, cited from memory, not re-verified online this session.** Succinct and OBDD-represented upgrades:
- Galperin–Wigderson 1983;
- Papadimitriou–Yannakakis 1986, "A note on succinct representations of graphs";
- Feigenbaum–Kannan–Vardi–Viswanathan, problems on graphs represented as OBDDs (STACS 1998 / CJTCS 1999);
- Veith 1998, "Succinct representation, leaf languages, and projection reductions".

These give NP → NEXP upgrades when the *instance encoding* is given by a circuit or OBDD. They do not directly imply
Theorem 4. Here the language is presented by an automaton, not the instance by an OBDD, and the DFA-presented case
stays in NP. But Theorem 4 belongs to this genre (see the remark after Theorem 5), and the comparison should be made
in any write-up.

**Classical background.** Gold 1978 and Angluin 1978 (explicit samples: NP-complete). Exp-Tiling NEXP-completeness:
Fürer 1984; van Emde Boas 1997.

## 6. Self-review as a hostile referee

1. **Thm 6.1 is not machine-checked.** The lemma-free checks stop at k ≤ 59. The largest instances test the NO
   direction only through the cover encoding (now 12 NO instances at ℓ = 4).
2. **Binary UFA instances.** Their minima (k_N ≈ 700) are never computed. Over {a,b} both routes rest on thm:B, which
   is hand-proved and SAT-checked on 170 (+74 refuter) filters with min(G) ≤ 5, but not in Lean. This is the main
   remaining unverified link for the {a,b} statement.
3. **Route 2.**
   - It depends on sso-upper N1 and Lemma N.2, which I did not fully re-derive. Unambiguity needs only determinism,
     so the trie DFA used in tests is a valid stand-in; refuter 2 also tested minimal layered DFAs.
   - The threshold (Thm S.3′) is proved by hand. The Helly step is in Lean; the conflict list (1)–(4) is checked by
     code on small instances.
   - No genuine N1 instance has a computed min_sep.
4. **min_sep via C(ii).** My exact values go through C(ii) and the cover lemmas. The lemma-free direct checks are the
   refuters' (25 families).
5. **Lean.** Only Lemma U.0 (`lean/UnambLemma.lean`) and the subcube Helly/counting lemma
   (`lean/SubcubeHelly.lean`) are formalised. Axioms are propext, Classical.choice and Quot.sound; there is no
   sorry. U.0's multi-initial generalisation is trivial.
6. **Not machine-checked:** Thm 6.1, Prop 3.1, U.1, the Bin′ lemma, thm:B, Lemma S.1, Theorem S.3′, N1.

**Significance (honest).**
- The load-bearing sso-hard construction (Thm 6.1) and §U survive an independent adversarial re-derivation and
  re-implementation with no error found.
- Over polynomial alphabets, the UFA hardness (Theorem 4 / the hard half of Theorem 5) now has a second proof. It
  avoids Thm 6.1 and HCT, but leans on sso-upper's N1 and is less well tested on real instances.
- Over {a,b} there is still only one chain, through thm:B.
- Conceptually, the result is a succinctness phenomenon (§2 remark), and its novelty relative to MPR 2017 is
  unverified.
- A small new mathematical by-product: the sharper separation bound min_sep ≥ h(T+1). It is tight on every computed
  instance.
