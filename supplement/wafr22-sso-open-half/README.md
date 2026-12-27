# fm(df → sso) under R1: what is proved and what is open

> **Supports:** robotics paper Thm 3.7, Lemma 3.9, Thm 3.11, Problem 3.12.
>
> **Read the paper first;** this is the working report behind it, written during the research rounds
> (see [`docs/PROCESS.md`](../../docs/PROCESS.md)). The `refute*/` subfolders hold the checking agents' reports.
>
> **Internal labels used below:** Theorem A = Thm 3.7.
>
> **Quick check** (from the repository root): `(cd supplement/wafr22-sso-open-half && python3 -B intendedA.py 5 400)`

*Original title of the working report:* Track sso-r1 (deep3, revised after refutation): fm(df→sso) under reading R1

All files are under `supplement/wafr22-sso-open-half`.

* The pre-refutation version of this file, `fix/FINAL_v1_before_refutation.md`, is not kept in this folder; superseded, see docs/PROCESS.md.
* The three refuter reports are in `refute1/`, `refute2/` and `refute3/`.
* My re-runs for this revision are in `fix/`.

## 0. Results at a glance (revised)

| # | Statement | Status after refutation |
|---|---|---|
| **A** | **fm(df→smo) under R1 is PSPACE-complete even when every colour set of the input DFA is a singleton.** It follows that fm(df→sso_L) is PSPACE-complete, but only trivially: on singleton-coloured inputs R1 *implies* sso_L, so the two problems coincide there. | **proved** (§2). This is a modest strengthening of round-2 T1, whose construction needs multi-colour states. It says **nothing** about single-outputness. |
| **B** | **Probe collapse (B2′).** Take an exact-budget extended fooling set whose elements are pairwise colour- or common-probe-separated. Then every strict-SSO R1 simulator at that budget has subsingleton reached sets, so min_sso ≤ k ⇔ min_det ≤ k (an NP question). | **machine-checked** for the subsingleton-reach part (`probe_collapse`). The steps "deterministic, hence NP" are on paper and routine. It is a modest generalisation of round-2 B2 and applies to exact-budget fooling-identity reductions only. |
| **C** | **Tracker family lemmas.** (C1) min_sso(F_rest) ≤ min_sso(F) ≤ min_sso(F_rest)+1. (C2) If the DFAs are not union-universal, then min_sso(F) = min_sso(F_rest)+1. | **proved** (Lean for the generic core). **No complexity consequence**: this is the NO half of a *candidate* Turing reduction. |
| **E✗** | **The embedding property E (YES ⇒ equal minima) is FALSE for the y-free tracker family.** On par2 (A₁ = even length, A₂ = odd length, unary; union-universal, neither DFA universal alone) the exact strict-SSO minima are rest 17, full 18. | **refuted** (found by refuter 2; reproduced by me, also without symmetry breaking, §4.3). For the y-variant, E is **unresolved**: rest ≤ 22, full ≤ 23, and the decisive query "full ≤ 22?" did not finish. |
| D | **Design-specific obstacles** for strict-SSO exact-budget reductions: (i) absorber lemma, (ii) clean-Z lemma, (iii) per-class absorber cycle (a sketch), (iv) **new: cross-DFA finality pairing**, the mechanism that kills E above. | (i), (ii), (iv) proved or observed; (iii) a sketch. **None of these is a general barrier.** |
| — | **Strict fm(df→sso) under R1** (ZS22b Def. 4 literally: SSO on all of L(F′)) | **OPEN between NP-hard and PSPACE.** This round produced no hardness reduction (Karp or Turing) and no NP/PH upper bound. |

### Corrections made in this revision

* **Theorem A is reframed.** The earlier text called sso_L an "operational SSO variant" and claimed that A shows "the R1 relaxation alone does not make SSO minimisation easier". That framing is **withdrawn**.
  * All three refuters pointed out that every colour set of the constructed spec is a singleton. In that case R1 alone forces \|C(F′,s)\| = 1 on L(F).
  * Refuter 3 Lean-checked this (`refute3/SsoLVacuous.lean`, `ssoL_of_singleton_spec`, no axioms). I re-ran it and it compiles.
  * Consequently the `ssoL` solver mode and `validateL.py` carry no single-output information on these instances. The `checkL` CEGAR step fired 0 times (`refute3/run7.txt`, `run8.txt`).
* **The claim "C reduces the open question to a single property E" and the "dichotomy" wording are withdrawn.**
  * E is a property of one hand-designed construction, and if it fails nothing follows.
  * E is in fact false for the y-free variant (par2).
  * The "intended F_rest-simulator" of v1 §4.3 (merged {r,y} tracks plus two absorbers X_r, X_y) is **not a simulator**: the string ν_{r,1,0} a $ dies. I re-ran `refute2/intendedC.py` and it reports `dead [nu r 0 0, c 0, $]`. So the plausibility argument for E rested on an invalid construction.
* **v1 §4.1 omitted states.** F_rest also contains q₀ →ν_acc→ r_acc, q₀ →ν_β→ β and q₀ →ν_y$→ y$, exactly as in `redC.py`. This is fixed in §4.1 below.
* **Evidence for Theorem A.** Of its 10 NO instances, 6 have ε as NO-witness (the initial state is non-final in every DFA), and only 1 has ≥ 2 DFAs and a non-empty witness. The proof does not depend on the runs.

---

## 1. Definitions

* Filters follow ZS22b Def. 1: F = (V, V₀, Y, τ, C, c) with c(v) ≠ ∅, partial and nondeterministic transitions, union semantics C(F,s) = ∪_{v∈V_F(s)} c(v), and L(F) = {s : V_F(s) ≠ ∅}. The input F is deterministic (df), with partial δ, start q₀ and colour sets c(q).
* **R1**: F′ output-simulates F iff L(F) ⊆ L(F′) and C(F′,s) ⊆ c(δ(s)) for all s ∈ L(F).
* **smo**: no further constraint.
* **Strict SSO (ZS22b Def. 4)**: \|C(F′,s)\| = 1 for all s ∈ L(F′). I re-read this from the arXiv PDF (`lit/zs22b/p.txt`, lines 639–640) (a local text copy of arXiv:2204.00184, not committed).
* **sso_L**: \|C(F′,s)\| = 1 only for s ∈ L(F).
  * **Remark (vacuity).** If every c(q) is a singleton, then sso_L is implied by R1. For s ∈ L(F) ⊆ L(F′), C(F′,s) is non-empty and contained in the singleton c(δ(s)). Lean: `refute3/SsoLVacuous.lean`.
  * So on singleton-coloured inputs, fm(df→sso_L) = fm(df→smo).
* Residents: Q(u) := {δ(s) : s ∈ L(F), u ∈ V′(s)}. Two facts hold:
  * **colour_sub**: q ∈ Q(u) ⇒ c′(u) ⊆ c(q);
  * **step**: q ∈ Q(u), u →ᵃ u′, δ(q,a) defined ⇒ δ(q,a) ∈ Q(u′).

  Both are in round-2 `R1Core.lean`; the string version `qset_path` is in `lean/TrackerDeath.lean`.

**Lemma F (extended fooling sets; holds for every R1 simulator).** Let P = {(x_l, y_l)} with x_l y_l ∈ L(F). Call l, l′ *incompatible* if x_l y_{l′} ∈ L(F) and c(δ(x_l y_{l′})) ∩ c(δ(x_{l′} y_{l′})) = ∅, or the symmetric condition holds. If all pairs are incompatible, then:
* (i) \|V(F′)\| ≥ \|P\|;
* (ii) at equality, every vertex is a *middle* m_l, i.e. m_l ∈ V′(x_l) and m_l has a y_l-path.

*Proof.* For each l pick m_l ∈ V′(x_l) with a y_l-path. If m_l = m_{l′}, the end of the y_{l′}-path lies in both V′(x_l y_{l′}) and V′(x_{l′} y_{l′}), so its colour would lie in two disjoint sets. Hence l ↦ m_l is injective, and at equality it is a bijection. ∎

Lean: `ext_fooling_card`, `ext_fooling_surj` (`lean/ProbeCollapse.lean`).

---

## 2. Theorem A: fm(df→smo) under R1 is PSPACE-complete on singleton-coloured inputs

**Theorem A.** There is a polynomial-time Karp reduction from UNION-UNIV (given complete DFAs A₁..A_m over Γ, is ∪L(A_i) = Γ*?) to the following problem: given a deterministic filter F, all of whose colour sets are singletons, and a number k, is there an R1 simulator with ≤ k vertices? In the constructed instances, min ≥ k always holds, and min ≤ k iff the union is universal. Membership in PSPACE is standard, so the problem is PSPACE-complete.

**Corollary.** fm(df→sso_L) is PSPACE-complete. This is immediate from Theorem A and the vacuity remark, and has no SSO content.

**Relation to prior work.** Round-2 T1 (`supplement/wafr22-smo-relaxed`) proved fm(df→smo) PSPACE-hard under R1 using multi-colour states (z₀, z*, b in `supplement/wafr22-smo-relaxed/red_smo.py`, lines 59–62). The only new content here is that singleton colours suffice. The colour freedom is replaced by probe identities (π-edges with distinct rigid colours), a padding letter e and an ω-start gadget. The method (tracks, blockers, a dirty $) is T1's.

### 2.1 Source and preprocessing

* UNION-UNIV is PSPACE-complete: it is the complement of DFA-intersection non-emptiness (Kozen 1977) applied to the complement DFAs.
* **Padding.** Let Σ = Γ ∪ {e}. A_i becomes B′_i on S_i⁰ × {0,1}: e flips the bit, every other letter keeps it, and the final states are Fin_i × {0,1}.
* **Start gadget.** Add a letter ω and states o_i (final), d⁰_i, d¹_i (non-final), with:
  * o_i →ω→ (init_i, 0), and o_i →a→ d⁰_i for a ∈ Σ;
  * p →ω→ d⁰_i for every p ≠ o_i;
  * on dᵇ_i, e flips b and every other Σ-letter keeps it.

  The result is B_i with state set S_i. Put N = Σ_i \|S_i\|.

**Padding property.** Define E(w) = {(i, δ_i(init_i,w))} ∪ {(i, d^{par(w)}_i)}. For every w, E(w) and E(we) are disjoint. If w ∈ Γ* is a NO-witness, every state in E(w) ∪ E(we) is non-final.

### 2.2 Construction (every colour set is a singleton)

| state | colour | transitions |
|---|---|---|
| q₀ | ρ | # → z₀; ν_{i,p} → r_{i,p}; σ_{i,p} → b_{i,p} (p non-final); ν_acc → r_acc; ν_β → β; $ → β; π → d |
| z₀ | ρ | ω → z*; $ → z$ |
| z* | ρ | c → z* (c ∈ Σ); $ → z$ |
| z$, r_acc | acc | — |
| r_{i,p} | ρ | c → r_{i,δ_i(p,c)} (c ∈ Σ∪{ω}); π → s_{i,p}; $ → r_acc iff p final |
| b_{i,p} (p non-final) | ρ | t → r_{i,p}; $ → β |
| s_{i,p} | σ_{i,p} (pairwise distinct) | — |
| d | ⊥ | — |
| β | γ | — |

**Budget.** k := 4 + 2N, counted as I, the N tracks, the N probe targets, and D, Acc, B.

**Fooling set** (size k): (ε,π), (ν_{i,p},π), (ν_{i,p}π,ε), (π,ε), (ν_acc,ε), (ν_β,ε). Pairwise incompatibility holds for two reasons:
* two π-elements clash on π (⊥ against distinct σ's);
* every other pair clashes on its own colour.

`fooling.verify` asserts this mechanically for every generated instance. So **min ≥ k always**.

### 2.3 Identity at budget k

Let F′ be an R1 simulator with k vertices. By Lemma F(ii) every vertex is a middle; name them I, T_{i,p}, S_{i,p}, D, Acc, B.

* **(A1)** The ρ-vertices are exactly I and the T's. A host of r_{i,p} must be T_{i,p}:
  * if it were I, the π-successor would be ⊥, not σ_{i,p};
  * if it were T_{j,q} ≠ T_{i,p}, the π-successor would be σ_{j,q} ≠ σ_{i,p}.
* **(A2)** I is the unique initial vertex (q₀π = d, by the same argument). I has a $-edge, whose successors are γ-coloured.
* **(A3)** A #-successor hosts z₀ (ρ). It is not I, since I's $-successor would then need both colour γ and colour acc. So it is a T.
* **(A4)** By (A1) and step, V′(#ωw) ⊆ {T_x : x ∈ E(w)}.
* **(A5)** A final T_{i,p} has a $-edge, because ν_{i,p}$ ∈ L(F). So it hosts no blocker b, since β and r_acc have different colours.
* **(A6) At most one track is open.** Here "open" means non-final, hosting z₀ or z*, and having a $-edge.
  * Each non-final (i,p) has a t-host g(i,p) ∈ {I} ∪ {non-final T's} that hosts b_{i,p}.
  * g is injective: two blockers at one t-capable vertex would force two different r's into one t-successor, contradicting (A1).
  * A T in g's image hosts a blocker and so is not open (β clashes with z$).
  * n non-final tracks map injectively into a set of n+1 elements, so at most one track is open.

### 2.4 NO ⇒ min > k

Let w be a NO-witness.
1. Choose w′ ∈ {w, we} such that E(w′) avoids the open track; this is possible because E(w) and E(we) are disjoint.
2. Then #ωw′$ ∈ L(F).
3. By (A4), every vertex of V′(#ωw′) is a non-final, non-open track hosting z*, so it has no $-edge.
4. Hence #ωw′$ dies in F′, a contradiction. ∎

### 2.5 YES ⇒ min ≤ k

`intendedA.py` builds the explicit simulator:
* I = {q₀, all b's};
* T_{i,p} = {r_{i,p}, b_{i,p} if p non-final, z₀ if p = o_i, z* along runs}, with T →c→ T_{i,δ}, T →π→ S_{i,p}, T →$→ Acc iff p final, and T →t→ T for non-final p;
* S, D, Acc, B.

#ωw$ survives iff some δ_i(init_i,w) is final. **Membership in PSPACE**: guess F′; check compatibility on the product F × F′ (polynomial time) and inclusion in PSPACE. ∎

### 2.6 Evidence

* `python3 intendedA.py 5 400`: the explicit simulator is valid iff the instance is universal on 400 random instances (232 YES, 168 NO). It is never strictly SSO.
* Exact SAT+CEGAR (`ssosolve.py`; `python3 validate.py 1 150` gives bad 0 against brute force):
  * 25/25 finished instances agree (15 YES, 10 NO; 1–3 DFAs; k ≤ 42). Files: `A_11_any.txt`, `A_12_hardyes.txt`, `A_13_hardno.txt`, `A_14_any.txt`.
  * These runs used mode `ssoL`, which is identical to smo on these instances (the vacuity remark; refuter 3 confirms smo and ssoL agree on 17 further instances).
  * **Weakness:** 6/10 NO instances have witness ε, and only 1 NO instance has ≥ 2 DFAs and a non-empty witness.
* A bug in an earlier version (no z₀-$ edge, so I could host z₀) was found by the solver and fixed. All tallies are for the fixed version.

---

## 3. Theorem B: probe collapse

**Theorem B.** Let P be as in Lemma F with \|P\| = k. Suppose every pair is either
* colour-separated: c(δ(x_l)) ∩ c(δ(x_{l′})) = ∅, or
* probe-separated: y_l = y_{l′} and c(δ(x_l y_l)) ∩ c(δ(x_{l′} y_l)) = ∅.

Then every strictly SSO R1 simulator with k vertices has \|V′(s)\| ≤ 1 for all s.

*Proof.* Two distinct co-reached vertices are middles m_l, m_{l′} (Lemma F(ii)).
* A colour-separated pair contradicts SSO at s.
* For a probe-separated pair, the two y-path ends are co-reached by sy, have disjoint colours, and so contradict SSO at sy. ∎

Lean: `Pfdm.ProbeCollapse.probe_collapse` (standard axioms, no sorry; `lean/probecollapse_out.txt`; refuter 1 re-ran it).

**Paper-level corollary.** A simulator whose reached sets are all subsingletons can be pruned to its reachable part. That part is a partial DFA: two a-successors of a reached vertex would both be reached by sa. So min_sso ≤ k ⇔ min_det ≤ k, which is in NP (guess a k-vertex DFA and check it on the product with F).

**Scope.**
* This applies to Theorem A's instances at budget k, so the strict-SSO version of A collapses to the deterministic question. This is the same phenomenon round 2 recorded for T1 (B2).
* It explains why **exact-budget, fooling-identity** reductions cannot work for strict SSO when the identities are colours or common probes.
* It says nothing about reductions with slack, Turing reductions, or reductions whose co-reached gadgets use different probes.

---

## 4. Strict SSO: the tracker family (C1, C2) and the failure of E

### 4.1 Construction (as implemented in `redC.py`)

Start from DFAs A₁..A_m over Γ.
* Add a letter ω and states o_i (final) and dd_i (non-final sink): o_i →ω→ init_i, o_i →a→ dd_i for a ∈ Γ, and p →ω→ dd_i for p ≠ o_i. Call the results B_i.
* **F_rest** consists of:
  * q₀ with colour ρ₀;
  * rigid sinks r_acc (acc), β (γ) and y$ (accY), reached from q₀ by ν_acc, ν_β and ν_y$;
  * for every i, p and kind ∈ {r, y} (in the y-free variant only kind r), a tracker kind_{i,p} with colour ρ, reached by ν_{kind,i,p}. Its transitions are c → kind_{i,δ_i(p,c)} for c ∈ Γ∪{ω}, π_i → s_{i,p} (rigid σ_{i,p}), and $ → r_acc if p is final, else $ → β (kind r) or $ → y$ (kind y).
* **F** = F_rest + {q₀ →#→ z₀ (ρ), z₀ →ω→ z* (ρ), z* →c→ z* for c ∈ Γ, z* →$→ r_acc}.

### 4.2 Lemmas C1 and C2 (proved)

**(C1)** m_rest ≤ min_sso(F) ≤ m_rest + 1.

*Proof.* The lower bound holds because F_rest ⊆ F. For the upper bound, take an optimal G for F_rest and delete its #-edges. Add one fresh vertex Z (ρ) with u₀ →#→ Z, Z →ω,Γ→ Z, and Z →$→ A for a vertex A ∈ V_G(ν_acc). Every post-$ set lies inside V_G(ν_acc x), so it is monochromatic. ∎

**(C2)** If ∪L(A_i) ≠ Γ*, then min_sso(F) = m_rest + 1.

*Proof.* Suppose F′ simulates F with m_rest vertices.
1. Restricted to F_rest, F′ is optimal. Hence every vertex is occupied by an F_rest-string; otherwise deleting it would preserve inclusion, colours and SSO (Lean: `occupied_restrict_inc`, `restrict_col`, `restrict_sso`).
2. A #-successor hosts z₀ (ρ), so it hosts some tracker.
3. On a NO-witness w, that tracker's ωw-image is non-final, so its $-image has colour γ or accY, not acc.
4. By `tracker_death`, #ωw$ dies, a contradiction. ∎

Lean core: `lean/TrackerDeath.lean` (standard axioms, no sorry). The Lean covers the generic lemmas, not the family itself.

**Status.** (C1) and (C2) are correct (all three refuters re-derived them) and consistent with every computed instance (all differences ≤ 1). On their own they have **no complexity consequence**. The C2 argument is the standard dirty-$ tracker-death argument also used in T1 and Theorem A.

### 4.3 E is false for the y-free variant; unresolved for the y-variant

(E) would say: union-universal ⇒ min_sso(F) = m_rest. Together with C2, it would give a Cook reduction from UNION-UNIV.

**Counterexample (y-free variant).** par2: unary Γ, A₁ accepts even lengths, A₂ accepts odd lengths. The union is universal and neither DFA is universal alone.

| run | m_rest | min_sso(F) |
|---|---|---|
| refuter 2 (`refute2/E2_par2_n_{rest,full}.txt`) | 17 | 18 |
| my re-run (`fix/rerun_par2_n_{rest,full}.txt`; 14 s and 25 s at lower load) | 17 | 18 |

* Command: `cd refute2; python3 runE2.py par2 n rest` and `python3 runE2.py par2 n full`.
* Both found simulators pass the independent BFS checker `refute2/mycheck.valid`, giving `(True, True, True, True)`.
* The hand-built simulators in `refute2/paired2.py` (I re-ran it) have exactly these sizes: y-free rest 17 / full 18, and y-variant rest 22 / full 23, all valid.
* The solver uses a symmetry-breaking hint: rigid colour j on vertex j; sink-coloured vertices have no out-edges; vertex 0 is initial. I re-checked the hint's soundness argument:
  * a σ-coloured vertex can only host s-states (colour_sub), so its out-edges are never used by L(F)-strings, and deleting them only shrinks reached sets;
  * the rest is relabelling.

  `refute2/valsym.py` confirms that the hinted and unhinted solvers agree on small cases. For par2 itself, unhinted runs of the decisive queries are in `fix/nohint_par2_n_{full,rest}_17.txt`; see §6 for whether they finished.

**Mechanism** (from `refute2/dump.py`). The optimal F_rest simulator pairs trackers *across DFAs by finality*: {r_{1,0}, r_{2,1}}, {r_{1,1}, r_{2,0}} and {r_{1,dd}, r_{2,dd}}. These pairs are compatible because per-DFA probes π_i never separate different DFAs. A paired vertex has a $-edge exactly when its finality says so, so it is already "decided". The z-run would need a vertex that is final along *every* universal-union run, and such a vertex is not available for free. So the fresh-Z cheat of C1 is optimal.

**y-variant.**
* Upper bounds: rest ≤ 22, full ≤ 23 (hand-built, valid).
* E fails here too iff no 22-vertex simulator of F exists; since m_rest ≤ 22, an UNSAT answer at 22 refutes E regardless of the exact m_rest.
* The query `python3 onek.py par2 y full 22` (refuter 2, `refute2/K_par2_y_full_22.txt`) had not finished when this file was written (§6). **E for the y-variant is open.** The same pairing mechanism applies, so I expect it to fail as well, but this is not established.

**What a revived E would need.** It would have to defeat cross-DFA finality pairing in F_rest. The obvious tool, cross-DFA probes that separate trackers of different DFAs, makes co-reached trackers on the z-run conflict on a common probe. By Theorem B-style reasoning this breaks strict SSO on the z-run. This is the core tension, now with concrete data:
* the NO side needs the z-hosting vertices to be dirty on $;
* the YES side needs them clean, or needs absorbers already paid for in F_rest;
* and F_rest's optimum (pairing) leaves no free clean vertex.

---

## 5. Design-specific obstacles and failed designs (map for the next round)

None of these is a general barrier.

* **(D-i) Absorber lemma.** Strict SSO, exact budget. If middles m_l and m_{l′} are co-reached and incompatible via x_l y_{l′} ∈ L(F), then:
  * m_l has no y_{l′}-path;
  * x_l y_{l′} survives through another middle in V′(x_l). This may be m_{l′} itself if m_{l′} ∈ V′(x_l).

  This is immediate from Lemma F and SSO.
* **(D-ii) Clean-Z lemma.** A monochromatic z-branch whose only demands are survival and the colour after $ costs at most one fresh vertex (the C1 construction). So any YES-simulator that pays ≥ 1 extra vertex for co-reach ties with this cheat. Observed concretely: `red_d2.py` gives min ≤ k−1 on 8/8 instances.
* **(D-iii) Per-class rigid absorbers** with mutual absorption between ≥ 2 classes are contradictory. This is a sketch for that one scheme only.
* **(D-iv) Cross-DFA finality pairing (new; from refuter 2's data).** When trackers of different DFAs are distinguished only by per-DFA probes, optimal F_rest simulators merge them into finality-consistent pairs. This defeats the tracker design for E (par2, §4.3).
* **Failed designs:**
  * D2 (tracks merge into I);
  * pairwise product cells (`red_cells.py`): for m = 2 the difference was 1 iff NO on 6 instances, but for m ≥ 3 covering-array hostings break the formula for the rest-minimum;
  * NP via forward simulation: certificates need n² vertices where SSO needs ≤ 4n (grid G_n). This shows only that the obvious certificate fails, not that the problem is outside NP.

---

## 6. Commands and evidence

Run all commands from `supplement/wafr22-sso-open-half` unless stated otherwise.

* **Solver validation**: `python3 validate.py 1 150` gives `bad 0`.
* **Theorem A**:
  * `python3 intendedA.py 5 400` gives `{(False,False,False,None):168, (True,True,False,False):232}`;
  * `python3 redA.py SEED REPS MAXST ssoL {any|hardyes|hardno} MAXM` → `A_1*.txt`.
* **Vacuity**:
  * Lean `refute3/SsoLVacuous.lean`, which depends on no axioms (re-run by me);
  * `python3 refute2/vac.py 1 200000`;
  * `python3 refute3/ssoL_vs_smo.py 7 12 3`.
* **E counterexample**:
  * `cd refute2; python3 runE2.py par2 n {rest|full}` gives 17 / 18; my copies are in `fix/rerun_*`;
  * `python3 paired2.py` and `python3 intendedC.py`;
  * unhinted cross-check: `cd fix; python3 nohint.py par2 n full 17` (expected UNSAT) and `python3 nohint.py par2 n rest 17` (expected SAT).
* **Lean**: run from `lean` with
  `lake env lean <file>`
  * `lean/ProbeCollapse.lean` (`ext_fooling_card`, `ext_fooling_surj`, `probe_collapse`): standard axioms;
  * `lean/TrackerDeath.lean`: standard or no axioms;
  * no sorry anywhere.

### 6.1 Status of the long runs at the time of writing
* `fix/rerun_par2_n_rest.txt`: min 17. `fix/rerun_par2_n_full.txt`: min 18. Both are hinted and both independently checked by BFS.
* `fix/nohint_par2_n_rest_17.txt`: **SAT** in 353 s without the hint. This is consistent, but it only re-confirms the upper bound.
* `fix/nohint_par2_n_full_17.txt` (the unhinted UNSAT check of the counterexample's lower bound) had **not finished after about 20 minutes** when this file was written; it runs under a 1800 s timeout. So the lower bound full ≥ 18 currently rests on the hinted solver. I checked the hint's soundness argument by hand (§4.3), and `valsym.py` confirms it on small cases.
* `refute2/K_par2_y_full_22.txt` and `refute2/K_par2_y_rest_21.txt` (the y-variant) had **not finished** after about 55 minutes. E for the y-variant remains open.

---

## 7. Literature

* Refuter 3 re-ran the arXiv queries (`refute3/lit_arxiv.txt`), and my own queries were saved in `lit/` as raw arXiv API responses (not kept).
* The only papers on combinatorial-filter minimisation with these notions are 2107.07111 (ZS22a), 2204.00184 (ZS22b) and the follow-ups 2209.04567 and 2309.06664. Nothing after ZS22b addresses fm(df→sso).
* Automata background, cited from memory:
  * minimal NFA from a DFA is PSPACE-complete (Jiang–Ravikumar 1993);
  * all-final NFA universality is PSPACE-complete (Kao–Rampersad–Shallit 2009);
  * strict-SSO simulators are "unanimous" NFAs, related to self-verifying automata. I know of no minimisation-complexity result for this class.
* Internal prior work, which matters most for novelty:
  * Theorem A's method is round-2 T1's; the singleton-colour restriction is the only new part;
  * Theorem B extends round-2 B2.

## 8. Hostile self-review (revised)

1. **Theorem A is weaker than first claimed.** It is a singleton-colour strengthening of a known (round-2) result. The sso_L framing was a mistake: on such inputs sso_L is automatic. I keep the corollary only as a formal remark.
2. **Theorem B is small.** It is a pigeonhole argument plus SSO, and its scope is exact-budget fooling identities.
3. **Theorem C has no consequence without E, and E is false for the variant on which all v1 evidence rested.** The v1 plausibility construction was not even a valid simulator. This was a real error in v1: I asserted plausibility from a design I had not machine-checked.
4. **The strict problem is open.** Nothing in this track moves its complexity: neither a hardness reduction nor membership. The most useful outputs for the next round are the identification of the core tension (§4.3) and obstacle D-iv.
