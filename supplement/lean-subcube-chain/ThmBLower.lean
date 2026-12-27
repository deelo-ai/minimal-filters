import ThmBUpper

/-!
# Theorem B, part 3: lower bound `min(F_N) ≥ h·T + 3`, and the threshold equivalence

Fooling-set argument on an arbitrary deterministic output simulator `F'` (no normal form, no
SSO assumption):
* strings `p # v` (`p ∈ 𝓕`, `|v| ≤ D`) with different `v` are incompatible (`κ`, `ρ` probes);
* for a fixed `v`, `p # v` and `p' # v` are incompatible if `p, p'` clash at a position
  (`q_i` probe), so the states reached by `{p # v : p ∈ 𝓕}` induce a hitting set of `𝓕`;
* `ε`, `K` and `p₀ # K` are incompatible with each other and with every `p # v`.
Hence `|V'| ≥ T·h + 3`.

Combined with `upper` this gives Theorem B in threshold form: if `T > P_max + 1` then
`h(𝓕) ≤ K` iff `PFDMDec F_N (K·T + P_max + 2)`.
-/

namespace ThmB

open Pfdm Pfdm.Filter SubcubeHit Obs Vx

set_option linter.unusedSectionVars false
set_option linter.deprecated false

variable {Q : Type} {N : NFA Q} {m D : ℕ}

def p0 : Fin m → Option Bool := fun _ => none

lemma col_str {p : Fin m → Option Bool} {v : List Bool} (hv : v.length ≤ D) :
    ∀ u ∈ (FB N m D).reach (str p v), col m D u = none := by
  intro u hu
  rcases (reach_str p v hv u).1 hu with rfl | ⟨_, _, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ <;> rfl

lemma lam_mem (p : Fin m → Option Bool) {v : List Bool} (hv : v.length ≤ D) :
    (lam v.length : Vx Q m D) ∈ (FB N m D).reach (str p v) :=
  (reach_str p v hv _).2 (Or.inl rfl)

lemma toSpec_out (s : List (Obs m D)) (o : Option Bool) :
    o ∈ (FB N m D).toSpec.out s ↔ ∃ u ∈ (FB N m D).reach s, o = col m D u := Iff.rfl

lemma incompat_of {s t w : List (Obs m D)} {c1 c2 : Option Bool} (hne : c1 ≠ c2)
    {u1 u2 : Vx Q m D} (hu1 : u1 ∈ (FB N m D).reach (s ++ w))
    (hu2 : u2 ∈ (FB N m D).reach (t ++ w))
    (hc1 : ∀ u ∈ (FB N m D).reach (s ++ w), col m D u = c1)
    (hc2 : ∀ u ∈ (FB N m D).reach (t ++ w), col m D u = c2) :
    (FB N m D).toSpec.Incompatible s t := by
  refine ⟨w, ⟨u1, hu1⟩, ⟨u2, hu2⟩, ?_⟩
  ext o
  simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
  intro h1 h2
  obtain ⟨v1, hv1, rfl⟩ := (toSpec_out _ _).1 h1
  obtain ⟨v2, hv2, ho⟩ := (toSpec_out _ _).1 h2
  exact hne ((hc1 v1 hv1).symm.trans (ho.trans (hc2 v2 hv2)))

lemma reach_E0 (u : Vx Q m D) : u ∈ (FB N m D).reach [] → col m D u = none := by
  intro hu; rw [reach_nil] at hu
  rcases hu with rfl | ⟨q, _, rfl⟩ <;> rfl

lemma clk0_mem : (clk 0 : Vx Q m D) ∈ (FB N m D).reach [] := by
  rw [reach_nil]; exact Or.inl rfl

lemma reach_E1 (u : Vx Q m D) : u ∈ (FB N m D).reach [K] → u = sink true := by
  intro hu
  rw [show ([K] : List (Obs m D)) = [] ++ [K] from rfl, mem_reach_snoc, reach_nil] at hu
  obtain ⟨v, hv, hst⟩ := hu
  rcases hv with rfl | ⟨q, _, rfl⟩ <;> cases hst; rfl

lemma sinkT_mem : (sink true : Vx Q m D) ∈ (FB N m D).reach [K] := by
  rw [show ([K] : List (Obs m D)) = [] ++ [K] from rfl, mem_reach_snoc]
  exact ⟨_, clk0_mem, Step.clk_K (Nat.zero_le _)⟩

lemma reach_strK {p : Fin m → Option Bool} {v : List Bool} (hv : v.length ≤ D) (u : Vx Q m D) :
    u ∈ (FB N m D).reach (str p v ++ [K]) → u = sink false := by
  rw [mem_reach_snoc]
  rintro ⟨w, hw, hst⟩
  rcases (reach_str p v hv w).1 hw with rfl | ⟨_, _, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ <;> cases hst
  rfl

lemma sinkF_mem (p : Fin m → Option Bool) {v : List Bool} (hv : v.length ≤ D) :
    (sink false : Vx Q m D) ∈ (FB N m D).reach (str p v ++ [K]) :=
  (mem_reach_snoc _ _ _).2 ⟨_, lam_mem p hv, Step.lam_K⟩

lemma reach_kap {p : Fin m → Option Bool} {v : List Bool} (hv : v.length ≤ D) (e' : Fin (D + 1))
    (u : Vx Q m D) : u ∈ (FB N m D).reach (str p v ++ [kap e']) →
      u = sink (decide (e'.val = v.length)) := by
  rw [mem_reach_snoc]
  rintro ⟨w, hw, hst⟩
  rcases (reach_str p v hv w).1 hw with rfl | ⟨_, _, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ <;> cases hst
  rfl

lemma reach_rho {p : Fin m → Option Bool} {v : List Bool} (hv : v.length ≤ D) (j : Fin D)
    (u : Vx Q m D) : u ∈ (FB N m D).reach (str p v ++ [rho j]) →
      ∃ c, v[j.val]? = some c ∧ u = sink c := by
  rw [mem_reach_snoc]
  rintro ⟨w, hw, hst⟩
  rcases (reach_str p v hv w).1 hw with rfl | ⟨_, _, _, _, rfl⟩ | ⟨j', c, hj, rfl⟩ <;> cases hst
  exact ⟨c, hj, rfl⟩

lemma reach_q {p : Fin m → Option Bool} {v : List Bool} (hv : v.length ≤ D) (i : Fin m)
    (u : Vx Q m D) : u ∈ (FB N m D).reach (str p v ++ [Obs.q i]) →
      ∃ b, p i = some b ∧ u = sink b := by
  rw [mem_reach_snoc]
  rintro ⟨w, hw, hst⟩
  rcases (reach_str p v hv w).1 hw with rfl | ⟨i', b, _, hpi, rfl⟩ | ⟨_, _, _, rfl⟩ <;> cases hst
  exact ⟨b, hpi, rfl⟩

lemma exists_diff {l l' : List Bool} (hlen : l.length = l'.length) (hne : l ≠ l') :
    ∃ (n : ℕ) (c c' : Bool), l[n]? = some c ∧ l'[n]? = some c' ∧ c ≠ c' := by
  by_contra hc
  push_neg at hc
  apply hne
  apply List.ext_getElem?
  intro n
  by_cases hn : n < l.length
  · have hn' : n < l'.length := hlen ▸ hn
    rw [List.getElem?_eq_getElem hn, List.getElem?_eq_getElem hn']
    congr 1
    exact hc n _ _ (List.getElem?_eq_getElem hn) (List.getElem?_eq_getElem hn')
  · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]

/-- **Theorem B, lower bound** (fooling sets). -/
theorem lower (k : ℕ) (hk : PFDMDec (FB N m D).toSpec k) :
    ∃ H : Finset (Fin m → Bool), (∀ p, Acc N m p → ∃ σ ∈ H, Hits σ p) ∧
      H.card * Fintype.card (WIdx D) + 3 ≤ k := by
  classical
  obtain ⟨V', hfin, F', hdet, hcard, hsim⟩ := hk
  obtain ⟨q0, -⟩ := hdet.1
  let β : List (Obs m D) → V' := fun s => if h : (F'.reach s).Nonempty then h.some else q0
  have hβ : ∀ s ∈ (FB N m D).toSpec.L, β s ∈ F'.reach s := by
    intro s hs
    show (if h : (F'.reach s).Nonempty then h.some else q0) ∈ F'.reach s
    have hn : (F'.reach s).Nonempty := hsim.1 hs
    rw [dif_pos hn]
    exact hn.some_mem
  have sep : ∀ s t, (FB N m D).toSpec.Incompatible s t → β s ≠ β t := by
    intro s t hinc heq
    obtain ⟨w, hsw, htw, _⟩ := id hinc
    have hs := (FB N m D).toSpec.prefix_closed s w hsw
    have ht := (FB N m D).toSpec.prefix_closed t w htw
    exact hsim.reach_ne hinc (reach_eq_of_subsingleton (hdet.reach_subsingleton _)
      (hdet.reach_subsingleton _) (hβ s hs) (heq ▸ hβ t ht))
  let A : (Fin m → Option Bool) → WIdx D → List (Obs m D) := fun p ω => str p (wl ω)
  -- the incompatibilities
  have I1 : ∀ p p' (ω ω' : WIdx D), (wl ω).length ≠ (wl ω').length →
      (FB N m D).toSpec.Incompatible (A p ω) (A p' ω') := by
    intro p p' ω ω' hne
    have hv := wl_length ω
    have hv' := wl_length ω'
    let e' : Fin (D + 1) := ⟨(wl ω).length, by omega⟩
    refine incompat_of (c1 := some true) (c2 := some false) (w := [kap e']) (by simp)
      ((mem_reach_snoc _ _ _).2 ⟨_, lam_mem p hv, Step.lam_kap e'⟩)
      ((mem_reach_snoc _ _ _).2 ⟨_, lam_mem p' hv', Step.lam_kap e'⟩) ?_ ?_
    · intro u hu; rw [reach_kap hv e' u hu]; simp [col, e']
    · intro u hu; rw [reach_kap hv' e' u hu]; simp [col, e', hne]
  have I2 : ∀ p p' (ω ω' : WIdx D) (j : Fin D) (c c' : Bool), (wl ω)[j.val]? = some c →
      (wl ω')[j.val]? = some c' → c ≠ c' →
      (FB N m D).toSpec.Incompatible (A p ω) (A p' ω') := by
    intro p p' ω ω' j c c' hc hc' hne
    have hv := wl_length ω
    have hv' := wl_length ω'
    refine incompat_of (c1 := some c) (c2 := some c') (w := [rho j]) (by simpa using hne)
      ((mem_reach_snoc _ _ _).2 ⟨_, (reach_str p _ hv _).2 (Or.inr (Or.inr ⟨j, c, hc, rfl⟩)),
        Step.reg_rho⟩)
      ((mem_reach_snoc _ _ _).2 ⟨_, (reach_str p' _ hv' _).2 (Or.inr (Or.inr ⟨j, c', hc', rfl⟩)),
        Step.reg_rho⟩) ?_ ?_
    · intro u hu
      obtain ⟨d, hd, rfl⟩ := reach_rho hv j u hu
      rw [hc] at hd; cases hd; rfl
    · intro u hu
      obtain ⟨d, hd, rfl⟩ := reach_rho hv' j u hu
      rw [hc'] at hd; cases hd; rfl
  have I3 : ∀ p p' (ω : WIdx D) (i : Fin m) (b b' : Bool), Acc N m p → Acc N m p' →
      p i = some b → p' i = some b' → b ≠ b' →
      (FB N m D).toSpec.Incompatible (A p ω) (A p' ω) := by
    intro p p' ω i b b' hp hp' hb hb' hne
    have hv := wl_length ω
    refine incompat_of (c1 := some b) (c2 := some b') (w := [Obs.q i]) (by simpa using hne)
      ((mem_reach_snoc _ _ _).2 ⟨_, (reach_str p _ hv _).2 (Or.inr (Or.inl ⟨i, b, hp, hb, rfl⟩)),
        Step.lit_q⟩)
      ((mem_reach_snoc _ _ _).2 ⟨_, (reach_str p' _ hv _).2
        (Or.inr (Or.inl ⟨i, b', hp', hb', rfl⟩)), Step.lit_q⟩) ?_ ?_
    · intro u hu
      obtain ⟨d, hd, rfl⟩ := reach_q hv i u hu
      rw [hb] at hd; cases hd; rfl
    · intro u hu
      obtain ⟨d, hd, rfl⟩ := reach_q hv i u hu
      rw [hb'] at hd; cases hd; rfl
  let E0 : List (Obs m D) := []
  let E1 : List (Obs m D) := [K]
  let E2 : List (Obs m D) := str p0 [] ++ [K]
  have hE2 : ∀ u ∈ (FB N m D).reach (E2 ++ []), col m D u = some false := by
    intro u hu; rw [List.append_nil] at hu; rw [reach_strK (by simp) u hu]; rfl
  have hE2m : (sink false : Vx Q m D) ∈ (FB N m D).reach (E2 ++ []) := by
    rw [List.append_nil]; exact sinkF_mem p0 (by simp)
  have hE1 : ∀ u ∈ (FB N m D).reach (E1 ++ []), col m D u = some true := by
    intro u hu; rw [List.append_nil] at hu; rw [reach_E1 u hu]; rfl
  have hE1m : (sink true : Vx Q m D) ∈ (FB N m D).reach (E1 ++ []) := by
    rw [List.append_nil]; exact sinkT_mem
  have hE0 : ∀ u ∈ (FB N m D).reach (E0 ++ []), col m D u = none := fun u hu => reach_E0 u hu
  have hE0m : (clk 0 : Vx Q m D) ∈ (FB N m D).reach (E0 ++ []) := clk0_mem
  have hA : ∀ p (ω : WIdx D), ∀ u ∈ (FB N m D).reach (A p ω ++ []), col m D u = none := by
    intro p ω u hu; rw [List.append_nil] at hu; exact col_str (wl_length ω) u hu
  have hAm : ∀ p (ω : WIdx D), (lam (wl ω).length : Vx Q m D) ∈ (FB N m D).reach (A p ω ++ []) := by
    intro p ω; rw [List.append_nil]; exact lam_mem p (wl_length ω)
  have I4 : ∀ p ω, β (A p ω) ≠ β E0 := by
    intro p ω
    apply sep
    refine incompat_of (c1 := some false) (c2 := some true) (w := [K]) (by simp)
      (sinkF_mem p (wl_length ω)) sinkT_mem ?_ ?_
    · intro u hu; rw [reach_strK (wl_length ω) u hu]; rfl
    · intro u hu; rw [reach_E1 u hu]; rfl
  have I5 : ∀ p ω, β (A p ω) ≠ β E1 :=
    fun p ω => sep _ _ (incompat_of (by simp) (hAm p ω) hE1m (hA p ω) hE1)
  have I6 : ∀ p ω, β (A p ω) ≠ β E2 :=
    fun p ω => sep _ _ (incompat_of (by simp) (hAm p ω) hE2m (hA p ω) hE2)
  have I7 : β E0 ≠ β E1 := sep _ _ (incompat_of (by simp) hE0m hE1m hE0 hE1)
  have I8 : β E0 ≠ β E2 := sep _ _ (incompat_of (by simp) hE0m hE2m hE0 hE2)
  have I9 : β E1 ≠ β E2 := sep _ _ (incompat_of (by simp) hE1m hE2m hE1 hE2)
  -- counting
  let FamF : Finset (Fin m → Option Bool) := Finset.univ.filter (Acc N m)
  let Img : WIdx D → Finset V' := fun ω => FamF.image (fun p => β (A p ω))
  let pt : WIdx D → V' → (Fin m → Bool) :=
    fun ω q i => decide (∃ p, Acc N m p ∧ β (A p ω) = q ∧ p i = some true)
  have hits : ∀ ω p, Acc N m p → Hits (pt ω (β (A p ω))) p := by
    intro ω p hp i
    cases hpi : p i with
    | none => left; rfl
    | some b =>
      right
      cases b with
      | true => simp only [pt, Option.some.injEq]; exact (decide_eq_true ⟨p, hp, rfl, hpi⟩).symm
      | false =>
        simp only [pt, Option.some.injEq]
        symm
        apply decide_eq_false
        rintro ⟨p', hp', heq, hp'i⟩
        exact sep _ _ (I3 p p' ω i false true hp hp' hpi hp'i (by simp)) heq.symm
  obtain ⟨ω0, -, hmin⟩ := Finset.exists_min_image (Finset.univ : Finset (WIdx D))
    (fun ω => (Img ω).card) ⟨⟨0, Fin.elim0⟩, Finset.mem_univ _⟩
  refine ⟨(Img ω0).image (pt ω0), ?_, ?_⟩
  · intro p hp
    exact ⟨_, Finset.mem_image.2 ⟨β (A p ω0), Finset.mem_image.2 ⟨p, by simp [FamF, hp], rfl⟩,
      rfl⟩, hits ω0 p hp⟩
  · have hdisj : (Set.univ : Set (WIdx D)).PairwiseDisjoint Img := by
      intro ω _ ω' _ hne
      rw [Function.onFun, Finset.disjoint_left]
      intro x hx hx'
      obtain ⟨p, -, rfl⟩ := Finset.mem_image.1 hx
      obtain ⟨p', -, heq⟩ := Finset.mem_image.1 hx'
      have hwl : wl ω ≠ wl ω' := fun h => hne (wl_inj h)
      by_cases hlen : (wl ω).length = (wl ω').length
      · obtain ⟨n, c, c', hc, hc', hcc⟩ := exists_diff hlen hwl
        have hn : n < D := by
          have := (List.getElem?_eq_some_iff.1 hc).1
          have := wl_length ω; omega
        exact sep _ _ (I2 p p' ω ω' ⟨n, hn⟩ c c' hc hc' hcc) heq.symm
      · exact sep _ _ (I1 p p' ω ω' hlen) heq.symm
    let Big := (Finset.univ : Finset (WIdx D)).biUnion Img
    let Tri : Finset V' := {β E0, β E1, β E2}
    have hTri : Tri.card = 3 := Finset.card_eq_three.2 ⟨_, _, _, I7, I8, I9, rfl⟩
    have hBT : Disjoint Big Tri := by
      rw [Finset.disjoint_left]
      intro x hx hxT
      obtain ⟨ω, -, hxω⟩ := Finset.mem_biUnion.1 hx
      obtain ⟨p, -, rfl⟩ := Finset.mem_image.1 hxω
      simp only [Tri, Finset.mem_insert, Finset.mem_singleton] at hxT
      rcases hxT with h | h | h
      · exact I4 p ω h
      · exact I5 p ω h
      · exact I6 p ω h
    have hBig : Big.card = ∑ ω, (Img ω).card :=
      Finset.card_biUnion (fun ω _ ω' _ hne => hdisj (Set.mem_univ ω) (Set.mem_univ ω') hne)
    have hsum : Fintype.card (WIdx D) * (Img ω0).card ≤ ∑ ω, (Img ω).card := by
      have := Finset.card_nsmul_le_sum (Finset.univ : Finset (WIdx D)) (fun ω => (Img ω).card)
        (Img ω0).card (fun ω _ => hmin ω (Finset.mem_univ _))
      simpa using this
    have hU : (Big ∪ Tri).card ≤ Fintype.card V' := Finset.card_le_univ _
    rw [Finset.card_union_of_disjoint hBT, hTri, hBig] at hU
    have himg := Finset.card_image_le (s := Img ω0) (f := pt ω0)
    calc ((Img ω0).image (pt ω0)).card * Fintype.card (WIdx D) + 3
        ≤ (Img ω0).card * Fintype.card (WIdx D) + 3 := by gcongr
      _ ≤ ∑ ω, (Img ω).card + 3 := by rw [mul_comm]; omega
      _ ≤ Fintype.card V' := hU
      _ ≤ k := hcard

lemma pfdmDec_mono {Y C : Type*} {S : Spec Y C} {k k' : ℕ} (h : PFDMDec S k) (hk : k ≤ k') :
    PFDMDec S k' := by
  obtain ⟨V', hf, F', hd, hc, hs⟩ := h
  exact ⟨V', hf, F', hd, hc.trans hk, hs⟩

/-- **Theorem B (threshold form, machine-checked).** Let `T = |WIdx D| = 2^{D+1} - 1` and
`P_max = |PIdx m| = Σ_{t ≤ m} 3^t`. If `𝓕 = L(N)` is non-empty and `T > P_max + 1`, then
`h(𝓕) ≤ K` iff `F_N` has a deterministic output simulator with `≤ K·T + P_max + 2` states. -/
theorem thmB (hF : ∃ p, Acc N m p) (hT : Fintype.card (PIdx m) + 1 < Fintype.card (WIdx D))
    (K : ℕ) :
    (∃ H : Finset (Fin m → Bool), (∀ p, Acc N m p → ∃ σ ∈ H, Hits σ p) ∧ H.card ≤ K) ↔
      PFDMDec (FB N m D).toSpec (K * Fintype.card (WIdx D) + Fintype.card (PIdx m) + 2) := by
  constructor
  · rintro ⟨H, hH, hK⟩
    have hne : H.Nonempty := by
      obtain ⟨p, hp⟩ := hF
      obtain ⟨σ, hσ, -⟩ := hH p hp
      exact ⟨σ, hσ⟩
    refine pfdmDec_mono (upper (D := D) H hH hne) ?_
    have : H.card * Fintype.card (WIdx D) ≤ K * Fintype.card (WIdx D) :=
      Nat.mul_le_mul_right _ hK
    omega
  · intro h
    obtain ⟨H, hH, hc⟩ := lower _ h
    refine ⟨H, hH, ?_⟩
    by_contra hlt
    push_neg at hlt
    have : (K + 1) * Fintype.card (WIdx D) ≤ H.card * Fintype.card (WIdx D) :=
      Nat.mul_le_mul_right _ hlt
    rw [add_mul, one_mul] at this
    omega

/-- Both bounds of Theorem B for a minimum hitting set size `h`:
`h·T + 3 ≤ min(F_N) ≤ h·T + P_max + 2` (phrased with `PFDMDec`). -/
theorem thmB_bounds (hF : ∃ p, Acc N m p) (H : Finset (Fin m → Bool))
    (hH : ∀ p, Acc N m p → ∃ σ ∈ H, Hits σ p)
    (hmin : ∀ H' : Finset (Fin m → Bool), (∀ p, Acc N m p → ∃ σ ∈ H', Hits σ p) →
      H.card ≤ H'.card) :
    PFDMDec (FB N m D).toSpec (H.card * Fintype.card (WIdx D) + Fintype.card (PIdx m) + 2) ∧
    ∀ k, PFDMDec (FB N m D).toSpec k → H.card * Fintype.card (WIdx D) + 3 ≤ k := by
  refine ⟨?_, fun k hk => ?_⟩
  · have hne : H.Nonempty := by
      obtain ⟨p, hp⟩ := hF
      obtain ⟨σ, hσ, -⟩ := hH p hp
      exact ⟨σ, hσ⟩
    exact pfdmDec_mono (upper (D := D) H hH hne) (by omega)
  · obtain ⟨H', hH', hc⟩ := lower k hk
    have := Nat.mul_le_mul_right (Fintype.card (WIdx D)) (hmin H' hH')
    omega

end ThmB

#print axioms ThmB.lower
#print axioms ThmB.thmB
#print axioms ThmB.thmB_bounds
