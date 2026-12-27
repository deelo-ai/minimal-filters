import EndToEnd

/-!
# `F_N` is SSO, and the two-colour version (via sso-hard's Lemma 7.1, `compress_iff`)

* `FB_sso` : every reached set `V_{F_N}(s)` is monochromatic, for every NFA `N` (no
  hypothesis on `N`).
* `tiling_iff_pfdm2` : the end-to-end equivalence for the **two-colour** SSO filter
  `F² = F2 F_N col` of `SSOCover.lean` (threshold shifted by one).
-/

namespace ThmB

open Pfdm Pfdm.Filter SubcubeHit Obs Vx

set_option linter.unusedSectionVars false
set_option linter.deprecated false

variable {Q : Type} {N : NFA Q} {m D : ℕ}

/-- The shapes of reached sets. -/
def Good (S : Set (Vx Q m D)) : Prop :=
  (∃ w : List (Option Bool), w.length ≤ m ∧ S ⊆ (FB N m D).reach (pre w)) ∨
  (∃ (p : Fin m → Option Bool) (v : List Bool), v.length ≤ D ∧ S ⊆ (FB N m D).reach (str p v)) ∨
  (∃ b, ∀ u ∈ S, u = sink b)

lemma good_mono {S R : Set (Vx Q m D)} (h : S ⊆ R) (hR : Good (N := N) R) : Good (N := N) S := by
  rcases hR with ⟨w, hw, hR⟩ | ⟨p, v, hv, hR⟩ | ⟨b, hR⟩
  · exact Or.inl ⟨w, hw, h.trans hR⟩
  · exact Or.inr (Or.inl ⟨p, v, hv, h.trans hR⟩)
  · exact Or.inr (Or.inr ⟨b, fun u hu => hR u (h hu)⟩)

lemma good_empty {S : Set (Vx Q m D)} (h : ∀ u ∈ S, False) : Good (N := N) S :=
  Or.inr (Or.inr ⟨false, fun u hu => (h u hu).elim⟩)

lemma post_mono' {S R : Set (Vx Q m D)} (h : S ⊆ R) (y : Obs m D) :
    (FB N m D).post S y ⊆ (FB N m D).post R y := by
  rintro u ⟨v, hv, hy⟩; exact ⟨v, h hv, hy⟩

lemma good_post_pre (w : List (Option Bool)) (hw : w.length ≤ m) (y : Obs m D) :
    Good (N := N) ((FB N m D).post ((FB N m D).reach (pre w)) y) := by
  have hpost : ∀ u, u ∈ (FB N m D).post ((FB N m D).reach (pre w)) y ↔
      u ∈ (FB N m D).reach (pre w ++ [y]) := fun u => (mem_reach_snoc _ _ _).symm
  obtain ⟨t, ht⟩ : ∃ t, w.length = t := ⟨_, rfl⟩
  have hmem : ∀ v : Vx Q m D, v ∈ (FB N m D).reach (pre w) → PrefC t (N.run w) w v := by
    intro v hv; rw [← ht]; exact (reach_pre w hw v).1 hv
  rcases y with x | _ | _ | i | j | e
  · by_cases hlt : t < m
    · refine Or.inl ⟨w ++ [x], by simp; omega, fun u hu => ?_⟩
      have := (hpost u).1 hu
      simpa [pre] using this
    · apply good_empty
      rintro u ⟨v, hv, hst⟩
      rcases hmem v hv with rfl | ⟨q, hq, rfl⟩ | ⟨q, hq, i, a, hi, rfl⟩ <;> cases hst <;> omega
  · by_cases htm : t = m
    · subst htm
      let p : Fin t → Option Bool := fun i => w[i.val]'(by omega)
      have hpl : List.ofFn p = w := by
        apply List.ext_getElem (by simp [ht]); intro n h1 h2; simp [p]
      refine Or.inr (Or.inl ⟨p, [], by simp, fun u hu => ?_⟩)
      have := (hpost u).1 hu
      simpa [str, hpl] using this
    · apply good_empty
      rintro u ⟨v, hv, hst⟩
      rcases hmem v hv with rfl | ⟨q, hq, rfl⟩ | ⟨q, hq, i, a, hi, rfl⟩ <;>
        cases hst <;> exact htm rfl
  · refine Or.inr (Or.inr ⟨true, ?_⟩)
    rintro u ⟨v, hv, hst⟩
    rcases hmem v hv with rfl | ⟨q, hq, rfl⟩ | ⟨q, hq, i, a, hi, rfl⟩ <;> cases hst
    rfl
  all_goals
    apply good_empty
    rintro u ⟨v, hv, hst⟩
    rcases hmem v hv with rfl | ⟨q, hq, rfl⟩ | ⟨q, hq, i, a, hi, rfl⟩ <;> cases hst

lemma good_post_str (p : Fin m → Option Bool) (v : List Bool) (hv : v.length ≤ D)
    (y : Obs m D) : Good (N := N) ((FB N m D).post ((FB N m D).reach (str p v)) y) := by
  have hpost : ∀ u, u ∈ (FB N m D).post ((FB N m D).reach (str p v)) y ↔
      u ∈ (FB N m D).reach (str p v ++ [y]) := fun u => (mem_reach_snoc _ _ _).symm
  obtain ⟨e, he⟩ : ∃ e, v.length = e := ⟨_, rfl⟩
  have hmem : ∀ w : Vx Q m D, w ∈ (FB N m D).reach (str p v) →
      w = lam e ∨ (∃ (i : Fin m) (b : Bool), Acc N m p ∧ p i = some b ∧ w = lit e i b) ∨
        (∃ (j : Fin D) (c : Bool), v[j.val]? = some c ∧ w = reg e j c) := by
    intro w hw; rw [← he]; exact (reach_str p v hv w).1 hw
  rcases y with x | _ | _ | i | j | e'
  · rcases x with _ | c
    · apply good_empty
      rintro u ⟨w, hw, hst⟩
      rcases hmem w hw with rfl | ⟨i, b, _, _, rfl⟩ | ⟨j, c, _, rfl⟩ <;> cases hst
    · by_cases hlt : e < D
      · refine Or.inr (Or.inl ⟨p, v ++ [c], by simp; omega, fun u hu => ?_⟩)
        have := (hpost u).1 hu
        have hstr : str (D := D) p (v ++ [c]) = str p v ++ [Obs.s (some c)] := by simp [str]
        rw [hstr]; exact this
      · apply good_empty
        rintro u ⟨w, hw, hst⟩
        rcases hmem w hw with rfl | ⟨i, b, _, _, rfl⟩ | ⟨j, c, _, rfl⟩ <;> cases hst <;> omega
  · apply good_empty
    rintro u ⟨w, hw, hst⟩
    rcases hmem w hw with rfl | ⟨i, b, _, _, rfl⟩ | ⟨j, c, _, rfl⟩ <;> cases hst
  · exact Or.inr (Or.inr ⟨false, fun u hu => reach_strK hv u ((hpost u).1 hu)⟩)
  · refine Or.inr (Or.inr ⟨(p i).getD false, fun u hu => ?_⟩)
    obtain ⟨b, hb, rfl⟩ := reach_q hv i u ((hpost u).1 hu)
    rw [hb]; rfl
  · refine Or.inr (Or.inr ⟨(v[j.val]?).getD false, fun u hu => ?_⟩)
    obtain ⟨c, hc, rfl⟩ := reach_rho hv j u ((hpost u).1 hu)
    rw [hc]; rfl
  · exact Or.inr (Or.inr ⟨_, fun u hu => reach_kap hv e' u ((hpost u).1 hu)⟩)

lemma good_post {S : Set (Vx Q m D)} (hS : Good (N := N) S) (y : Obs m D) :
    Good (N := N) ((FB N m D).post S y) := by
  rcases hS with ⟨w, hw, hR⟩ | ⟨p, v, hv, hR⟩ | ⟨b, hR⟩
  · exact good_mono (post_mono' hR y) (good_post_pre w hw y)
  · exact good_mono (post_mono' hR y) (good_post_str p v hv y)
  · apply good_empty
    rintro u ⟨w, hw, hst⟩
    rw [hR w hw] at hst
    cases hst

lemma good_reach (s : List (Obs m D)) : Good (N := N) ((FB N m D).reach s) := by
  induction s using List.reverseRecOn with
  | nil => exact Or.inl ⟨[], by simp, fun u hu => by simpa [pre] using hu⟩
  | append_singleton s y ih =>
    rw [reach_concat]; exact good_post ih y

/-- **`F_N` is SSO.** -/
theorem FB_sso : SSO (FB N m D) (col m D) := by
  intro s u hu v hv
  rcases good_reach (N := N) s with ⟨w, hw, hR⟩ | ⟨p, v', hv', hR⟩ | ⟨b, hR⟩
  · have h1 := (reach_pre w hw u).1 (hR hu)
    have h2 := (reach_pre w hw v).1 (hR hv)
    rcases h1 with rfl | ⟨_, _, rfl⟩ | ⟨_, _, _, _, _, rfl⟩ <;>
      rcases h2 with rfl | ⟨_, _, rfl⟩ | ⟨_, _, _, _, _, rfl⟩ <;> rfl
  · rw [col_str hv' u (hR hu), col_str hv' v (hR hv)]
  · rw [hR u hu, hR v hv]

theorem FB_singleColour : SingleColour (FB N m D) (col m D) := fun _ => rfl

end ThmB

namespace EndToEnd

open SubcubeHit TilingN1 ThmB Pfdm

/-- **End to end, two colours.** The filter `F² = F2 F_N col` is SSO with two colours
(`F2_sso`), and `I` has a tiling iff `F²` has a deterministic output simulator with at most
`K·T + P_max + 3` states. -/
theorem tiling_iff_pfdm2 (I : Inst) {Q : Type} {m : ℕ} (N : NFA Q)
    (e : Coord (AB I) (Jb I) ≃ Fin m)
    (hN : ∀ p : Fin m → Option Bool, Acc N m p ↔ p ∘ e ∈ family I)
    (D : ℕ) (hT : Fintype.card (PIdx m) + 1 < Fintype.card (WIdx D)) :
    Tiling I ↔
      PFDMDec (F2 (FB N m D) (col m D)).toSpec
        (budget I * Fintype.card (WIdx D) + Fintype.card (PIdx m) + 2 + 1) := by
  rw [tiling_iff_pfdm I N e hN D hT]
  exact (compress_iff FB_singleColour FB_sso ⟨_, Or.inl rfl⟩ _).symm

theorem F2_FB_sso {Q : Type} {m D : ℕ} (N : NFA Q) :
    SSO (F2 (FB N m D) (col m D)) col2 := F2_sso FB_sso

end EndToEnd

#print axioms ThmB.FB_sso
#print axioms EndToEnd.tiling_iff_pfdm2
#print axioms EndToEnd.F2_FB_sso
