import ThmBDefs

/-!
# Theorem B, part 2: upper bound `min(F_N) ≤ P_max + h·T + 2`

A hitting set `H` of `𝓕 = L(N)` gives a closed monochromatic cover of `F_N` with members
* `S(w)` for every prefix string `w` of length `≤ m` (`P_max = Σ_{t ≤ m} 3^t` of them),
* `M_{σ,v} = {λ_{|v|}} ∪ {ℓ(|v|, i, σ_i)} ∪ {reg(|v|, j, v_j)}` for `σ ∈ H` and words `v` of
  length `≤ D` (`T = Σ_{e ≤ D} 2^e` of them per `σ`),
* `{o₀}` and `{o₁}`,
and `pfdmDec_of_cover` (sso-hard, `SSOCover.lean`) turns it into a deterministic simulator.
-/

namespace ThmB

open Pfdm Pfdm.Filter SubcubeHit Obs Vx

set_option linter.unusedSectionVars false
set_option linter.deprecated false

variable {Q : Type} {N : NFA Q} {m D : ℕ}

/-- prefix strings of length `≤ m` -/
abbrev PIdx (m : ℕ) := Σ t : Fin (m + 1), (Fin t.val → Option Bool)
/-- words of length `≤ D` -/
abbrev WIdx (D : ℕ) := Σ e : Fin (D + 1), (Fin e.val → Bool)

def pl (π : PIdx m) : List (Option Bool) := List.ofFn π.2
def wl (ω : WIdx D) : List Bool := List.ofFn ω.2

lemma pl_length (π : PIdx m) : (pl π).length ≤ m := by
  simp [pl]; omega
lemma wl_length (ω : WIdx D) : (wl ω).length ≤ D := by
  simp [wl]; omega

lemma exists_pidx (l : List (Option Bool)) (hl : l.length ≤ m) : ∃ π : PIdx m, pl π = l :=
  ⟨⟨⟨l.length, by omega⟩, fun i => l[i.val]⟩, List.ofFn_getElem⟩

lemma exists_widx (l : List Bool) (hl : l.length ≤ D) : ∃ ω : WIdx D, wl ω = l :=
  ⟨⟨⟨l.length, by omega⟩, fun i => l[i.val]⟩, List.ofFn_getElem⟩

lemma wl_inj {ω ω' : WIdx D} (h : wl ω = wl ω') : ω = ω' := by
  obtain ⟨⟨e, he⟩, f⟩ := ω
  obtain ⟨⟨e', he'⟩, f'⟩ := ω'
  have hl := congrArg List.length h
  simp [wl] at hl
  subst hl
  have : f = f' := List.ofFn_injective h
  subst this; rfl

lemma card_WIdx : Fintype.card (WIdx D) = ∑ e ∈ Finset.range (D + 1), 2 ^ e := by
  rw [Fintype.card_sigma]
  simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  exact Fin.sum_univ_eq_sum_range (fun e => 2 ^ e) (D + 1)

lemma card_PIdx : Fintype.card (PIdx m) = ∑ t ∈ Finset.range (m + 1), 3 ^ t := by
  rw [Fintype.card_sigma]
  simp only [Fintype.card_fun, Fintype.card_option, Fintype.card_bool, Fintype.card_fin]
  exact Fin.sum_univ_eq_sum_range (fun t => 3 ^ t) (m + 1)

/-- The trie member `M_{σ, v}`. -/
def Mset (σ : Fin m → Bool) (v : List Bool) : Set (Vx Q m D) :=
  {u | u = lam v.length ∨ (∃ i, u = lit v.length i (σ i)) ∨
        ∃ (j : Fin D) (c : Bool), v[j.val]? = some c ∧ u = reg v.length j c}

abbrev Idx (H : Finset (Fin m → Bool)) (D : ℕ) := PIdx m ⊕ (↥H × WIdx D) ⊕ Bool

variable (N)

def Wf (H : Finset (Fin m → Bool)) : Idx H D → Set (Vx Q m D)
  | Sum.inl π => (FB N m D).reach (pre (pl π))
  | Sum.inr (Sum.inl x) => Mset x.1.1 (wl x.2)
  | Sum.inr (Sum.inr b) => {sink b}

def oF (H : Finset (Fin m → Bool)) : Idx H D → Option Bool
  | Sum.inl _ => none
  | Sum.inr (Sum.inl _) => none
  | Sum.inr (Sum.inr b) => some b

variable {N}

lemma post_iff (S : Set (Vx Q m D)) (y : Obs m D) (u : Vx Q m D) :
    u ∈ (FB N m D).post S y ↔ ∃ v ∈ S, Step N m D v y u := Iff.rfl

lemma prefC_of_mem {π : PIdx m} {u : Vx Q m D} (hu : u ∈ (FB N m D).reach (pre (pl π))) :
    PrefC (pl π).length (N.run (pl π)) (pl π) u :=
  (reach_pre (pl π) (pl_length π) u).1 hu

theorem closed_ex (H : Finset (Fin m → Bool)) (hH : ∀ p, Acc N m p → ∃ σ ∈ H, Hits σ p)
    (hne : H.Nonempty) (i : Idx H D) (y : Obs m D) :
    ∃ j, (FB N m D).post (Wf N H i) y ⊆ Wf N H j := by
  classical
  rcases i with π | ⟨⟨σ, hσH⟩, ω⟩ | b
  · -- prefix members
    set l := pl π with hlπ
    have hl : l.length ≤ m := pl_length π
    obtain ⟨t, ht⟩ : ∃ t, l.length = t := ⟨_, rfl⟩
    have hmem : ∀ u : Vx Q m D, u ∈ Wf N (D := D) H (Sum.inl π) → PrefC t (N.run l) l u := by
      intro u hu; rw [← ht]; exact prefC_of_mem hu
    rcases y with x | _ | _ | i | j | e
    · by_cases hlt : t < m
      · obtain ⟨π', hπ'⟩ := exists_pidx (m := m) (l ++ [x]) (by simp; omega)
        refine ⟨Sum.inl π', ?_⟩
        intro u hu
        show u ∈ (FB N m D).reach (pre (pl π'))
        rw [hπ']
        simp only [pre, List.map_append, List.map_cons, List.map_nil]
        rw [mem_reach_snoc]
        exact hu
      · refine ⟨Sum.inl π, ?_⟩
        rintro u ⟨v, hv, hst⟩
        rcases hmem v hv with rfl | ⟨q, hq, rfl⟩ | ⟨q, hq, i, a, hi, rfl⟩ <;>
          cases hst <;> omega
    · by_cases htm : t = m
      · subst htm
        let p : Fin t → Option Bool := fun i => l[i.val]'(by omega)
        have hpl : List.ofFn p = l := by
          apply List.ext_getElem (by simp [ht]); intro n h1 h2; simp [p]
        have hσex : ∃ σ ∈ H, ∀ (i : Fin t) (a : Bool), N.AccL l → l[i.val]? = some (some a) →
            σ i = a := by
          by_cases hacc : N.AccL l
          · have hA : Acc N t p := by unfold Acc; rw [hpl]; exact hacc
            obtain ⟨σ, hσ, hhit⟩ := hH p hA
            refine ⟨σ, hσ, fun i a _ hi => ?_⟩
            have hpi : p i = some a := by
              simp only [p]
              rw [List.getElem?_eq_getElem (by omega)] at hi
              simpa using hi
            rcases hhit i with h | h <;> rw [hpi] at h
            · cases h
            · exact (Option.some.inj h).symm
          · obtain ⟨σ, hσ⟩ := hne
            exact ⟨σ, hσ, fun _ _ h => absurd h hacc⟩
        obtain ⟨σ, hσ, hσp⟩ := hσex
        obtain ⟨ω0, hω0⟩ := exists_widx (D := D) [] (by simp)
        refine ⟨Sum.inr (Sum.inl (⟨σ, hσ⟩, ω0)), ?_⟩
        rintro u ⟨v, hv, hst⟩
        show u ∈ Mset σ (wl ω0)
        rw [hω0]
        rcases hmem v hv with rfl | ⟨q, hq, rfl⟩ | ⟨q, hq, i, a, hi, rfl⟩
        · cases hst; left; rfl
        · cases hst
        · cases hst with
          | tok_hash hf =>
            right; left
            refine ⟨i, ?_⟩
            rw [hσp i a ⟨q, hq, hf⟩ hi]; rfl
      · refine ⟨Sum.inl π, ?_⟩
        rintro u ⟨v, hv, hst⟩
        rcases hmem v hv with rfl | ⟨q, hq, rfl⟩ | ⟨q, hq, i, a, hi, rfl⟩ <;>
          cases hst <;> exact absurd rfl htm
    · refine ⟨Sum.inr (Sum.inr true), ?_⟩
      rintro u ⟨v, hv, hst⟩
      rcases hmem v hv with rfl | ⟨q, hq, rfl⟩ | ⟨q, hq, i, a, hi, rfl⟩ <;> cases hst
      rfl
    all_goals
      refine ⟨Sum.inl π, ?_⟩
      rintro u ⟨v, hv, hst⟩
      rcases hmem v hv with rfl | ⟨q, hq, rfl⟩ | ⟨q, hq, i, a, hi, rfl⟩ <;> cases hst
  · -- trie members
    set v := wl ω with hvω
    have hvD : v.length ≤ D := wl_length ω
    obtain ⟨e, he⟩ : ∃ e, v.length = e := ⟨_, rfl⟩
    have hmem : ∀ u : Vx Q m D, u ∈ Wf N H (Sum.inr (Sum.inl (⟨σ, hσH⟩, ω))) →
        u = lam e ∨ (∃ i, u = lit e i (σ i)) ∨
          ∃ (j : Fin D) (c : Bool), v[j.val]? = some c ∧ u = reg e j c := by
      intro u hu; rw [← he]; exact hu
    rcases y with x | _ | _ | i | j | e'
    · rcases x with _ | c
      · refine ⟨Sum.inr (Sum.inr true), ?_⟩
        rintro u ⟨w, hw, hst⟩
        rcases hmem w hw with rfl | ⟨i, rfl⟩ | ⟨j, c, hj, rfl⟩ <;> cases hst
      · by_cases hlt : e < D
        · obtain ⟨ω', hω'⟩ := exists_widx (D := D) (v ++ [c]) (by simp; omega)
          refine ⟨Sum.inr (Sum.inl (⟨σ, hσH⟩, ω')), ?_⟩
          rintro u ⟨w, hw, hst⟩
          show u ∈ Mset σ (wl ω')
          rw [hω']
          simp only [Mset, Set.mem_setOf_eq, List.length_append, List.length_cons,
            List.length_nil, he]
          rcases hmem w hw with rfl | ⟨i, rfl⟩ | ⟨j, c', hj, rfl⟩
          · cases hst with
            | lam_s _ _ => left; rfl
            | lam_reg _ hlt' =>
              right; right
              refine ⟨_, c, ?_, rfl⟩
              simp [← he]
          · cases hst with
            | lit_s _ _ => right; left; exact ⟨i, rfl⟩
          · cases hst with
            | reg_s _ _ =>
              right; right
              have hj' : j.val < v.length := by
                by_contra hc; push_neg at hc
                rw [List.getElem?_eq_none hc] at hj; exact absurd hj (by simp)
              refine ⟨j, c', ?_, rfl⟩
              rw [List.getElem?_append_left hj']; exact hj
        · refine ⟨Sum.inr (Sum.inr true), ?_⟩
          rintro u ⟨w, hw, hst⟩
          rcases hmem w hw with rfl | ⟨i, rfl⟩ | ⟨j, c, hj, rfl⟩ <;> cases hst <;> omega
    · refine ⟨Sum.inr (Sum.inr true), ?_⟩
      rintro u ⟨w, hw, hst⟩
      rcases hmem w hw with rfl | ⟨i, rfl⟩ | ⟨j, c, hj, rfl⟩ <;> cases hst
    · refine ⟨Sum.inr (Sum.inr false), ?_⟩
      rintro u ⟨w, hw, hst⟩
      rcases hmem w hw with rfl | ⟨i, rfl⟩ | ⟨j, c, hj, rfl⟩ <;> cases hst
      rfl
    · refine ⟨Sum.inr (Sum.inr (σ i)), ?_⟩
      rintro u ⟨w, hw, hst⟩
      rcases hmem w hw with rfl | ⟨i', rfl⟩ | ⟨j, c, hj, rfl⟩ <;> cases hst
      rfl
    · refine ⟨Sum.inr (Sum.inr (v[j.val]?.getD false)), ?_⟩
      rintro u ⟨w, hw, hst⟩
      rcases hmem w hw with rfl | ⟨i', rfl⟩ | ⟨j', c, hj, rfl⟩ <;> cases hst
      simp only [hj, Option.getD_some]; rfl
    · refine ⟨Sum.inr (Sum.inr (decide (e'.val = e))), ?_⟩
      rintro u ⟨w, hw, hst⟩
      rcases hmem w hw with rfl | ⟨i', rfl⟩ | ⟨j', c, hj, rfl⟩ <;> cases hst
      rfl
  · refine ⟨Sum.inr (Sum.inr b), ?_⟩
    rintro u ⟨w, hw, hst⟩
    have : w = sink b := hw
    subst this
    cases hst

theorem mono_ok (H : Finset (Fin m → Bool)) :
    ∀ i, ∀ v ∈ Wf N H i, col m D v = oF (D := D) H i := by
  rintro (π | ⟨⟨σ, hσH⟩, ω⟩ | b) v hv
  · rcases prefC_of_mem hv with rfl | ⟨q, hq, rfl⟩ | ⟨q, hq, i, a, hi, rfl⟩ <;> rfl
  · rcases hv with rfl | ⟨i, rfl⟩ | ⟨j, c, hj, rfl⟩ <;> rfl
  · have : v = sink b := hv
    subst this; rfl

/-- **Theorem B, upper bound.** -/
theorem upper (H : Finset (Fin m → Bool)) (hH : ∀ p, Acc N m p → ∃ σ ∈ H, Hits σ p)
    (hne : H.Nonempty) :
    PFDMDec (FB N m D).toSpec
      (Fintype.card (PIdx m) + H.card * Fintype.card (WIdx D) + 2) := by
  classical
  have hcl := closed_ex (D := D) H hH hne
  choose hf hhf using hcl
  let K : ClosedCover (FB N m D) (col m D) (Idx H D) :=
    { W := Wf N H
      i0 := Sum.inl ⟨0, Fin.elim0⟩
      h := hf
      o := oF H
      init := by
        intro v hv
        show v ∈ (FB N m D).reach (pre (pl (⟨0, Fin.elim0⟩ : PIdx m)))
        simpa [pl, pre] using hv
      mono := mono_ok H
      closed := hhf }
  apply pfdmDec_of_cover (FB N m D) (col m D) (fun v => rfl)
  refine ⟨Idx H D, inferInstance, ?_, ⟨K⟩⟩
  simp [Idx, Fintype.card_sum, Fintype.card_prod, Fintype.card_coe]
  ring_nf; omega

end ThmB

#print axioms ThmB.upper
