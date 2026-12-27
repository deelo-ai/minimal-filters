import Main
/-! REFUTER #3: the shape of `Headline.MAIN` (iff + single-coloured + SSO + acyclic + size bound)
is satisfied by a trivial *classical* "reduction" that decides tileability inside the definition.
Hence MAIN's size/SSO/acyclic/iff conjuncts alone do not certify a reduction; the hardness
content lives entirely in the unformalised computability / running-time of `R ↦ finalFilter R`. -/
namespace Cheat
open Pfdm Pfdm.Filter Bin Headline

open Classical in
noncomputable def cf (P : Prop) : Bool → Bool := fun v => if P then false else v

noncomputable def cheat (P : Prop) : Filter Bool Bit Bool where
  V0 := {false}
  τ u w := if u = false ∧ w = true then {Bit.a} else ∅
  c v := {cf P v}
  c_nonempty v := ⟨_, rfl⟩

lemma reaches_cheat (P : Prop) (v : Bool) (s : List Bit) (u : Bool) :
    (cheat P).Reaches v s u ↔ (s = [] ∧ u = v) ∨ (v = false ∧ s = [Bit.a] ∧ u = true) := by
  induction s generalizing v with
  | nil => rw [reaches_nil_iff]; simp
  | cons y s ih =>
    rw [reaches_cons_iff]
    constructor
    · rintro ⟨w, hy, hw⟩
      simp only [cheat] at hy
      split_ifs at hy with h
      · obtain ⟨rfl, rfl⟩ := h
        rw [Set.mem_singleton_iff] at hy; subst hy
        rcases (ih true).1 hw with ⟨rfl, rfl⟩ | ⟨h1, -, -⟩
        · right; simp
        · simp at h1
      · simp at hy
    · rintro (⟨h, -⟩ | ⟨rfl, h, rfl⟩)
      · simp at h
      · simp only [List.cons.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact ⟨true, by simp [cheat], (ih true).2 (Or.inl ⟨rfl, rfl⟩)⟩

lemma reach_cheat (P : Prop) (s : List Bit) :
    (cheat P).reach s = {u | (s = [] ∧ u = false) ∨ (s = [Bit.a] ∧ u = true)} := by
  ext u
  constructor
  · rintro ⟨v, hv, h⟩
    change v = false at hv
    subst hv
    rcases (reaches_cheat P false s u).1 h with ⟨h1, h2⟩ | ⟨-, h1, h2⟩
    · exact Or.inl ⟨h1, h2⟩
    · exact Or.inr ⟨h1, h2⟩
  · intro h
    refine ⟨false, rfl, (reaches_cheat P false s u).2 ?_⟩
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨h1, h2⟩
    · exact Or.inr ⟨rfl, h1, h2⟩

theorem cheat_single (P : Prop) : SingleColour (cheat P) (cf P) := fun _ => rfl

theorem cheat_sso (P : Prop) : SSO (cheat P) (cf P) := by
  intro s u hu v hv
  rw [reach_cheat] at hu hv
  simp only [Set.mem_setOf_eq] at hu hv
  rcases hu with ⟨h1, rfl⟩ | ⟨h1, rfl⟩ <;> rcases hv with ⟨h2, rfl⟩ | ⟨h2, rfl⟩ <;>
    simp_all

theorem cheat_acyclic (P : Prop) : Acyclic (cheat P) := by
  intro v h
  have key : ∀ x y, Relation.TransGen (Edge (cheat P)) x y → x = false ∧ y = true := by
    intro x y hxy
    induction hxy with
    | single h =>
      obtain ⟨z, hz⟩ := h; simp only [cheat] at hz; split_ifs at hz with hh
      · exact hh
      · simp at hz
    | tail _ h ih =>
      obtain ⟨z, hz⟩ := h; simp only [cheat] at hz; split_ifs at hz with hh
      · exact absurd (ih.2.symm.trans hh.1) (by decide)
      · simp at hz
  have := key v v h; rw [this.1] at this; exact absurd this.2 (by decide)

theorem cheat_iff (P : Prop) : P ↔ PFDMDec (cheat P).toSpec 1 := by
  classical
  constructor
  · intro hP
    let F1 : Filter Unit Bit Bool := ⟨{()}, fun _ _ => Set.univ, fun _ => {false}, fun _ => ⟨_, rfl⟩⟩
    refine ⟨Unit, inferInstance, F1, ⟨⟨(), rfl⟩, fun _ a b h => absurd (Subsingleton.elim a b) h⟩,
      by simp, ?_, ?_⟩
    · intro s _
      refine ⟨(), (), rfl, ?_⟩
      clear * -
      induction s with
      | nil => exact reaches_nil_iff.2 rfl
      | cons y s ih => exact reaches_cons_iff.2 ⟨(), trivial, ih⟩
    · rintro s ⟨u, hu⟩ o ⟨w, -, hw⟩
      refine ⟨u, hu, ?_⟩
      simp only [F1, Set.mem_singleton_iff] at hw
      subst hw
      simp [cheat, cf, hP]
  · intro h
    by_contra hP
    obtain ⟨V', hV', F', hdet, hcard, hsim⟩ := h
    let κ : Bool → List Bit := fun b => if b then [Bit.a] else []
    have hmem : ∀ i, κ i ∈ (cheat P).toSpec.L := by
      intro i; show ((cheat P).reach (κ i)).Nonempty
      rw [reach_cheat]; cases i
      · exact ⟨false, by simp [κ]⟩
      · exact ⟨true, by simp [κ]⟩
    have hout : ∀ i, (cheat P).toSpec.out (κ i) = {i} := by
      intro i; ext o
      show o ∈ (cheat P).out (κ i) ↔ _
      constructor
      · rintro ⟨v, hv, ho⟩
        rw [reach_cheat] at hv
        change o = cf P v at ho
        simp only [cf, hP, if_false] at ho
        subst ho
        cases i <;> simp_all [κ]
      · intro ho
        change o = i at ho
        subst ho
        refine ⟨o, ?_, ?_⟩
        · rw [reach_cheat]; cases o <;> simp [κ]
        · change o = cf P o; simp [cf, hP]
    have hinc : ∀ i j, i ≠ j → (cheat P).toSpec.Incompatible (κ i) (κ j) := by
      intro i j hij
      refine ⟨[], by simpa using hmem i, by simpa using hmem j, ?_⟩
      simp only [List.append_nil, hout]
      ext o; simp; rintro rfl; exact hij
    have := card_le_of_fooling hdet hsim κ hmem hinc
    simp at this; omega

/-- The trivial classical "reduction": same conjunct shape as `Headline.MAIN`
(minus the explicit links to `family`), with a constant-size (2-vertex) filter. -/
theorem TRIVIAL_MAIN (R : Raw) :
    (R.Tileable ↔ PFDMDec (cheat R.Tileable).toSpec 1) ∧
    SingleColour (cheat R.Tileable) (cf R.Tileable) ∧ SSO (cheat R.Tileable) (cf R.Tileable) ∧
    Acyclic (cheat R.Tileable) ∧ Fintype.card Bool ≤ 10 ^ 12 * (R.n + R.d + 1) ^ 13 ∧
    (1 : ℕ) < 2 ^ (200 * (R.n + R.d + 1) ^ 2) :=
  ⟨cheat_iff _, cheat_single _, cheat_sso _, cheat_acyclic _,
   by simp; exact le_trans (by norm_num) (Nat.mul_le_mul_left _ (Nat.one_le_pow _ _ (by omega))),
   Nat.one_lt_two_pow (by positivity)⟩

end Cheat
#print axioms Cheat.TRIVIAL_MAIN
