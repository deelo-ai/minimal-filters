import Main
import Mathlib.Data.Set.Finite.List

/-!
# Round-3 fix: the two DISJOINT-SEP languages are finite

`sepX_len`: every word of `L₁ ∪ L₀` of the separation instance has length at most `m + D + 3`;
`sepX_finite`: hence both languages are finite sets of words (over a finite alphabet).
So "minimal DFA separation of two disjoint *finite* NFA languages" is machine-checked.
-/

namespace Headline

open SubcubeHit TilingN1 ThmB Pfdm Pfdm.Filter EndToEnd LemmaN2 Machine Bin

/-- along any run, a strictly increasing rank grows by at least the length of the word -/
lemma reaches_rank {V Y C : Type*} (F : Filter V Y C) (r : V → ℕ)
    (h : ∀ u w, Edge F u w → r u < r w) {v u : V} {s : List Y} (hr : F.Reaches v s u) :
    r v + s.length ≤ r u := by
  induction hr with
  | nil => simp
  | cons hy _ ih =>
    have := h _ _ ⟨_, hy⟩
    simp only [List.length_cons]; omega

lemma reach_len {V Y C : Type*} (F : Filter V Y C) (r : V → ℕ) (B : ℕ) (hB : ∀ v, r v ≤ B)
    (h : ∀ u w, Edge F u w → r u < r w) {s : List Y} (hs : (F.reach s).Nonempty) :
    s.length ≤ B := by
  obtain ⟨u, v, -, hr⟩ := hs
  have := reaches_rank F r h hr
  have := hB u; omega

theorem FX_len (I : Inst) {s : List (Obs (mX I) (DX I))} (hs : ((FX I).reach s).Nonempty) :
    s.length ≤ mX I + DX I + 2 :=
  reach_len (FX I) (fun v => rk0 (mX I) (DX I) v.1) _ (fun v => rk0_le v)
    (by rintro u w ⟨y, hy⟩; exact rk0_step hy u.2) hs

/-- **Bounded length.** Every word of `L₁ ∪ L₀` of `sepX I` has length `≤ m + D + 3`. -/
theorem sepX_len (I : Inst) (w : List (Obs (mX I) (DX I) ⊕ Option Bool))
    (hw : w ∈ (sepX I).L1 ∪ (sepX I).L0) : w.length ≤ mX I + DX I + 3 := by
  rcases hw with hw | hw
  · obtain ⟨s, c, rfl, v, hv, -⟩ := (L1_sepOf _ _ w).1 hw
    have := FX_len I ⟨v, hv⟩
    simp; omega
  · obtain ⟨s, c, rfl, v, hv, -⟩ := (L0_sepOf _ _ w).1 hw
    have := FX_len I ⟨v, hv⟩
    simp; omega

/-- **Finiteness.** Both languages of the separation instance are finite. -/
theorem sepX_finite (I : Inst) : (sepX I).L1.Finite ∧ (sepX I).L0.Finite := by
  have hfin := List.finite_length_le (Obs (mX I) (DX I) ⊕ Option Bool) (mX I + DX I + 3)
  exact ⟨hfin.subset fun w hw => sepX_len I w (Or.inl hw),
         hfin.subset fun w hw => sepX_len I w (Or.inr hw)⟩

/-- `MAIN` together with finiteness of the DISJOINT-SEP languages. -/
theorem MAIN' (R : Raw) :
    (R.Tileable ↔ PFDMDec (finalFilter R.toInst).toSpec (finalK R.toInst)) ∧
    Acyclic (finalFilter R.toInst) ∧
    (R.Tileable ↔ SepDec (sepX R.toInst)
      (budget R.toInst * Fintype.card (WIdx (DX R.toInst)) + Fintype.card (PIdx (mX R.toInst)) + 2)) ∧
    (sepX R.toInst).L1 ∩ (sepX R.toInst).L0 = ∅ ∧
    (sepX R.toInst).L1.Finite ∧ (sepX R.toInst).L0.Finite ∧
    (∀ w ∈ (sepX R.toInst).L1 ∪ (sepX R.toInst).L0, w.length ≤ mX R.toInst + DX R.toInst + 3) ∧
    mX R.toInst + DX R.toInst + 3 ≤ 1000 * (R.n + R.d + 1) ^ 2 := by
  obtain ⟨h1, -, -, h4, -, -, h7, h8, -, -⟩ := MAIN R
  refine ⟨h1, h4, h7, h8, (sepX_finite _).1, (sepX_finite _).2, sepX_len _, ?_⟩
  have hm := coords_poly R
  have hX := X_ge_two R
  have hX2 : 4 ≤ X R ^ 2 := by nlinarith
  have : mX R.toInst + DX R.toInst + 3 ≤ 1000 * X R ^ 2 := by unfold DX; nlinarith
  exact this

end Headline

#print axioms Headline.sepX_len
#print axioms Headline.sepX_finite
#print axioms Headline.MAIN'
