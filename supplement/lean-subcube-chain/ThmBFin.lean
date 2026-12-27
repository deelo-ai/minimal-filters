import EndToEnd

/-!
# The finite input filter

`FB N m D` is defined on the vertex type `Vx Q m D`, whose depth indices are natural numbers, so
it is formally infinite. Here we restrict it to the vertices of depth `≤ m` (prefix phase) and
`≤ D` (trie phase) with `Filter.restrict` from the repo, show this set is closed under the
transitions and contains the initial states, conclude (`FBfin_toSpec`) that the restricted filter
has *the same specification*, and show the restricted vertex type is finite when `Q` is.
The end-to-end theorem is then restated for this finite filter (`tiling_iff_pfdm_fin`).
-/

namespace ThmB

open Pfdm Pfdm.Filter Vx

set_option linter.unusedSectionVars false

variable {Q : Type} {m D : ℕ}

/-- The vertices of the paper's finite filter. -/
def Valid (m D : ℕ) : Vx Q m D → Prop
  | clk t => t ≤ m
  | z t _ => t ≤ m
  | tok t _ _ _ => t ≤ m
  | lam e => e ≤ D
  | lit e _ _ => e ≤ D
  | reg e _ _ => e ≤ D
  | sink _ => True

theorem step_valid {N : NFA Q} {v w : Vx Q m D} {y : Obs m D} (h : Step N m D v y w)
    (_ : Valid m D v) : Valid m D w := by
  cases h <;> simp only [Valid] at * <;> omega

theorem V0_valid' {N : NFA Q} {v : Vx Q m D} (h : v ∈ (FB N m D).V0) : Valid m D v := by
  rcases h with rfl | ⟨q, -, rfl⟩ <;> simp [Valid]

/-- `F_N` on its valid (finitely many, if `Q` is finite) vertices. -/
def FBfin (N : NFA Q) (m D : ℕ) : Filter {v : Vx Q m D // Valid m D v} (Obs m D) (Option Bool) :=
  (FB N m D).restrict (Valid m D)

theorem FBfin_toSpec (N : NFA Q) : (FBfin N m D).toSpec = (FB N m D).toSpec :=
  Filter.restrict_toSpec (fun _ h => V0_valid' h) (fun _ _ _ h hv => step_valid h hv)

/-- An injective code of the valid vertices into a finite type. -/
def vcode : {v : Vx Q m D // Valid m D v} →
    Fin 7 × Fin (m + D + 1) × Option Q × Option (Fin m) × Option (Fin D) × Bool
  | ⟨clk t, h⟩ => (0, ⟨t, by simp only [Valid] at h; omega⟩, none, none, none, false)
  | ⟨z t q, h⟩ => (1, ⟨t, by simp only [Valid] at h; omega⟩, some q, none, none, false)
  | ⟨tok t q i a, h⟩ => (2, ⟨t, by simp only [Valid] at h; omega⟩, some q, some i, none, a)
  | ⟨lam e, h⟩ => (3, ⟨e, by simp only [Valid] at h; omega⟩, none, none, none, false)
  | ⟨lit e i b, h⟩ => (4, ⟨e, by simp only [Valid] at h; omega⟩, none, some i, none, b)
  | ⟨reg e j c, h⟩ => (5, ⟨e, by simp only [Valid] at h; omega⟩, none, none, some j, c)
  | ⟨sink b, _⟩ => (6, 0, none, none, none, b)

theorem vcode_inj : Function.Injective (vcode (Q := Q) (m := m) (D := D)) := by
  rintro ⟨v, hv⟩ ⟨w, hw⟩ h
  cases v <;> cases w <;> simp_all [vcode, Fin.ext_iff]

instance [Finite Q] : Finite {v : Vx Q m D // Valid m D v} := Finite.of_injective _ vcode_inj

end ThmB

namespace EndToEnd

open SubcubeHit TilingN1 ThmB Pfdm

/-- **End-to-end reduction with a finite input filter.** Same statement as `tiling_iff_pfdm`,
for the restriction `FBfin N m D` of `F_N` to its valid vertices (a finite type when `Q` is). -/
theorem tiling_iff_pfdm_fin (I : Inst) {Q : Type} (N : NFA Q)
    (e : Coord (AB I) (Jb I) ≃ Fin m)
    (hN : ∀ p : Fin m → Option Bool, Acc N m p ↔ p ∘ e ∈ family I)
    (D : ℕ) (hT : Fintype.card (PIdx m) + 1 < Fintype.card (WIdx D)) :
    Tiling I ↔
      PFDMDec (FBfin N m D).toSpec
        (budget I * Fintype.card (WIdx D) + Fintype.card (PIdx m) + 2) := by
  rw [FBfin_toSpec]; exact tiling_iff_pfdm I N e hN D hT

end EndToEnd

#print axioms ThmB.FBfin_toSpec
#print axioms ThmB.vcode_inj
#print axioms EndToEnd.tiling_iff_pfdm_fin
