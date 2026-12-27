import Headline
import ExtraMod

/-!
# The final filter is acyclic; non-vacuity of the headline

* `FX_acyclic`, `F2_acyclic`, `final_acyclic` : every filter in the chain is acyclic (no cycle
  in the transition graph, `Bin.Acyclic` of lean-bin), via explicit rank functions and
  lean-bin's `bin_acyclic`.
* `rawTiny`, `rawBad` : a tileable and an untileable raw instance, so `headline` is used in both
  directions: the final filter of `rawTiny` has a simulator with `≤ finalK` states, that of
  `rawBad` has none.
-/

namespace Headline

open SubcubeHit TilingN1 ThmB Pfdm EndToEnd LemmaN2 Machine Bin

lemma acyclic_of_rank {V Y C : Type*} (F : Filter V Y C) (r : V → ℕ)
    (h : ∀ u w, Edge F u w → r u < r w) : Acyclic F := by
  intro v hv
  have : ∀ u w, Relation.TransGen (Edge F) u w → r u < r w := by
    intro u w huw
    induction huw with
    | single h1 => exact h _ _ h1
    | tail _ h2 ih => exact ih.trans (h _ _ h2)
  exact lt_irrefl _ (this v v hv)

variable {Q : Type} {m D : ℕ}

/-- rank of a vertex of `F_N` -/
def rk0 (m D : ℕ) : Vx Q m D → ℕ
  | .clk t => t
  | .z t _ => t
  | .tok t _ _ _ => t
  | .lam e => m + 1 + e
  | .lit e _ _ => m + 1 + e
  | .reg e _ _ => m + 1 + e
  | .sink _ => m + D + 2

lemma rk0_le (v : {v : Vx Q m D // Valid m D v}) : rk0 m D v.1 ≤ m + D + 2 := by
  obtain ⟨v, hv⟩ := v
  cases v <;> simp only [Valid] at hv <;> simp only [rk0] <;> omega

lemma rk0_step {N : NFA Q} {u w : Vx Q m D} {y : Obs m D} (h : Step N m D u y w)
    (hu : Valid m D u) : rk0 m D u < rk0 m D w := by
  cases h <;> simp only [Valid] at hu <;> simp only [rk0] <;> omega

theorem FBfin_acyclic (N : NFA Q) : Acyclic (FBfin N m D) := by
  refine acyclic_of_rank _ (fun v => rk0 m D v.1) ?_
  rintro u w ⟨y, hy⟩
  exact rk0_step hy u.2

theorem F2_acyclic_of_rank {V Y C : Type*} [DecidableEq C] (F : Filter V Y C) (col : V → C)
    (r : V → ℕ) (B : ℕ) (hB : ∀ v, r v ≤ B) (h : ∀ u w, Edge F u w → r u < r w) :
    Acyclic (F2 F col) := by
  refine acyclic_of_rank _ (fun x => match x with | .inl v => r v | .inr _ => B + 1) ?_
  rintro (u | b) (w | b') ⟨y, hy⟩
  · obtain ⟨y0, hy0, rfl⟩ := hy
    exact h u w ⟨y0, hy0⟩
  · simp only; have := hB u; omega
  · exact absurd hy (Set.notMem_empty _)
  · exact absurd hy (Set.notMem_empty _)

/-- **The final filter is acyclic.** -/
theorem final_acyclic (I : Inst) : Acyclic (finalFilter I) := by
  apply bin_acyclic
  refine F2_acyclic_of_rank _ _ (fun v => rk0 (mX I) (DX I) v.1) (mX I + DX I + 2)
    (fun v => rk0_le v) ?_
  rintro u w ⟨y, hy⟩
  exact rk0_step hy u.2

/-! ### Non-vacuity -/

/-- `1 × 1` grid, one tile: tileable. -/
def rawTiny : Raw := ⟨0, 1, fun _ _ => True, fun _ _ => True, 0⟩

/-- `2 × 2` grid, no horizontal pair allowed: untileable. -/
def rawBad : Raw := ⟨1, 2, fun _ _ => False, fun _ _ => True, 0⟩

theorem rawTiny_yes : PFDMDec (finalFilter rawTiny.toInst).toSpec (finalK rawTiny.toInst) :=
  (headline rawTiny).1 ⟨fun _ _ => (0 : Fin 1), rfl, fun _ _ _ => trivial, fun _ _ _ => trivial⟩

theorem rawBad_no : ¬ PFDMDec (finalFilter rawBad.toInst).toSpec (finalK rawBad.toInst) := by
  rw [← headline]
  rintro ⟨τ, -, hh, -⟩
  exact hh ⟨0, by decide⟩ ⟨0, by decide⟩ (by decide)

end Headline

#print axioms Headline.final_acyclic
#print axioms Headline.FBfin_acyclic
#print axioms Headline.rawTiny_yes
#print axioms Headline.rawBad_no
