import BinMod
import Mathlib.Data.Set.Card
namespace Pfdm
open Filter

/-! ### Round 2 additions: acyclicity, determinism, `|V₀|`

`Acyclic F`: the transition graph (an edge `u → w` iff `τ u w ≠ ∅`) has no cycle (self-loops
count as cycles), as in `pfdm.tex` l.415. -/

namespace Bin

/-- The transition graph of a filter. -/
def Edge {V Y C : Type*} (F : Filter V Y C) (u w : V) : Prop := (F.τ u w).Nonempty

/-- A filter is acyclic if its transition graph has no cycle. -/
def Acyclic {V Y C : Type*} (F : Filter V Y C) : Prop :=
  ∀ v, ¬ Relation.TransGen (Edge F) v v

/-- A rank on the copy flag and phase, strictly increased by (B1) and (B4). -/
def rk {n : ℕ} (ι : Bool) (j : Fin (n + 1)) : ℕ := (if ι then n + 1 else 0) + j.val

/-- The invariant relation: every `Bin(G)` path from `[v,ι,j]` to `[v',ι',j']` either projects
to a nonempty `G`-path `v ⇝ v'`, or stays at `v = v'` with strictly larger rank. Nothing leaves
`{X, X'}` back into the phase vertices, and `X'` is a sink. -/
def Rel {V Y C : Type*} (G : Filter V Y C) {n : ℕ} : BV V n → BV V n → Prop
  | .inl (v, ι, j), .inl (v', ι', j') =>
      Relation.TransGen (Edge G) v v' ∨ (v = v' ∧ rk ι j < rk ι' j')
  | .inl _, .inr _ => True
  | .inr x, .inr y => x = false ∧ y = true
  | .inr _, .inl _ => False

variable {V Y C : Type*} {G : Filter V Y C} {n : ℕ} {e : Y → Fin n} {γ0 γ1 : C}

theorem rel_of_edge {u w : BV V n} (h : Edge (bin G e γ0 γ1) u w) : Rel G u w := by
  obtain ⟨x, hx⟩ := h
  rcases u with ⟨v, ι, j⟩ | (_ | _) <;> rcases w with ⟨w, ι', j'⟩ | (_ | _) <;>
    simp only [bin, τB, Set.mem_ofPred_eq, Set.mem_singleton_iff, Set.mem_empty_iff_false] at hx
  · rcases hx with ⟨-, rfl, rfl, hj⟩ | ⟨-, -, -, y, -, hy⟩ | ⟨-, hι, hjn, rfl, rfl, hj0⟩
    · right; refine ⟨rfl, ?_⟩; simp only [rk]; omega
    · left; exact Relation.TransGen.single ⟨y, hy⟩
    · right; refine ⟨rfl, ?_⟩; subst hι; simp only [rk]; simp; omega
  all_goals first | trivial | exact ⟨rfl, rfl⟩

theorem rel_trans {u w z : BV V n} (h1 : Rel G u w) (h2 : Rel G w z) : Rel G u z := by
  rcases u with ⟨v, ι, j⟩ | x <;> rcases w with ⟨w, ι', j'⟩ | y <;>
    rcases z with ⟨z, ι'', j''⟩ | t <;> simp only [Rel] at h1 h2 ⊢
  · rcases h1 with h1 | ⟨rfl, h1⟩ <;> rcases h2 with h2 | ⟨rfl, h2⟩
    · exact Or.inl (h1.trans h2)
    · exact Or.inl h1
    · exact Or.inl h2
    · exact Or.inr ⟨rfl, h1.trans h2⟩
  · obtain ⟨rfl, rfl⟩ := h1; obtain ⟨h, -⟩ := h2; exact absurd h (by decide)

theorem rel_of_transGen {u w : BV V n} (h : Relation.TransGen (Edge (bin G e γ0 γ1)) u w) :
    Rel G u w := by
  induction h with
  | single h => exact rel_of_edge h
  | tail _ h ih => exact rel_trans ih (rel_of_edge h)

/-- **`Bin` preserves acyclicity** (the acyclicity clause of `thm:B`). -/
theorem bin_acyclic (hG : Acyclic G) : Acyclic (bin G e γ0 γ1) := by
  intro u hu
  have := rel_of_transGen hu
  rcases u with ⟨v, ι, j⟩ | x <;> simp only [Rel] at this
  · rcases this with h | ⟨-, h⟩
    · exact hG v h
    · exact lt_irrefl _ h
  · obtain ⟨rfl, h⟩ := this; exact absurd h (by decide)

/-- **`Bin` preserves determinism** (used by the `param` track): if `G` is deterministic and
`e` injective then `Bin(G)` is deterministic. -/
theorem bin_isDeterministic (he : Function.Injective e) (hG : G.IsDeterministic) :
    (bin G e γ0 γ1).IsDeterministic := by
  obtain ⟨⟨v0, hv0⟩, hτ⟩ := hG
  refine ⟨⟨.inl (v0, false, 0), ?_⟩, ?_⟩
  · ext u
    simp only [bin, S, hv0, Set.mem_singleton_iff, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨v, rfl, -, rfl⟩; rfl
    · rintro rfl; exact ⟨v0, rfl, by omega, rfl⟩
  · intro u w1 w2 hne
    refine Set.eq_empty_iff_forall_notMem.mpr fun x ⟨h1, h2⟩ => hne ?_
    rcases u with ⟨v, ι, j⟩ | (_ | _) <;> rcases w1 with ⟨w1, ι1, j1⟩ | (_ | _) <;>
      rcases w2 with ⟨w2, ι2, j2⟩ | (_ | _) <;>
      simp only [bin, τB, Set.mem_ofPred_eq, Set.mem_singleton_iff,
        Set.mem_empty_iff_false] at h1 h2 <;> try rfl
    · rcases h1 with ⟨rfl, rfl, rfl, hj1⟩ | ⟨rfl, rfl, hj1, y1, hy1, hτ1⟩ |
          ⟨rfl, rfl, hn1, rfl, rfl, hj1⟩ <;>
        rcases h2 with ⟨hx, rfl, rfl, hj2⟩ | ⟨hx, rfl, hj2, y2, hy2, hτ2⟩ |
          ⟨hx, -, hn2, rfl, rfl, hj2⟩ <;> try (cases hx)
      · rw [Fin.ext (show j1.val = j2.val by omega)]
      · have : y1 = y2 := he (Fin.ext (hy1.trans hy2.symm))
        subst this
        by_cases hw : w1 = w2
        · subst hw; rw [Fin.ext (show j1.val = j2.val by omega)]
        · exact ((Set.eq_empty_iff_forall_notMem.mp (hτ v w1 w2 hw)) y1 ⟨hτ1, hτ2⟩).elim
      · have := (e y1).isLt; omega
      · have := (e y2).isLt; omega
      · rw [Fin.ext (show j1.val = j2.val by omega)]
    · rcases h1 with ⟨-, -, -, hj1⟩ | ⟨h, -⟩ | ⟨h, -⟩
      · obtain ⟨-, hj2⟩ := h2; have := j1.2; omega
      · obtain ⟨h', -⟩ := h2; rw [h] at h'; cases h'
      · obtain ⟨h', -⟩ := h2; rw [h] at h'; cases h'
    · rcases h2 with ⟨-, -, -, hj2⟩ | ⟨h, -⟩ | ⟨h, -⟩
      · obtain ⟨-, hj1⟩ := h1; have := j2.2; omega
      · obtain ⟨h', -⟩ := h1; rw [h] at h'; cases h'
      · obtain ⟨h', -⟩ := h1; rw [h] at h'; cases h'

/-- **`|V₀^B| = |V₀|`** (literal form of the initial-vertex clause of `thm:B`). -/
theorem bin_V0_ncard : (bin G e γ0 γ1).V0.ncard = G.V0.ncard := by
  rw [bin_V0]
  exact Set.ncard_image_of_injective _ (fun v w h => by simpa using h)

/-- `Bin` uses no colours beyond those of `G` and `γ0, γ1`. -/
theorem bin_colours (u : BV V n) :
    (bin G e γ0 γ1).c u ⊆ (⋃ v, G.c v) ∪ {γ0, γ1} := by
  rcases u with ⟨v, ι, j⟩ | x
  · by_cases hj : j.val = 0
    · simp only [bin, cB, hj, ite_true]
      exact fun o ho => Or.inl (Set.mem_iUnion.mpr ⟨v, ho⟩)
    · simp [bin, cB, hj]
  · simp [bin, cB]

/-- Acyclicity is not vacuous here: a two-vertex acyclic `G` has acyclic `Bin(G)`, and the
self-loop `G1` is cyclic, as is `Bin(G1)`. -/
theorem G1_not_acyclic : ¬ Acyclic G1 := fun h => h () (Relation.TransGen.single ⟨(), trivial⟩)

theorem binG1_not_acyclic : ¬ Acyclic (binFin G1 false true) := by
  intro h
  -- [(),0,0] -a-> [(),0,1] -b-> [(),0,0]  (e () = 0, n = 1)
  have e1 : Edge (binFin G1 false true) (.inl ((), false, 0)) (.inl ((), false, 1)) :=
    ⟨Bit.a, Or.inl ⟨rfl, rfl, rfl, rfl⟩⟩
  have e2 : Edge (binFin G1 false true) (.inl ((), false, 0)) (.inl ((), false, 0)) :=
    ⟨Bit.b, Or.inr (Or.inl ⟨rfl, rfl, rfl, (), by simp, trivial⟩)⟩
  exact h _ (Relation.TransGen.single e2)

/-- An acyclic instance (one vertex, no transitions), so the hypothesis of `bin_acyclic` is
satisfiable and `Acyclic` is not trivially false. -/
def G0 : Filter Unit Unit Bool where
  V0 := {()}
  τ _ _ := ∅
  c _ := {true}
  c_nonempty _ := Set.singleton_nonempty _

theorem G0_acyclic : Acyclic G0 := by
  intro v h
  cases h with
  | single h => exact h.ne_empty rfl
  | tail _ h => exact h.ne_empty rfl

theorem binG0_acyclic : Acyclic (binFin G0 false true) := bin_acyclic G0_acyclic

end Bin

end Pfdm

#print axioms Pfdm.Bin.binG0_acyclic
#print axioms Pfdm.Bin.bin_acyclic
#print axioms Pfdm.Bin.bin_isDeterministic
#print axioms Pfdm.Bin.bin_V0_ncard
#print axioms Pfdm.Bin.bin_colours
#print axioms Pfdm.Bin.binG1_not_acyclic
