import Mathlib

/-!
# One undirected beam label: two states always suffice (Proposition U, README.md)

`E` is a symmetric relation (the beam multigraph with one label); the information state
after `n` crossings is `V n` (`V 0 = V0`, `V (n+1)` = neighbours of `V n`).
If some initial vertex `y` has a neighbour `z`, then `y ∈ V (2k)` and `z ∈ V (2k+1)` for
every `k`.  Hence the 2-state estimator "answer a colour of `y` after an even number of
crossings, a colour of `z` after an odd number" is always correct (union semantics), so
`min ≤ 2`.  If no initial vertex has a neighbour, every `V (n+1)` is empty, the language
is `{ε}` and `min = 1`.  Also `V (n+1) ⊆ V (n+3)` (`mono2`).
-/

namespace OneLabel
variable {β : Type*} (E : β → β → Prop) (V0 : Set β)

def V : ℕ → Set β
  | 0 => V0
  | n + 1 => {b | ∃ a ∈ V n, E a b}

lemma mono2 (hsym : ∀ a b, E a b → E b a) (n : ℕ) (v : β) (hv : v ∈ V E V0 (n + 1)) :
    v ∈ V E V0 (n + 3) := by
  obtain ⟨a, ha, hav⟩ := hv
  exact ⟨a, ⟨v, ⟨a, ha, hav⟩, hsym a v hav⟩, hav⟩

theorem two_states (hsym : ∀ a b, E a b → E b a) (y z : β) (hy : y ∈ V0) (hyz : E y z)
    (k : ℕ) : y ∈ V E V0 (2 * k) ∧ z ∈ V E V0 (2 * k + 1) := by
  induction k with
  | zero => exact ⟨hy, ⟨y, hy, hyz⟩⟩
  | succ k ih =>
    have h1 : y ∈ V E V0 (2 * (k + 1)) := by
      have : 2 * (k + 1) = (2 * k + 1) + 1 := by ring
      rw [this]; exact ⟨z, ih.2, hsym y z hyz⟩
    refine ⟨h1, ?_⟩
    have : 2 * (k + 1) + 1 = 2 * (k + 1) + 1 := rfl
    exact ⟨y, h1, hyz⟩

/-- if no initial vertex has a neighbour, every later information state is empty -/
theorem isolated (h : ∀ y ∈ V0, ∀ z, ¬ E y z) (n : ℕ) : V E V0 (n + 1) = ∅ := by
  induction n with
  | zero =>
    apply Set.eq_empty_iff_forall_notMem.mpr
    rintro b ⟨a, ha, hab⟩; exact h a ha b hab
  | succ n ih =>
    apply Set.eq_empty_iff_forall_notMem.mpr
    rintro b ⟨a, ha, _⟩
    rw [ih] at ha; exact ha

end OneLabel

#print axioms OneLabel.two_states
#print axioms OneLabel.isolated
#print axioms OneLabel.mono2
