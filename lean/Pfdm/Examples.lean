import Pfdm.Core

/-!
# Two small instances of the core theorem

These examples show that both sides of `core_theorem` can hold and can fail, so the statement
is not vacuous.

* `yes_example` : if `acc` is always true there are no conflicts, so the table has a
  deterministic simulator with `5 · 2^ℓ + 1` states.
* `no_example` : for `ℓ = 2` and `acc u x := (u = x)`, the conflict graph is the complete graph
  on the four addresses. It has no proper 3-colouring, so no deterministic filter with at most
  `21` states simulates the table, and by `min_size` every simulator has at least `22` states.
-/

namespace Pfdm.Examples

open Pfdm

theorem yes_example (l : ℕ) (hl : 0 < l) :
    PFDMDec (tableSpec (l := l) fun _ _ => True) (5 * 2 ^ l + 1) :=
  (core_theorem hl _).mpr ⟨fun _ => 0, fun _ _ h => absurd trivial h⟩

/-- The four addresses of length 2. -/
def addr2 : Fin 4 → Addr 2
  | 0 => ⟨[false, false], rfl⟩
  | 1 => ⟨[false, true], rfl⟩
  | 2 => ⟨[true, false], rfl⟩
  | 3 => ⟨[true, true], rfl⟩

theorem addr2_injective : Function.Injective addr2 := by
  decide

theorem no_example : ¬ PFDMDec (tableSpec (l := 2) fun u x => u = x) (5 * 2 ^ 2 + 1) := by
  rw [core_theorem (by decide)]
  rintro ⟨χ, hχ⟩
  have hni : ¬ Function.Injective (χ ∘ addr2) := by
    intro h
    have := Fintype.card_le_of_injective _ h
    simp at this
  apply hni
  intro i j hij
  by_contra hne
  exact hχ (addr2 i) (addr2 j) (fun h => hne (addr2_injective h)) hij

theorem no_example_min_size {V' : Type*} [Fintype V'] {F' : Filter V' (Obs 2) Color}
    (hdet : F'.IsDeterministic) (hsim : F'.Simulates (tableSpec (l := 2) fun u x => u = x)) :
    22 ≤ Fintype.card V' := by
  have h2 : (0 : ℕ) < 2 := by decide
  have h := min_size h2 (fun u x => u = x) hdet hsim
  have hno : ¬ ∃ χ : Addr 2 → Fin 3, ∀ u v, ¬ (u = v) → χ u ≠ χ v := by
    rw [← core_theorem h2]
    exact no_example
  have := h.2 hno
  simpa using this

end Pfdm.Examples
