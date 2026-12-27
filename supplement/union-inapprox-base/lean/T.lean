import Mathlib
example (s : Finset ℕ) (f : ℕ → ℝ) : (∑ i ∈ s, f i)^2 ≤ s.card * ∑ i ∈ s, f i^2 := sq_sum_le_card_mul_sum_sq
