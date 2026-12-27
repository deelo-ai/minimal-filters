import Mathlib

/-!
# The reflected Gray code: a bijection `[2^n] → {0,1}^n` whose consecutive values differ in
exactly one coordinate.

`gray (n+1) x = (x ≥ 2^n) :: gray n (x or its reflection 2^{n+1}-1-x)` (most significant bit
first). This is the binary reflected Gray code (BRGC); only the two properties below are used
by the semantic layer (`Tiling.lean`).
-/

namespace Gray

def gray : (n : ℕ) → ℕ → (Fin n → Bool)
  | 0, _ => Fin.elim0
  | n + 1, x =>
      Fin.cons (decide (2 ^ n ≤ x)) (gray n (if x < 2 ^ n then x else 2 ^ (n + 1) - 1 - x))

/-- Injective on `[0, 2^n)`. -/
theorem gray_inj : ∀ (n x x' : ℕ), x < 2 ^ n → x' < 2 ^ n → gray n x = gray n x' → x = x'
  | 0, x, x', hx, hx', _ => by simp at hx hx'; omega
  | n + 1, x, x', hx, hx', h => by
    simp only [gray] at h
    have h0 := congrFun h 0
    have h1 : ∀ i : Fin n, _ := fun i => congrFun h i.succ
    simp only [Fin.cons_zero] at h0
    simp only [Fin.cons_succ] at h1
    have ht := funext h1
    have hp : 2 ^ (n + 1) = 2 * 2 ^ n := by ring
    by_cases a : x < 2 ^ n <;> by_cases b : x' < 2 ^ n
    · simp only [if_pos a, if_pos b] at ht
      exact gray_inj n x x' a b ht
    · exfalso; simp at h0; omega
    · exfalso; simp at h0; omega
    · simp only [if_neg a, if_neg b] at ht
      have := gray_inj n _ _ (by omega) (by omega) ht
      omega

/-- Consecutive values differ in exactly one coordinate. -/
theorem gray_adj : ∀ (n x : ℕ), x + 1 < 2 ^ n →
    ∃ i : Fin n, gray n x i ≠ gray n (x + 1) i ∧ ∀ j, j ≠ i → gray n x j = gray n (x + 1) j
  | 0, x, hx => by simp at hx
  | n + 1, x, hx => by
    have hp : 2 ^ (n + 1) = 2 * 2 ^ n := by ring
    have hpos : 0 < 2 ^ n := by positivity
    by_cases a : x + 1 < 2 ^ n
    · obtain ⟨i, hi, hj⟩ := gray_adj n x a
      refine ⟨i.succ, ?_, ?_⟩
      · simp only [gray, Fin.cons_succ, if_pos a, if_pos (show x < 2 ^ n by omega)]
        exact hi
      · intro j hji
        rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j', rfl⟩
        · simp only [gray, Fin.cons_zero]
          have : ¬ 2 ^ n ≤ x := by omega
          have : ¬ 2 ^ n ≤ x + 1 := by omega
          simp [*]
        · have hne : j' ≠ i := fun h => hji (by rw [h])
          simp only [gray, Fin.cons_succ, if_pos a, if_pos (show x < 2 ^ n by omega)]
          exact hj j' hne
    · by_cases b : x + 1 = 2 ^ n
      · refine ⟨0, ?_, ?_⟩
        · simp only [gray, Fin.cons_zero]
          have : ¬ 2 ^ n ≤ x := by omega
          have : 2 ^ n ≤ x + 1 := by omega
          simp [*]
        · intro j hj
          refine Fin.cases (fun h => absurd rfl h) (fun j' _ => ?_) j hj
          simp only [gray, Fin.cons_succ, if_pos (show x < 2 ^ n by omega),
            if_neg (show ¬ x + 1 < 2 ^ n by omega)]
          congr 1; omega
      · -- both in the upper (reflected) half
        have hx2 : 2 ^ n ≤ x := by omega
        set r := 2 ^ (n + 1) - 1 - (x + 1) with hr
        have hr1 : r + 1 < 2 ^ n := by omega
        obtain ⟨i, hi, hj⟩ := gray_adj n r hr1
        have e1 : 2 ^ (n + 1) - 1 - x = r + 1 := by omega
        refine ⟨i.succ, ?_, ?_⟩
        · simp only [gray, Fin.cons_succ, if_neg (show ¬ x < 2 ^ n by omega),
            if_neg (show ¬ x + 1 < 2 ^ n by omega), e1]
          exact fun h => hi h.symm
        · intro j hji
          rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j', rfl⟩
          · simp only [gray, Fin.cons_zero]
            have : 2 ^ n ≤ x + 1 := by omega
            simp [*]
          · have hne : j' ≠ i := fun h => hji (by rw [h])
            simp only [gray, Fin.cons_succ, if_neg (show ¬ x < 2 ^ n by omega),
              if_neg (show ¬ x + 1 < 2 ^ n by omega), e1]
            exact (hj j' hne).symm

/-- The Gray code as a map on `Fin (2^n)`. -/
def grayF (n : ℕ) (x : Fin (2 ^ n)) : Fin n → Bool := gray n x.val

theorem grayF_bijective (n : ℕ) : Function.Bijective (grayF n) := by
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨fun x x' h => Fin.ext (gray_inj n x x' x.2 x'.2 h), by simp⟩

/-- Binary code of `k < 2^n`: bit `i` is the `i`-th binary digit (LSB = index 0). -/
def binF (n : ℕ) (k : Fin (2 ^ n)) : Fin n → Bool := fun i => k.val.testBit i.val

theorem binF_inj (n : ℕ) : Function.Injective (binF n) := by
  intro k k' h
  apply Fin.ext
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < n
  · exact congrFun h ⟨i, hi⟩
  · have h1 : k.val < 2 ^ i := lt_of_lt_of_le k.2 (Nat.pow_le_pow_right (by norm_num) (by omega))
    have h2 : k'.val < 2 ^ i := lt_of_lt_of_le k'.2 (Nat.pow_le_pow_right (by norm_num) (by omega))
    rw [Nat.testBit_eq_false_of_lt h1, Nat.testBit_eq_false_of_lt h2]

theorem binF_bijective (n : ℕ) : Function.Bijective (binF n) := by
  rw [Fintype.bijective_iff_injective_and_card]
  exact ⟨binF_inj n, by simp⟩
end Gray

#print axioms Gray.grayF_bijective
#print axioms Gray.gray_adj
