import Mathlib

/-!
# Lemma P (track `statecx`, Theorem B)

A *shape* is a list `a = [λ₁, …, λ_ℓ]` of positive layer sizes together with an outside
size `c = λ₀ ≥ 1`; here `n = a.sum + c`.
`mn l` is the multinomial coefficient `(Σ l)! / Π (lᵢ!)`, written as a product of binomials
so that no division is needed.  `N a c j = mn (take j a) * mn (drop j a ++ [c])` is the number of
chains of shape `(a; c)` whose `j`-th member is a fixed set of size `λ₁+…+λ_j`.

Main results:
* `mn_ge_factorial` : a multinomial with `r` positive parts is at least `r!`;
* `lemmaP` : if `ℓ ≥ 2`, all parts are positive and `n ≥ 4`, then `Σ_{j=1}^{ℓ} 1/N_j < 1`;
* `lemmaP_one` : if `ℓ = 1` then `N_1 = 1` (so the sum equals `1`).
-/

namespace StateCx

/-- multinomial coefficient of a list, as a product of binomial coefficients -/
def mn : List ℕ → ℕ
  | [] => 1
  | (x :: l) => Nat.choose (x + l.sum) x * mn l

/-- `mn` is the multinomial coefficient: `mn l * Π (lᵢ!) = (Σ lᵢ)!`. -/
theorem mn_spec (l : List ℕ) : mn l * (l.map Nat.factorial).prod = l.sum.factorial := by
  induction l with
  | nil => simp [mn]
  | cons x l ih =>
    simp only [mn, List.map_cons, List.prod_cons, List.sum_cons]
    have h := Nat.choose_mul_factorial_mul_factorial (n := x + l.sum) (k := x) (by omega)
    have e : x + l.sum - x = l.sum := by omega
    rw [e] at h
    calc Nat.choose (x + l.sum) x * mn l * (x.factorial * (l.map Nat.factorial).prod)
        = Nat.choose (x + l.sum) x * x.factorial * (mn l * (l.map Nat.factorial).prod) := by ring
      _ = Nat.choose (x + l.sum) x * x.factorial * l.sum.factorial := by rw [ih]
      _ = (x + l.sum).factorial := h

lemma length_le_sum (l : List ℕ) (h : ∀ x ∈ l, 1 ≤ x) : l.length ≤ l.sum := by
  induction l with
  | nil => simp
  | cons x l ih =>
    simp only [List.length_cons, List.sum_cons]
    have hx : 1 ≤ x := h x (by simp)
    have := ih (fun y hy => h y (by simp [hy]))
    omega

/-- `C(x+s, x) ≥ s+1` when `x ≥ 1`. -/
lemma choose_ge_succ (x s : ℕ) (hx : 1 ≤ x) : s + 1 ≤ Nat.choose (x + s) x := by
  have h1 : Nat.choose (x + s) x = Nat.choose (x + s) s := by
    rw [Nat.choose_symm_add]
  rw [h1]
  have h2 : Nat.choose (s + 1) s ≤ Nat.choose (x + s) s :=
    Nat.choose_le_choose s (by omega)
  have h3 : Nat.choose (s + 1) s = s + 1 := by
    rw [Nat.choose_succ_self_right]
  omega

lemma mn_pos (l : List ℕ) : 0 < mn l := by
  induction l with
  | nil => simp [mn]
  | cons x l ih =>
    simp only [mn]
    exact Nat.mul_pos (Nat.choose_pos (by omega)) ih

/-- A multinomial coefficient with `r` positive parts is at least `r!`. -/
theorem mn_ge_factorial (l : List ℕ) (h : ∀ x ∈ l, 1 ≤ x) :
    l.length.factorial ≤ mn l := by
  induction l with
  | nil => simp [mn]
  | cons x l ih =>
    have hx : 1 ≤ x := h x (by simp)
    have hl : ∀ y ∈ l, 1 ≤ y := fun y hy => h y (by simp [hy])
    have ih' := ih hl
    have hs := length_le_sum l hl
    have hc := choose_ge_succ x l.sum hx
    simp only [List.length_cons, Nat.factorial_succ, mn]
    calc (l.length + 1) * l.length.factorial ≤ (l.sum + 1) * mn l :=
          Nat.mul_le_mul (by omega) ih'
      _ ≤ Nat.choose (x + l.sum) x * mn l := Nat.mul_le_mul_right _ hc

/-- number of chains of shape `(a; c)` through a fixed set in position `j` -/
def N (a : List ℕ) (c j : ℕ) : ℕ := mn (a.take j) * mn (a.drop j ++ [c])

lemma N_ge (a : List ℕ) (c j : ℕ) (ha : ∀ x ∈ a, 1 ≤ x) (hc : 1 ≤ c) (hj : j ≤ a.length) :
    j.factorial * (a.length + 1 - j).factorial ≤ N a c j := by
  unfold N
  have h1 : (a.take j).length = j := by simp [List.length_take]; omega
  have h2 : (a.drop j ++ [c]).length = a.length + 1 - j := by
    simp [List.length_drop]; omega
  have t1 := mn_ge_factorial (a.take j) (fun x hx => ha x (List.mem_of_mem_take hx))
  have t2 := mn_ge_factorial (a.drop j ++ [c]) (by
    intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · exact ha x (List.mem_of_mem_drop hx)
    · simp at hx; omega)
  rw [h1] at t1; rw [h2] at t2
  exact Nat.mul_le_mul t1 t2

lemma pow_two_lt_factorial (m : ℕ) (hm : 4 ≤ m) : 2 ^ m < m.factorial := by
  induction m with
  | zero => omega
  | succ k ih =>
    rcases Nat.lt_or_ge k 4 with hk | hk
    · interval_cases k <;> simp_all [Nat.factorial]
    · have := ih hk
      rw [pow_succ, Nat.factorial_succ]
      have : 2 ≤ k + 1 := by omega
      calc 2 ^ k * 2 < k.factorial * 2 := by omega
        _ ≤ k.factorial * (k + 1) := Nat.mul_le_mul_left _ this
        _ = (k + 1) * k.factorial := Nat.mul_comm _ _

/-- the case `ℓ ≥ 3` -/
lemma lemmaP_ge3 (a : List ℕ) (c : ℕ) (ha : ∀ x ∈ a, 1 ≤ x) (hc : 1 ≤ c)
    (hl : 3 ≤ a.length) :
    ∑ j ∈ Finset.Icc 1 a.length, (1 : ℚ) / (N a c j) < 1 := by
  set ℓ := a.length with hℓ
  set m := ℓ + 1 with hm
  have hmf : (0 : ℚ) < (m.factorial : ℚ) := by exact_mod_cast Nat.factorial_pos m
  -- each term is at most C(m,j)/m!
  have hterm : ∀ j ∈ Finset.Icc 1 ℓ,
      (1 : ℚ) / (N a c j) ≤ (Nat.choose m j : ℚ) / (m.factorial : ℚ) := by
    intro j hj
    rw [Finset.mem_Icc] at hj
    have hjl : j ≤ ℓ := hj.2
    have hNge := N_ge a c j ha hc hjl
    have hpos : (0 : ℚ) < (j.factorial * (ℓ + 1 - j).factorial : ℕ) := by
      exact_mod_cast Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)
    have hid : (Nat.choose m j) * j.factorial * (m - j).factorial = m.factorial :=
      Nat.choose_mul_factorial_mul_factorial (by omega)
    have hmj : m - j = ℓ + 1 - j := by omega
    rw [hmj] at hid
    have hN : ((j.factorial * (ℓ + 1 - j).factorial : ℕ) : ℚ) ≤ (N a c j : ℚ) := by
      exact_mod_cast hNge
    calc (1 : ℚ) / (N a c j) ≤ 1 / ((j.factorial * (ℓ + 1 - j).factorial : ℕ) : ℚ) :=
          one_div_le_one_div_of_le hpos hN
      _ = (Nat.choose m j : ℚ) / (m.factorial : ℚ) := by
          have hcp : (0 : ℚ) < (Nat.choose m j : ℚ) := by
            exact_mod_cast Nat.choose_pos (by omega)
          rw [← hid]; push_cast
          field_simp
  calc ∑ j ∈ Finset.Icc 1 ℓ, (1 : ℚ) / (N a c j)
      ≤ ∑ j ∈ Finset.Icc 1 ℓ, (Nat.choose m j : ℚ) / (m.factorial : ℚ) :=
        Finset.sum_le_sum hterm
    _ ≤ ∑ j ∈ Finset.range (m + 1), (Nat.choose m j : ℚ) / (m.factorial : ℚ) := by
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro j hj; rw [Finset.mem_Icc] at hj; rw [Finset.mem_range]; omega
        · intro j _ _; positivity
    _ = (2 ^ m : ℚ) / (m.factorial : ℚ) := by
        rw [← Finset.sum_div]
        congr 1
        exact_mod_cast Nat.sum_range_choose m
    _ < 1 := by
        rw [div_lt_one hmf]
        exact_mod_cast pow_two_lt_factorial m (by omega)

/-- the case `ℓ = 2` (needs `n ≥ 4`) -/
lemma lemmaP_two (p q c : ℕ) (hp : 1 ≤ p) (hq : 1 ≤ q) (hc : 1 ≤ c) (hn : 4 ≤ p + q + c) :
    ∑ j ∈ Finset.Icc 1 2, (1 : ℚ) / (N [p, q] c j) < 1 := by
  have hN1 : N [p, q] c 1 = Nat.choose (q + c) q := by
    simp [N, mn]
  have hN2 : N [p, q] c 2 = Nat.choose (p + q) p := by
    simp [N, mn]
  have e : Finset.Icc 1 2 = {1, 2} := by decide
  rw [e, Finset.sum_pair (by norm_num), hN1, hN2]
  -- lower bounds on the two binomials
  have b1 : c + 1 ≤ Nat.choose (q + c) q := choose_ge_succ q c hq
  have b1' : q + 1 ≤ Nat.choose (q + c) q := by
    rw [Nat.choose_symm_add, Nat.add_comm q c]; exact choose_ge_succ c q hc
  have b2 : q + 1 ≤ Nat.choose (p + q) p := choose_ge_succ p q hp
  have b2' : p + 1 ≤ Nat.choose (p + q) p := by
    rw [Nat.choose_symm_add, Nat.add_comm p q]; exact choose_ge_succ q p hq
  -- one binomial is ≥ 3, the other ≥ 2
  have key : (3 ≤ Nat.choose (q + c) q ∧ 2 ≤ Nat.choose (p + q) p) ∨
             (2 ≤ Nat.choose (q + c) q ∧ 3 ≤ Nat.choose (p + q) p) := by omega
  rcases key with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have r1 : (1 : ℚ) / (Nat.choose (q + c) q) ≤ 1 / 3 := by
      apply one_div_le_one_div_of_le (by norm_num); exact_mod_cast h1
    have r2 : (1 : ℚ) / (Nat.choose (p + q) p) ≤ 1 / 2 := by
      apply one_div_le_one_div_of_le (by norm_num); exact_mod_cast h2
    linarith
  · have r1 : (1 : ℚ) / (Nat.choose (q + c) q) ≤ 1 / 2 := by
      apply one_div_le_one_div_of_le (by norm_num); exact_mod_cast h1
    have r2 : (1 : ℚ) / (Nat.choose (p + q) p) ≤ 1 / 3 := by
      apply one_div_le_one_div_of_le (by norm_num); exact_mod_cast h2
    linarith

/-- **Lemma P.** For a shape with `ℓ ≥ 2` positive layers, outside part `c ≥ 1` and
`n = Σλᵢ + c ≥ 4`, the weights `1/N_j` sum to strictly less than `1`. -/
theorem lemmaP (a : List ℕ) (c : ℕ) (ha : ∀ x ∈ a, 1 ≤ x) (hc : 1 ≤ c)
    (hl : 2 ≤ a.length) (hn : 4 ≤ a.sum + c) :
    ∑ j ∈ Finset.Icc 1 a.length, (1 : ℚ) / (N a c j) < 1 := by
  rcases Nat.lt_or_ge a.length 3 with h | h
  · have hl2 : a.length = 2 := by omega
    match a, hl2 with
    | [p, q], _ =>
      have hp : 1 ≤ p := ha p (by simp)
      have hq : 1 ≤ q := ha q (by simp)
      simp only [List.sum_cons, List.sum_nil] at hn
      simpa using lemmaP_two p q c hp hq hc (by omega)
  · exact lemmaP_ge3 a c ha hc h

/-- For `ℓ = 1`, the single weight is `1/N_1 = 1`. -/
theorem lemmaP_one (x c : ℕ) : N [x] c 1 = 1 := by
  simp [N, mn]

-- sanity checks on concrete shapes (n = 4): shape (1,2;1): N_1 = C(3,2)=3, N_2 = C(3,1)=3
example : N [1, 2] 1 1 = 3 := by decide
example : N [1, 2] 1 2 = 3 := by decide
example : N [1, 1, 1] 1 2 = 4 := by decide

end StateCx

#print axioms StateCx.lemmaP
#print axioms StateCx.lemmaP_one
#print axioms StateCx.mn_spec
#print axioms StateCx.mn_ge_factorial
