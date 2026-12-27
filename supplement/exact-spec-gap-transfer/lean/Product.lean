import Mathlib
set_option linter.unusedSectionVars false

/-!
# Product calculus for hitting sets (Theorem 2 (c,d) of README.md), abstract finite form.

Points `α`, `β`; patterns `P`, `Q`; membership relations `memF`, `memG`.
The product family has points `α × β`, patterns `P × Q`, and `(a,b) ∈ (p,q)` iff `a ∈ p ∧ b ∈ q`
(this is exactly concatenation of subcube patterns).

* `packing_product`: the product of two fractional packings (dual LP solutions) is a packing.
  Hence `τ*(F×G) ≥ τ*(F)·τ*(G)`.
* `hit_lower`: if `w` is a packing of `F` and every hitting set of `G` has `≥ k` points, then every
  hitting set `H` of `F × G` has `|H| ≥ (Σ w)·k`.  Hence `h(F×G) ≥ τ*(F)·h(G)`.
-/

open Finset

namespace ProductHit

variable {α β P Q : Type*} [Fintype α] [Fintype β] [Fintype P] [Fintype Q]
  [DecidableEq α] [DecidableEq β]

/-- `w` is a fractional packing: nonnegative, every point lies in patterns of total weight `≤ 1`. -/
def IsPacking {X R : Type*} [Fintype R] (mem : X → R → Prop) [∀ x r, Decidable (mem x r)]
    (w : R → ℚ) : Prop :=
  (∀ r, 0 ≤ w r) ∧ ∀ x, (∑ r, if mem x r then w r else 0) ≤ 1

variable (memF : α → P → Prop) (memG : β → Q → Prop)
  [∀ a p, Decidable (memF a p)] [∀ b q, Decidable (memG b q)]

theorem packing_product (w : P → ℚ) (v : Q → ℚ)
    (hw : IsPacking memF w) (hv : IsPacking memG v) :
    IsPacking (fun (x : α × β) (r : P × Q) => memF x.1 r.1 ∧ memG x.2 r.2)
      (fun r => w r.1 * v r.2) := by
  refine ⟨fun r => mul_nonneg (hw.1 r.1) (hv.1 r.2), fun x => ?_⟩
  have key : (∑ r : P × Q, if memF x.1 r.1 ∧ memG x.2 r.2 then w r.1 * v r.2 else 0)
      = (∑ p, if memF x.1 p then w p else 0) * (∑ q, if memG x.2 q then v q else 0) := by
    rw [Fintype.sum_prod_type, Finset.sum_mul_sum]
    apply Finset.sum_congr rfl; intro p _
    apply Finset.sum_congr rfl; intro q _
    by_cases h1 : memF x.1 p <;> by_cases h2 : memG x.2 q <;> simp [h1, h2]
  rw [key]
  have a0 : 0 ≤ ∑ p, (if memF x.1 p then w p else 0) :=
    Finset.sum_nonneg (fun p _ => by split_ifs <;> [exact hw.1 p; exact le_refl 0])
  have b0 : 0 ≤ ∑ q, (if memG x.2 q then v q else 0) :=
    Finset.sum_nonneg (fun q _ => by split_ifs <;> [exact hv.1 q; exact le_refl 0])
  calc _ ≤ (1 : ℚ) * 1 := mul_le_mul (hw.2 x.1) (hv.2 x.2) b0 zero_le_one
    _ = 1 := by norm_num

theorem hit_lower (w : P → ℚ) (hw : IsPacking memF w) (k : ℕ)
    (hk : ∀ T : Finset β, (∀ q, ∃ b ∈ T, memG b q) → k ≤ T.card)
    (H : Finset (α × β)) (hH : ∀ p q, ∃ x ∈ H, memF x.1 p ∧ memG x.2 q) :
    (∑ p, w p) * (k : ℚ) ≤ H.card := by
  classical
  -- c a = number of points of H in the fibre over a
  set c : α → ℕ := fun a => (H.filter (fun x => x.1 = a)).card with hc
  -- for every pattern p, the fibres over points of p carry at least k points
  have fib : ∀ p, (k : ℚ) ≤ ∑ a, if memF a p then (c a : ℚ) else 0 := by
    intro p
    set S := H.filter (fun x => memF x.1 p) with hS
    have hits : ∀ q, ∃ b ∈ S.image Prod.snd, memG b q := by
      intro q
      obtain ⟨x, hx, h1, h2⟩ := hH p q
      exact ⟨x.2, Finset.mem_image.2 ⟨x, Finset.mem_filter.2 ⟨hx, h1⟩, rfl⟩, h2⟩
    have k1 : k ≤ S.card := le_trans (hk _ hits) Finset.card_image_le
    have k2 : (S.card : ℚ) = ∑ a, if memF a p then (c a : ℚ) else 0 := by
      have : S.card = ∑ a, if memF a p then c a else 0 := by
        rw [Finset.card_eq_sum_card_fiberwise (f := Prod.fst) (t := univ)
          (fun x _ => Finset.mem_univ _)]
        apply Finset.sum_congr rfl; intro a _
        by_cases ha : memF a p
        · simp only [ha, ite_true, hc, hS, Finset.filter_filter]
          congr 1; apply Finset.filter_congr; intro x _
          constructor
          · rintro ⟨_, h⟩; exact h
          · intro h; exact ⟨h ▸ ha, h⟩
        · simp only [ha, ite_false, hS, Finset.filter_filter]
          rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          rintro x _ ⟨h1, h2⟩; exact ha (h2 ▸ h1)
      rw [this]; push_cast; apply Finset.sum_congr rfl; intro a _; split_ifs <;> simp
    rw [← k2]; exact_mod_cast k1
  have total : (H.card : ℚ) = ∑ a, (c a : ℚ) := by
    rw [Finset.card_eq_sum_card_fiberwise (f := Prod.fst) (t := univ)
      (fun x _ => Finset.mem_univ _)]
    push_cast; rfl
  calc (∑ p, w p) * (k : ℚ) = ∑ p, w p * k := by rw [Finset.sum_mul]
    _ ≤ ∑ p, w p * ∑ a, (if memF a p then (c a : ℚ) else 0) :=
        Finset.sum_le_sum (fun p _ => mul_le_mul_of_nonneg_left (fib p) (hw.1 p))
    _ = ∑ a, (c a : ℚ) * ∑ p, (if memF a p then w p else 0) := by
        simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro a _; apply Finset.sum_congr rfl; intro p _
        split_ifs <;> ring
    _ ≤ ∑ a, (c a : ℚ) * 1 :=
        Finset.sum_le_sum (fun a _ => mul_le_mul_of_nonneg_left (hw.2 a) (by positivity))
    _ = H.card := by rw [total]; simp


/-- Averaging (Proposition W): a hitting set of size `|H|` of the support of a probability
distribution `w` on patterns contains a point covering weight `≥ 1/|H|`. -/
theorem heavy_point (w : P → ℚ) (hw0 : ∀ p, 0 ≤ w p) (hsum : ∑ p, w p = 1)
    (H : Finset α) (hH : ∀ p, 0 < w p → ∃ a ∈ H, memF a p) :
    ∃ a ∈ H, 1 ≤ (H.card : ℚ) * ∑ p, (if memF a p then w p else 0) := by
  classical
  have hne : H.Nonempty := by
    by_contra hE
    rw [Finset.not_nonempty_iff_eq_empty] at hE
    have : ∀ p, w p = 0 := by
      intro p; rcases (hw0 p).lt_or_eq with h | h
      · obtain ⟨a, ha, _⟩ := hH p h; simp [hE] at ha
      · exact h.symm
    simp [this] at hsum
  have cover : (1 : ℚ) ≤ ∑ a ∈ H, ∑ p, (if memF a p then w p else 0) := by
    rw [Finset.sum_comm, ← hsum]
    apply Finset.sum_le_sum; intro p _
    rcases (hw0 p).lt_or_eq with h | h
    · obtain ⟨a, ha, hap⟩ := hH p h
      calc w p = (if memF a p then w p else 0) := by simp [hap]
        _ ≤ ∑ b ∈ H, (if memF b p then w p else 0) :=
          Finset.single_le_sum (f := fun b => if memF b p then w p else 0)
            (fun b _ => by split_ifs <;> [exact hw0 p; exact le_refl 0]) ha
    · rw [← h]; exact Finset.sum_nonneg (fun b _ => by split_ifs <;> simp)
  have hc : (0 : ℚ) < H.card := by exact_mod_cast hne.card_pos
  obtain ⟨a, ha, hle⟩ := Finset.exists_le_of_sum_le hne
    (f := fun _ => (1 : ℚ) / H.card) (g := fun a => ∑ p, (if memF a p then w p else 0))
    (by rw [Finset.sum_const, nsmul_eq_mul]; field_simp; exact cover)
  refine ⟨a, ha, ?_⟩
  have := mul_le_mul_of_nonneg_left hle hc.le
  rwa [mul_one_div_cancel hc.ne'] at this


/-- `y` is a fractional cover (primal LP solution): nonnegative, every pattern has weight `≥ 1`. -/
def IsCover {X R : Type*} [Fintype X] (mem : X → R → Prop) [∀ x r, Decidable (mem x r)]
    (y : X → ℚ) : Prop :=
  (∀ x, 0 ≤ y x) ∧ ∀ r, 1 ≤ ∑ x, if mem x r then y x else 0

/-- T2(b), upper half: the tensor product of two fractional covers is a fractional cover of the
product family; its total weight is the product of the totals. Hence `τ*(F×G) ≤ τ*(F)·τ*(G)`. -/
theorem cover_product (y : α → ℚ) (z : β → ℚ)
    (hy : IsCover memF y) (hz : IsCover memG z) :
    IsCover (fun (x : α × β) (r : P × Q) => memF x.1 r.1 ∧ memG x.2 r.2)
      (fun x => y x.1 * z x.2) ∧
    (∑ x : α × β, y x.1 * z x.2) = (∑ a, y a) * (∑ b, z b) := by
  refine ⟨⟨fun x => mul_nonneg (hy.1 x.1) (hz.1 x.2), fun r => ?_⟩, ?_⟩
  · have key : (∑ x : α × β, if memF x.1 r.1 ∧ memG x.2 r.2 then y x.1 * z x.2 else 0)
        = (∑ a, if memF a r.1 then y a else 0) * (∑ b, if memG b r.2 then z b else 0) := by
      rw [Fintype.sum_prod_type, Finset.sum_mul_sum]
      apply Finset.sum_congr rfl; intro a _
      apply Finset.sum_congr rfl; intro b _
      by_cases h1 : memF a r.1 <;> by_cases h2 : memG b r.2 <;> simp [h1, h2]
    rw [key]
    calc (1 : ℚ) = 1 * 1 := by norm_num
      _ ≤ _ := mul_le_mul (hy.2 r.1) (hz.2 r.2) zero_le_one
          (le_trans zero_le_one (hy.2 r.1))
  · rw [Fintype.sum_prod_type, Finset.sum_mul_sum]

/-- T1 floor identity: if `min = h*T + P + 2` with `1 ≤ P ≤ Pmax` and `T ≥ Pmax + 3`,
then `min / T = h` (natural-number division). -/
theorem floor_identity (h T P Pmax : ℕ) (hP1 : 1 ≤ P) (hP : P ≤ Pmax) (hT : Pmax + 3 ≤ T) :
    (h * T + P + 2) / T = h := by
  have hTpos : 0 < T := by omega
  rw [show h * T + P + 2 = (P + 2) + T * h by ring]
  rw [Nat.add_mul_div_left _ _ hTpos]
  have : (P + 2) / T = 0 := Nat.div_eq_of_lt (by omega)
  omega

/-- T1 ratio: with `T ≥ Pmax + 2` and `B ≥ 1`, `(B T + 3)(A+1) > B (A T + Pmax + 2)`,
i.e. `(BT+3)/(AT+Pmax+2) > B/(A+1)`; similarly with `BT+1` (DISJOINT-SEP). -/
theorem ratio_bound (A B T Pmax : ℕ) (_hB : 1 ≤ B) (hT : Pmax + 2 ≤ T) :
    B * (A * T + Pmax + 2) < (B * T + 1) * (A + 1) ∧
    B * (A * T + Pmax + 2) < (B * T + 3) * (A + 1) := by
  have h1 : B * (Pmax + 2) ≤ B * T := Nat.mul_le_mul_left B hT
  constructor <;> nlinarith

/-- Ratio after Bin (`min ↦ (|Y|+1)·min + 1`): with `c = |Y|+1 ≥ 1` and `T ≥ Pmax+3`,
`(c(BT+3)+1)/(c(AT+Pmax+2)+1) > B/(A+1)`, stated cross-multiplied. -/
theorem ratio_bound_bin (A B T Pmax c : ℕ) (hc : 1 ≤ c) (hT : Pmax + 3 ≤ T) :
    B * (c * (A * T + Pmax + 2) + 1) < (c * (B * T + 3) + 1) * (A + 1) := by
  have h1 : B * (Pmax + 3) ≤ B * T := Nat.mul_le_mul_left B hT
  have h2 : c * (B * (Pmax + 3)) ≤ c * (B * T) := Nat.mul_le_mul_left c h1
  nlinarith

end ProductHit

#print axioms ProductHit.packing_product
#print axioms ProductHit.hit_lower
#print axioms ProductHit.heavy_point
#print axioms ProductHit.cover_product
#print axioms ProductHit.floor_identity
#print axioms ProductHit.ratio_bound
#print axioms ProductHit.ratio_bound_bin
