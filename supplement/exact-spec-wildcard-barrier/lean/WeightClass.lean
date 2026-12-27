import Mathlib

/-! Weight-class lemma: every subcube of {0,1}^N of dimension ≥ d contains a point of every
Hamming-weight residue class mod (d+1); and some residue class has at most 2^N/(d+1) points. -/

namespace WeightClass

open Finset

variable {N : ℕ}

def wt (x : Fin N → Bool) : ℕ := (univ.filter (fun i => x i = true)).card

/-- subcube with base point `b` and free coordinates `F` -/
def inCube (b : Fin N → Bool) (F : Finset (Fin N)) (x : Fin N → Bool) : Prop :=
  ∀ i, i ∉ F → x i = b i

def w0 (b : Fin N → Bool) (F : Finset (Fin N)) : ℕ :=
  (univ.filter (fun i => i ∉ F ∧ b i = true)).card

theorem interval (b : Fin N → Bool) (F : Finset (Fin N)) (k : ℕ) (hk : k ≤ F.card) :
    ∃ x, inCube b F x ∧ wt x = w0 b F + k := by
  classical
  obtain ⟨S, hSF, hS⟩ := Finset.exists_subset_card_eq hk
  refine ⟨fun i => if i ∈ F then decide (i ∈ S) else b i, ?_, ?_⟩
  · intro i hi; simp [hi]
  · unfold wt w0
    have : (univ.filter (fun i => (if i ∈ F then decide (i ∈ S) else b i) = true)) =
        (univ.filter (fun i => i ∉ F ∧ b i = true)) ∪ S := by
      ext i
      by_cases hiF : i ∈ F
      · have : i ∈ S → i ∈ F := fun h => hSF h
        simp [hiF]
      · have : i ∉ S := fun h => hiF (hSF h)
        simp [hiF, this]
    rw [this, Finset.card_union_of_disjoint, hS]
    rw [Finset.disjoint_left]
    intro i hi hiS
    simp at hi
    exact hi.1 (hSF hiS)

theorem meets_class (b : Fin N → Bool) (F : Finset (Fin N)) (d : ℕ) (hd : d ≤ F.card)
    (r : ℕ) (hr : r < d + 1) : ∃ x, inCube b F x ∧ wt x % (d + 1) = r := by
  set k := (r + (d + 1) - w0 b F % (d + 1)) % (d + 1) with hk
  have hkd : k ≤ d := Nat.lt_succ_iff.mp (Nat.mod_lt _ (Nat.succ_pos d))
  obtain ⟨x, hx, hw⟩ := interval b F k (le_trans hkd hd)
  refine ⟨x, hx, ?_⟩
  have hm : w0 b F % (d + 1) < d + 1 := Nat.mod_lt _ (Nat.succ_pos d)
  have h2 : w0 b F + (r + (d + 1) - w0 b F % (d + 1)) = r + (d + 1) * (w0 b F / (d + 1) + 1) := by
    have hmd := Nat.mod_add_div (w0 b F) (d + 1)
    rw [Nat.mul_add, Nat.mul_one]
    generalize (d + 1) * (w0 b F / (d + 1)) = P at hmd ⊢
    omega
  rw [hw, hk, Nat.add_mod_mod, h2, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr]

/-- averaging: some residue class mod (d+1) has at most 2^N/(d+1) points -/
theorem small_class (d : ℕ) :
    ∃ r < d + 1, (univ.filter (fun x : Fin N → Bool => wt x % (d + 1) = r)).card * (d + 1)
      ≤ 2 ^ N := by
  classical
  by_contra h
  push Not at h
  have hsum : ∑ r ∈ range (d + 1),
      (univ.filter (fun x : Fin N → Bool => wt x % (d + 1) = r)).card = 2 ^ N := by
    rw [← Finset.card_eq_sum_card_fiberwise (f := fun x : Fin N → Bool => wt x % (d + 1))]
    · simp
    · intro x _
      simp [Nat.mod_lt _ (Nat.succ_pos d)]
  have : ∑ r ∈ range (d + 1), 2 ^ N <
      ∑ r ∈ range (d + 1), (univ.filter (fun x : Fin N → Bool => wt x % (d + 1) = r)).card * (d + 1) :=
    Finset.sum_lt_sum_of_nonempty ⟨0, by simp⟩ (fun r hr => h r (Finset.mem_range.mp hr))
  rw [← Finset.sum_mul, hsum] at this
  simp at this
  nlinarith

end WeightClass

#print axioms WeightClass.interval
#print axioms WeightClass.meets_class
#print axioms WeightClass.small_class
