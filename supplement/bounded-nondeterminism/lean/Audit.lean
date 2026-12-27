import Mathlib

/-!
# Block-increment criterion and the h-event characterization (proof.md §3.2)

Digits are little-endian lists of naturals in base `q ≥ 2` (in the paper q = 2^b and the
most significant block is read first; the reversal is immaterial).
-/

namespace BlockInc

/-- little-endian value in base q -/
def val (q : ℕ) : List ℕ → ℕ
  | [] => 0
  | d :: z => d + q * val q z

/-- all digits equal q-1 (the event `Ones`) -/
def allMax (q : ℕ) : List ℕ → Prop
  | [] => True
  | d :: z => d = q - 1 ∧ allMax q z

/-- digitwise increment test with incoming carry `c`: digit j of `z'` must be
`(z_j + g_j) mod q` where `g_j` = (c and all less significant digits are q-1). -/
def incOK (q : ℕ) : Bool → List ℕ → List ℕ → Prop
  | _, [], [] => True
  | c, d :: z, d' :: z' =>
      d' = (d + (if c then 1 else 0)) % q ∧ incOK q (c && decide (d = q - 1)) z z'
  | _, _, _ => False

def Digits (q : ℕ) (z : List ℕ) : Prop := ∀ d ∈ z, d < q

lemma split_eq {q d' e a b : ℕ} (hq : 0 < q) (h1 : d' < q) (h2 : e < q) :
    d' + q * a = e + q * b ↔ d' = e ∧ a = b := by
  constructor
  · intro h
    have hm := congrArg (· % q) h
    simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at hm
    subst hm
    refine ⟨rfl, ?_⟩
    have : q * a = q * b := by omega
    exact Nat.eq_of_mul_eq_mul_left hq this
  · rintro ⟨rfl, rfl⟩; rfl

/-- **Block-increment criterion** (with carry). -/
theorem inc_iff (q : ℕ) (hq : 2 ≤ q) : ∀ (z z' : List ℕ) (c : Bool),
    Digits q z → Digits q z' → z.length = z'.length →
    (val q z' = val q z + (if c then 1 else 0) ↔ ¬ (c = true ∧ allMax q z) ∧ incOK q c z z') := by
  intro z
  induction z with
  | nil =>
    intro z' c _ _ hl
    cases z' with
    | nil => cases c <;> simp [val, allMax, incOK]
    | cons _ _ => simp at hl
  | cons d z ih =>
    intro z' c hz hz' hl
    cases z' with
    | nil => simp at hl
    | cons d' z' =>
      have hd : d < q := hz d (by simp)
      have hd' : d' < q := hz' d' (by simp)
      have hzt : Digits q z := fun x hx => hz x (by simp [hx])
      have hzt' : Digits q z' := fun x hx => hz' x (by simp [hx])
      have hlt : z.length = z'.length := by simpa using hl
      simp only [val, allMax, incOK]
      by_cases hc : c = true ∧ d = q - 1
      · obtain ⟨rfl, hdq⟩ := hc
        have ih' := ih z' true hzt hzt' hlt
        simp only [ite_true] at ih' ⊢
        have hdq1 : d + 1 = q := by omega
        have hmod : (d + 1) % q = 0 := by rw [hdq1]; exact Nat.mod_self q
        rw [hmod]
        have hcar : (true && decide (d = q - 1)) = true := by simp [hdq]
        rw [hcar]
        have e1 : d + q * val q z + 1 = 0 + q * (val q z + 1) := by rw [mul_add]; omega
        rw [e1, split_eq (by omega) hd' (by omega), ih']
        simp only [true_and, hdq]
        tauto
      · have hcar : (c && decide (d = q - 1)) = false := by
          cases c <;> simp_all
        rw [hcar]
        have ih' := ih z' false hzt hzt' hlt
        simp only [Bool.false_eq_true, ite_false, add_zero, false_and, not_false_eq_true,
          true_and] at ih'
        have hlt2 : d + (if c then 1 else 0) < q := by
          cases c
          · simp; exact hd
          · simp at hc ⊢; omega
        have hm : (d + (if c then 1 else 0)) % q = d + (if c then 1 else 0) :=
          Nat.mod_eq_of_lt hlt2
        rw [hm]
        have e1 : d + q * val q z + (if c then 1 else 0) =
            (d + (if c then 1 else 0)) + q * val q z := by omega
        rw [e1, split_eq (by omega) hd' hlt2, ih']
        constructor
        · rintro ⟨h0, h2⟩
          exact ⟨fun h => hc ⟨h.1, h.2.1⟩, h0, h2⟩
        · rintro ⟨_, h0, h2⟩; exact ⟨h0, h2⟩

/-- the value map is injective on digit lists of equal length. -/
lemma val_inj (q : ℕ) (hq : 2 ≤ q) : ∀ z z' : List ℕ,
    Digits q z → Digits q z' → z.length = z'.length → (val q z' = val q z ↔ z' = z) := by
  intro z
  induction z with
  | nil => intro z' _ _ hl; cases z' with
    | nil => simp
    | cons _ _ => simp at hl
  | cons d z ih =>
    intro z' hz hz' hl
    cases z' with
    | nil => simp at hl
    | cons d' z' =>
      have hd : d < q := hz d (by simp)
      have hd' : d' < q := hz' d' (by simp)
      have hzt : Digits q z := fun x hx => hz x (by simp [hx])
      have hzt' : Digits q z' := fun x hx => hz' x (by simp [hx])
      have hlt : z.length = z'.length := by simpa using hl
      simp only [val, List.cons.injEq]
      rw [split_eq (by omega) hd' hd, ih z' hzt hzt' hlt]

/-- An address is a pair of digit lists (x, y) of length β each. -/
def Hadj (q : ℕ) (x y x' y' : List ℕ) : Prop := val q y' = val q y ∧ val q x' = val q x + 1

/-- **(★h) event characterization**: a horizontally-claimed pair of addresses is *not*
horizontally adjacent iff one of the events `Diff` (on y), `Ones_X`, or a failure of the
digitwise increment test (some `IncX_j`) holds. -/
theorem not_hadj_iff (q : ℕ) (hq : 2 ≤ q) (x y x' y' : List ℕ)
    (hx : Digits q x) (hy : Digits q y) (hx' : Digits q x') (hy' : Digits q y')
    (hlx : x.length = x'.length) (hly : y.length = y'.length) :
    ¬ Hadj q x y x' y' ↔ (y' ≠ y ∨ allMax q x ∨ ¬ incOK q true x x') := by
  unfold Hadj
  rw [val_inj q hq y y' hy hy' hly]
  have h := inc_iff q hq x x' true hx hx' hlx
  simp only [ite_true, true_and] at h
  rw [h]
  tauto

/-- `incOK` unfolded into the per-digit events `IncX_j` of the paper:
digit j of z' equals (z_j + g_j) mod q, where g_j = [c and all digits below j are q-1]. -/
theorem incOK_iff_digits (q : ℕ) : ∀ (z z' : List ℕ) (c : Bool),
    incOK q c z z' ↔ z.length = z'.length ∧ ∀ j, j < z.length →
      z'.getD j 0 = (z.getD j 0 + (if (c = true ∧ ∀ i, i < j → z.getD i 0 = q - 1) then 1 else 0)) % q := by
  intro z
  induction z with
  | nil => intro z' c; cases z' <;> simp [incOK]
  | cons d z ih =>
    intro z' c
    cases z' with
    | nil => simp [incOK]
    | cons d' z' =>
      simp only [incOK, ih, List.length_cons, add_left_inj]
      constructor
      · rintro ⟨h0, hl, h1⟩
        refine ⟨hl, ?_⟩
        intro j hj
        cases j with
        | zero => simpa using h0
        | succ j =>
          have := h1 j (by omega)
          simp only [List.getD_cons_succ]
          rw [this]
          congr 2
          apply if_congr _ rfl rfl
          constructor
          · rintro ⟨hc, hall⟩
            have hc' : c = true := by cases c <;> simp_all
            refine ⟨hc', ?_⟩
            intro i hi
            cases i with
            | zero => simp; cases c <;> simp_all
            | succ i => simpa using hall i (by omega)
          · rintro ⟨hc, hall⟩
            refine ⟨?_, ?_⟩
            · have := hall 0 (by omega); simp at this; simp [hc, this]
            · intro i hi; simpa using hall (i+1) (by omega)
      · rintro ⟨hl, h⟩
        refine ⟨?_, hl, ?_⟩
        · simpa using h 0 (by omega)
        · intro j hj
          have := h (j+1) (by omega)
          simp only [List.getD_cons_succ] at this
          rw [this]
          congr 2
          apply if_congr _ rfl rfl
          constructor
          · rintro ⟨hc, hall⟩
            refine ⟨?_, ?_⟩
            · have := hall 0 (by omega); simp at this; simp [hc, this]
            · intro i hi; simpa using hall (i+1) (by omega)
          · rintro ⟨hc, hall⟩
            have hc' : c = true := by cases c <;> simp_all
            refine ⟨hc', ?_⟩
            intro i hi
            cases i with
            | zero => simp; cases c <;> simp_all
            | succ i => simpa using hall i (by omega)

end BlockInc

#print axioms BlockInc.inc_iff
#print axioms BlockInc.not_hadj_iff
#print axioms BlockInc.incOK_iff_digits
#print axioms BlockInc.val_inj
