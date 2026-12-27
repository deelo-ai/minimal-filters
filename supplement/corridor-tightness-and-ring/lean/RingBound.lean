import Mathlib.Data.Nat.Choose.Basic
/-!
Finite part of Theorem R (track conjC): for every n in [7, 20] and every h in [1, n-1],
max(A(h), B(h)) >= 2^n - 1, where (no-permutation variant, |W| <= n-1):
  top  = min(h+1, n-1)
  A(h) = sum_{k=h+2}^{n} C(n,k) + (h+1) C(n,h+1)   if h+1 <= top
       = sum_{k=h+1}^{n} C(n,k)                     otherwise (h = n-1)
  B(h) = max_{2<=k<=top} k C(n,k)
Checked by `decide` (kernel evaluation; no native_decide).
-/
def sumC (n lo : Nat) : Nat := ((List.range (n + 1)).filter (fun k => lo ≤ k)).foldl (fun s k => s + n.choose k) 0

def boundA (n h : Nat) : Nat :=
  if h + 1 ≤ min (h + 1) (n - 1) then sumC n (h + 2) + (h + 1) * n.choose (h + 1)
  else sumC n (h + 1)

def boundB (n h : Nat) : Nat :=
  ((List.range (n + 1)).filter (fun k => 2 ≤ k ∧ k ≤ min (h + 1) (n - 1))).foldl
    (fun m k => max m (k * n.choose k)) 0

def okN (n : Nat) : Bool :=
  (List.range n).all (fun h => h = 0 ∨ decide (2 ^ n - 1 ≤ max (boundA n h) (boundB n h)))

def okRange : Bool := (List.range 21).all (fun n => n < 7 ∨ okN n)

theorem ring_finite_7_20 : okRange = true := by decide

-- sanity: the inequality genuinely fails at n = 6 (so the check is not vacuous)
theorem ring_fails_6 : okN 6 = false := by decide

#print axioms ring_finite_7_20
