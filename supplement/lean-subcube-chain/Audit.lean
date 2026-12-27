import NonVacuity
import GrayFacts

/-! Audit: axioms of every main statement, and a sanity check that `Gray.gray` is the binary
reflected Gray code `x ⊕ ⌊x/2⌋` (MSB first) for `n = 4`. -/

/-- `x ⊕ ⌊x/2⌋`, bit `i` counted from the most significant end of `n` bits. -/
def brgcBit (n x : ℕ) (i : Fin n) : Bool := Nat.testBit (x ^^^ (x / 2)) (n - 1 - i.val)

example : ∀ x : Fin 16, ∀ i : Fin 4, Gray.gray 4 x.val i = brgcBit 4 x.val i := by decide

#print axioms SubcubeHit.lower_bound
#print axioms SubcubeHit.reduction
#print axioms SubcubeHit.exact_budget
#print axioms Gray.grayF_bijective
#print axioms Gray.gray_adj
#print axioms Gray.gray_parity
#print axioms Gray.edge_form
#print axioms Gray.edge_complete
#print axioms TilingN1.sat_iff_tiling
#print axioms TilingN1.N1
#print axioms TilingN1.N1_exact
#print axioms ThmB.reach_pre
#print axioms ThmB.reach_str
#print axioms ThmB.upper
#print axioms ThmB.lower
#print axioms ThmB.thmB
#print axioms ThmB.thmB_bounds
#print axioms ThmB.FB_sso
#print axioms EndToEnd.tiling_iff_pfdm
#print axioms EndToEnd.tiling_iff_pfdm2
#print axioms EndToEnd.F2_FB_sso
#print axioms NonVacuity.hT_ok
#print axioms NonVacuity.tiling_iff_pfdm_trie
