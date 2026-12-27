import Mathlib

/-!
# The antipodal bit gadget behind Theorem N1 (SUBCUBE-HIT is NEXP-hard)

After the domination step, a point of the SUBCUBE-HIT instance at address `a` is a pair
`(a, w)` with `w : Block = Fin 3 → Bool` (the active data block; inactive blocks are `111`).
* Gadget patterns at `a`: the seven 3-bit patterns `0**,1**,*0*,*1*,**0,**1,*01`.
* Literal tests: `T false = 11*` ("bit = 0") and `T true = 1*1` ("bit = 1").
* A clause is a finite set of (address, literal) pairs; it is hit if some chosen point
  `(a, w)` with `(a, l)` in the clause has `w ∈ T l`.

Main theorem `reduction`: a hitting set of size `≤ 2·|A|` exists iff the CNF is satisfiable.
-/

namespace SubcubeGadget

abbrev Block := Fin 3 → Bool
abbrev Pat := Fin 3 → Option Bool

def inPat (p : Pat) (w : Block) : Prop := ∀ i, p i = none ∨ p i = some (w i)

instance (p : Pat) (w : Block) : Decidable (inPat p w) := by
  unfold inPat; infer_instance

def gadget : List Pat :=
  [![some false, none, none], ![some true, none, none],
   ![none, some false, none], ![none, some true, none],
   ![none, none, some false], ![none, none, some true],
   ![none, some false, some true]]

def T : Bool → Pat
  | false => ![some true, some true, none]
  | true  => ![some true, none, some true]

/-- the two antipodal points encoding bit `l` -/
def pt1 : Bool → Block
  | false => ![true, true, false]
  | true  => ![true, false, true]
def pt2 : Bool → Block
  | false => ![false, false, true]
  | true  => ![false, true, false]

/-- Finite gadget facts, all by `decide`. -/
lemma pair_hits_gadget : ∀ l : Bool, ∀ g ∈ gadget, inPat g (pt1 l) ∨ inPat g (pt2 l) := by
  decide

lemma pair_hits_test : ∀ l : Bool, inPat (T l) (pt1 l) := by decide

lemma two_points_classify : ∀ w w' : Block, (∀ g ∈ gadget, inPat g w ∨ inPat g w') →
    (w = pt1 false ∧ w' = pt2 false) ∨ (w = pt2 false ∧ w' = pt1 false) ∨
    (w = pt1 true ∧ w' = pt2 true) ∨ (w = pt2 true ∧ w' = pt1 true) := by
  decide

lemma test_reads_bit : ∀ l l' : Bool, ∀ w : Block, (w = pt1 l' ∨ w = pt2 l') →
    inPat (T l) w → l = l' := by
  decide

lemma needs_two : ∀ w : Block, ¬ (∀ g ∈ gadget, inPat g w) := by decide

set_option linter.unusedSectionVars false

variable {A : Type} [Fintype A] [DecidableEq A]

/-- `H` hits all gadget patterns and all clauses. -/
def Valid (C : Finset (Finset (A × Bool))) (H : Finset (A × Block)) : Prop :=
  (∀ a, ∀ g ∈ gadget, ∃ w, (a, w) ∈ H ∧ inPat g w) ∧
  (∀ c ∈ C, ∃ p ∈ c, ∃ w, (p.1, w) ∈ H ∧ inPat (T p.2) w)

def Sat (C : Finset (Finset (A × Bool))) : Prop :=
  ∃ σ : A → Bool, ∀ c ∈ C, ∃ p ∈ c, σ p.1 = p.2

def fiber (H : Finset (A × Block)) (a : A) : Finset (A × Block) := H.filter (fun x => x.1 = a)

lemma fiber_two (C : Finset (Finset (A × Bool))) (H : Finset (A × Block)) (hV : Valid C H)
    (a : A) : 2 ≤ (fiber H a).card := by
  obtain ⟨w, hw, hg⟩ := hV.1 a _ (by simp [gadget] : (![some false, none, none] : Pat) ∈ gadget)
  obtain ⟨w', hw', hg'⟩ := hV.1 a _ (by simp [gadget] : (![some true, none, none] : Pat) ∈ gadget)
  have hne : (a, w) ≠ (a, w') := by
    intro h
    have h1 : w = w' := (Prod.mk.inj h).2
    subst h1
    have := hg 0; have := hg' 0
    simp_all
  have hsub : ({(a, w), (a, w')} : Finset (A × Block)) ⊆ fiber H a := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> simp [fiber, hw, hw']
  have := Finset.card_le_card hsub
  rw [Finset.card_pair hne] at this
  exact this

lemma card_eq_sum_fibers (H : Finset (A × Block)) :
    H.card = ∑ a, (fiber H a).card := by
  unfold fiber
  rw [Finset.card_eq_sum_card_fiberwise (f := fun x => x.1) (t := Finset.univ)]
  intro x _; exact Finset.mem_univ _

/-- If every fiber has at least two elements and the total is `≤ 2|A|`, every fiber has exactly
two. -/
lemma fibers_exactly_two (C : Finset (Finset (A × Bool))) (H : Finset (A × Block))
    (hV : Valid C H) (hc : H.card ≤ 2 * Fintype.card A) (a : A) : (fiber H a).card = 2 := by
  have hle : ∀ b ∈ (Finset.univ : Finset A), 2 ≤ (fiber H b).card :=
    fun b _ => fiber_two C H hV b
  have hsum : ∑ b, (fiber H b).card ≤ ∑ _b : A, 2 := by
    rw [← card_eq_sum_fibers]; simpa [Finset.sum_const, mul_comm] using hc
  have heq := (Finset.sum_eq_sum_iff_of_le hle).1 (le_antisymm (Finset.sum_le_sum hle) hsum)
  exact (heq a (Finset.mem_univ a)).symm

theorem reduction (C : Finset (Finset (A × Bool))) :
    (∃ H : Finset (A × Block), Valid C H ∧ H.card ≤ 2 * Fintype.card A) ↔ Sat C := by
  constructor
  · rintro ⟨H, hV, hc⟩
    -- each fiber is exactly two points, which hit the gadget: classify them
    have key : ∀ a, ∃ l : Bool, ∀ w, (a, w) ∈ H → (w = pt1 l ∨ w = pt2 l) := by
      intro a
      have h2 := fibers_exactly_two C H hV hc a
      obtain ⟨x, y, hxy, hfib⟩ := Finset.card_eq_two.1 h2
      have hx : x ∈ fiber H a := by rw [hfib]; simp
      have hy : y ∈ fiber H a := by rw [hfib]; simp
      simp only [fiber, Finset.mem_filter] at hx hy
      obtain ⟨x1, x2⟩ := x
      obtain ⟨y1, y2⟩ := y
      obtain ⟨hxH, hxa⟩ := hx
      obtain ⟨hyH, hya⟩ := hy
      simp only at hxa hya
      rw [hxa] at hxH hxy hfib
      rw [hya] at hyH hxy hfib
      have mem : ∀ w, (a, w) ∈ H → w = x2 ∨ w = y2 := by
        intro w hw
        have : (a, w) ∈ fiber H a := by simp [fiber, hw]
        rw [hfib] at this
        simpa using this
      have hg : ∀ g ∈ gadget, inPat g x2 ∨ inPat g y2 := by
        intro g hgm
        obtain ⟨w, hw, hgw⟩ := hV.1 a g hgm
        rcases mem w hw with rfl | rfl
        · exact Or.inl hgw
        · exact Or.inr hgw
      have hl := two_points_classify x2 y2 hg
      have pick : ∃ l : Bool, (x2 = pt1 l ∨ x2 = pt2 l) ∧ (y2 = pt1 l ∨ y2 = pt2 l) := by
        rcases hl with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact ⟨false, Or.inl h1, Or.inr h2⟩
        · exact ⟨false, Or.inr h1, Or.inl h2⟩
        · exact ⟨true, Or.inl h1, Or.inr h2⟩
        · exact ⟨true, Or.inr h1, Or.inl h2⟩
      obtain ⟨l, hl1, hl2⟩ := pick
      refine ⟨l, fun w hw => ?_⟩
      rcases mem w hw with rfl | rfl
      · exact hl1
      · exact hl2
    choose σ hσ using key
    refine ⟨σ, fun c hc' => ?_⟩
    obtain ⟨p, hp, w, hw, ht⟩ := hV.2 c hc'
    exact ⟨p, hp, (test_reads_bit p.2 (σ p.1) w (hσ p.1 w hw) ht).symm⟩
  · rintro ⟨σ, hσ⟩
    let H : Finset (A × Block) :=
      Finset.univ.biUnion (fun a => {(a, pt1 (σ a)), (a, pt2 (σ a))})
    refine ⟨H, ⟨?_, ?_⟩, ?_⟩
    · intro a g hg
      rcases pair_hits_gadget (σ a) g hg with h | h
      · exact ⟨pt1 (σ a), Finset.mem_biUnion.2 ⟨a, Finset.mem_univ _, by simp⟩, h⟩
      · exact ⟨pt2 (σ a), Finset.mem_biUnion.2 ⟨a, Finset.mem_univ _, by simp⟩, h⟩
    · intro c hc'
      obtain ⟨p, hp, hpσ⟩ := hσ c hc'
      refine ⟨p, hp, pt1 (σ p.1), Finset.mem_biUnion.2 ⟨p.1, Finset.mem_univ _, by simp⟩, ?_⟩
      rw [hpσ]; exact pair_hits_test p.2
    · calc H.card ≤ ∑ a, ({(a, pt1 (σ a)), (a, pt2 (σ a))} : Finset (A × Block)).card :=
            Finset.card_biUnion_le
        _ ≤ ∑ _a : A, 2 := Finset.sum_le_sum (fun a _ => Finset.card_le_two)
        _ = 2 * Fintype.card A := by simp [Finset.sum_const, mul_comm]

/-- Lower bound: every valid hitting set has at least `2|A|` points. -/
theorem lower_bound (C : Finset (Finset (A × Bool))) (H : Finset (A × Block)) (hV : Valid C H) :
    2 * Fintype.card A ≤ H.card := by
  rw [card_eq_sum_fibers]
  calc 2 * Fintype.card A = ∑ _a : A, 2 := by simp [Finset.sum_const, mul_comm]
    _ ≤ ∑ a, (fiber H a).card := Finset.sum_le_sum (fun a _ => fiber_two C H hV a)

end SubcubeGadget

#print axioms SubcubeGadget.reduction
#print axioms SubcubeGadget.lower_bound
