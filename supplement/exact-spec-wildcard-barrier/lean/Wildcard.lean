import Mathlib

/-!
# The wildcard identity: robust version of the N1 gadget reduction

Abstract model (after the domination step, as in `supplement/subcube-hit/lean/Gadget.lean`):
a point at address `a` is `(a, w)` with `w : Block = Fin 3 → Bool` (the active block).
A clause is a pair `(lits, bots)`:
* `lits : Finset (A × Bool)`: the literal tests `T l` placed on the active block of `a`;
* `bots : Finset A`: addresses whose active block carries the "false" test `⊥ = 111`.
A point `(a, w)` hits the clause iff `(a,l) ∈ lits ∧ w ∈ T l` or `a ∈ bots ∧ w ∈ ⊥`.

Main results:
* `robust_lower`: every valid hitting set `H` yields an assignment `σ` and a set `W` of
  "wildcard" addresses meeting every clause violated by `σ`, with `2|A| + |W| ≤ |H|`.
* `robust_upper`: conversely every such `(σ, W)` gives a valid `H` with `|H| ≤ 2|A| + |W|`.
  Together: `h = 2|A| + min_σ τ(Viol σ)` (the wildcard identity).
* `gap`: if every assignment violates at least `v` clauses and every address lies in at most
  `D` clauses, every valid `H` satisfies `D * (2|A|) + v ≤ D * |H|`.
-/

namespace Wildcard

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

/-- the "false literal" `⊥ = 111` -/
def bot : Pat := ![some true, some true, some true]

def one : Block := ![true, true, true]

def pt1 : Bool → Block
  | false => ![true, true, false]
  | true  => ![true, false, true]
def pt2 : Bool → Block
  | false => ![false, false, true]
  | true  => ![false, true, false]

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
/-- the pair of a definite address never passes `⊥` -/
lemma pair_misses_bot : ∀ l : Bool, ∀ w : Block, (w = pt1 l ∨ w = pt2 l) → ¬ inPat bot w := by
  decide
/-- `111` passes every literal test and `⊥` -/
lemma one_hits_T : ∀ l : Bool, inPat (T l) one := by decide
lemma one_hits_bot : inPat bot one := by decide

set_option linter.unusedSectionVars false

variable {A : Type} [Fintype A] [DecidableEq A]

abbrev Clause (A : Type) := Finset (A × Bool) × Finset A

def hitsClause (c : Clause A) (a : A) (w : Block) : Prop :=
  (∃ l, (a, l) ∈ c.1 ∧ inPat (T l) w) ∨ (a ∈ c.2 ∧ inPat bot w)

def Valid (C : Finset (Clause A)) (H : Finset (A × Block)) : Prop :=
  (∀ a, ∀ g ∈ gadget, ∃ w, (a, w) ∈ H ∧ inPat g w) ∧
  (∀ c ∈ C, ∃ a w, (a, w) ∈ H ∧ hitsClause c a w)

def satBy (σ : A → Bool) (c : Clause A) : Prop := ∃ p ∈ c.1, σ p.1 = p.2

instance (σ : A → Bool) (c : Clause A) : Decidable (satBy σ c) := by
  unfold satBy; infer_instance

/-- the addresses mentioned by a clause -/
def addr (c : Clause A) : Finset A := c.1.image Prod.fst ∪ c.2

def fiber (H : Finset (A × Block)) (a : A) : Finset (A × Block) := H.filter (fun x => x.1 = a)

lemma fiber_two (C : Finset (Clause A)) (H : Finset (A × Block)) (hV : Valid C H)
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

/-- A fiber of size exactly two that hits the gadget is a pair `pt1 l, pt2 l`. -/
lemma classify_fiber (C : Finset (Clause A)) (H : Finset (A × Block)) (hV : Valid C H) (a : A)
    (h2 : (fiber H a).card = 2) : ∃ l : Bool, ∀ w, (a, w) ∈ H → (w = pt1 l ∨ w = pt2 l) := by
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

/-- **Robust lower bound.** -/
theorem robust_lower (C : Finset (Clause A)) (H : Finset (A × Block)) (hV : Valid C H) :
    ∃ σ : A → Bool, ∃ W : Finset A,
      (∀ c ∈ C, ¬ satBy σ c → ∃ a ∈ W, a ∈ addr c) ∧ 2 * Fintype.card A + W.card ≤ H.card := by
  classical
  let W : Finset A := Finset.univ.filter (fun a => (fiber H a).card ≠ 2)
  have key : ∀ a, ∃ l : Bool, a ∉ W → ∀ w, (a, w) ∈ H → (w = pt1 l ∨ w = pt2 l) := by
    intro a
    by_cases ha : a ∈ W
    · exact ⟨false, fun h => absurd ha h⟩
    · have h2 : (fiber H a).card = 2 := by
        simpa [W] using ha
      obtain ⟨l, hl⟩ := classify_fiber C H hV a h2
      exact ⟨l, fun _ => hl⟩
  choose σ hσ using key
  refine ⟨σ, W, ?_, ?_⟩
  · intro c hc hns
    obtain ⟨a, w, hw, hhit⟩ := hV.2 c hc
    by_cases ha : a ∈ W
    · refine ⟨a, ha, ?_⟩
      rcases hhit with ⟨l, hl, _⟩ | ⟨hb, _⟩
      · exact Finset.mem_union_left _ (Finset.mem_image.2 ⟨(a, l), hl, rfl⟩)
      · exact Finset.mem_union_right _ hb
    · exfalso
      have hpair := hσ a ha w hw
      rcases hhit with ⟨l, hl, ht⟩ | ⟨_, hb⟩
      · have := test_reads_bit l (σ a) w hpair ht
        exact hns ⟨(a, l), hl, this.symm⟩
      · exact pair_misses_bot (σ a) w hpair hb
  · rw [card_eq_sum_fibers]
    have hle : ∀ a ∈ (Finset.univ : Finset A),
        (2 + if a ∈ W then 1 else 0) ≤ (fiber H a).card := by
      intro a _
      have h2 := fiber_two C H hV a
      by_cases ha : a ∈ W
      · have : (fiber H a).card ≠ 2 := by simpa [W] using ha
        simp only [ha, ite_true]; omega
      · simp [ha, h2]
    calc 2 * Fintype.card A + W.card
        = ∑ a : A, (2 + if a ∈ W then 1 else 0) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, smul_eq_mul,
            Finset.sum_boole]
          simp [mul_comm]
      _ ≤ ∑ a, (fiber H a).card := Finset.sum_le_sum hle

/-- **Upper bound.** -/
theorem robust_upper (C : Finset (Clause A)) (σ : A → Bool) (W : Finset A)
    (hW : ∀ c ∈ C, ¬ satBy σ c → ∃ a ∈ W, a ∈ addr c) :
    ∃ H : Finset (A × Block), Valid C H ∧ H.card ≤ 2 * Fintype.card A + W.card := by
  classical
  let H0 : Finset (A × Block) :=
    Finset.univ.biUnion (fun a => {(a, pt1 (σ a)), (a, pt2 (σ a))})
  let H1 : Finset (A × Block) := W.image (fun a => (a, one))
  refine ⟨H0 ∪ H1, ⟨?_, ?_⟩, ?_⟩
  · intro a g hg
    rcases pair_hits_gadget (σ a) g hg with h | h
    · exact ⟨pt1 (σ a), Finset.mem_union_left _
        (Finset.mem_biUnion.2 ⟨a, Finset.mem_univ _, by simp⟩), h⟩
    · exact ⟨pt2 (σ a), Finset.mem_union_left _
        (Finset.mem_biUnion.2 ⟨a, Finset.mem_univ _, by simp⟩), h⟩
  · intro c hc
    by_cases hs : satBy σ c
    · obtain ⟨p, hp, hpσ⟩ := hs
      refine ⟨p.1, pt1 (σ p.1), Finset.mem_union_left _
        (Finset.mem_biUnion.2 ⟨p.1, Finset.mem_univ _, by simp⟩), Or.inl ⟨p.2, ?_, ?_⟩⟩
      · simpa using hp
      · rw [hpσ]; exact pair_hits_test p.2
    · obtain ⟨a, haW, hac⟩ := hW c hc hs
      refine ⟨a, one, Finset.mem_union_right _ (Finset.mem_image.2 ⟨a, haW, rfl⟩), ?_⟩
      rcases Finset.mem_union.1 hac with h | h
      · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 h
        exact Or.inl ⟨p.2, by simpa using hp, one_hits_T p.2⟩
      · exact Or.inr ⟨h, one_hits_bot⟩
  · calc (H0 ∪ H1).card ≤ H0.card + H1.card := Finset.card_union_le _ _
      _ ≤ 2 * Fintype.card A + W.card := by
        gcongr
        · calc H0.card ≤ ∑ a, ({(a, pt1 (σ a)), (a, pt2 (σ a))} : Finset (A × Block)).card :=
                Finset.card_biUnion_le
            _ ≤ ∑ _a : A, 2 := Finset.sum_le_sum (fun a _ => Finset.card_le_two)
            _ = 2 * Fintype.card A := by simp [Finset.sum_const, mul_comm]
        · exact Finset.card_image_le

/-- **Gap transfer.** If every assignment violates at least `v` clauses and every address is
mentioned by at most `D` clauses, then every valid hitting set has `D·2|A| + v ≤ D·|H|`. -/
theorem gap (C : Finset (Clause A)) (D v : ℕ)
    (hdeg : ∀ a, (C.filter (fun c => a ∈ addr c)).card ≤ D)
    (hv : ∀ σ : A → Bool, v ≤ (C.filter (fun c => ¬ satBy σ c)).card)
    (H : Finset (A × Block)) (hV : Valid C H) :
    D * (2 * Fintype.card A) + v ≤ D * H.card := by
  classical
  obtain ⟨σ, W, hW, hcard⟩ := robust_lower C H hV
  have hsub : C.filter (fun c => ¬ satBy σ c) ⊆ W.biUnion (fun a => C.filter (fun c => a ∈ addr c)) := by
    intro c hc
    rw [Finset.mem_filter] at hc
    obtain ⟨a, haW, hac⟩ := hW c hc.1 hc.2
    exact Finset.mem_biUnion.2 ⟨a, haW, Finset.mem_filter.2 ⟨hc.1, hac⟩⟩
  have h1 : v ≤ D * W.card := by
    calc v ≤ (C.filter (fun c => ¬ satBy σ c)).card := hv σ
      _ ≤ (W.biUnion (fun a => C.filter (fun c => a ∈ addr c))).card := Finset.card_le_card hsub
      _ ≤ ∑ a ∈ W, (C.filter (fun c => a ∈ addr c)).card := Finset.card_biUnion_le
      _ ≤ ∑ _a ∈ W, D := Finset.sum_le_sum (fun a _ => hdeg a)
      _ = D * W.card := by simp [Finset.sum_const, mul_comm]
  calc D * (2 * Fintype.card A) + v ≤ D * (2 * Fintype.card A) + D * W.card := by omega
    _ = D * (2 * Fintype.card A + W.card) := by ring
    _ ≤ D * H.card := Nat.mul_le_mul_left D hcard

/-- **Gap transfer for tests.** Clauses are grouped into tests `cl g` (each test is a CNF).
If every assignment fails at least `v` tests (some clause of the test is violated) and every
address is mentioned by at most `D` tests, then every valid hitting set of the union satisfies
`D·2|A| + v ≤ D·|H|`. (Needed when a test is a CNF with many clauses, e.g. "label ≠ y" for all
invalid `y`: counting clauses would give an exponential `D`.) -/
theorem gap_tests {G : Type} [Fintype G] [DecidableEq G] (cl : G → Finset (Clause A))
    (D v : ℕ)
    (hdeg : ∀ a, (Finset.univ.filter (fun g => ∃ c ∈ cl g, a ∈ addr c)).card ≤ D)
    (hv : ∀ σ : A → Bool, v ≤ (Finset.univ.filter (fun g => ∃ c ∈ cl g, ¬ satBy σ c)).card)
    (H : Finset (A × Block)) (hV : Valid (Finset.univ.biUnion cl) H) :
    D * (2 * Fintype.card A) + v ≤ D * H.card := by
  classical
  obtain ⟨σ, W, hW, hcard⟩ := robust_lower _ H hV
  have hsub : Finset.univ.filter (fun g => ∃ c ∈ cl g, ¬ satBy σ c) ⊆
      W.biUnion (fun a => Finset.univ.filter (fun g => ∃ c ∈ cl g, a ∈ addr c)) := by
    intro g hg
    rw [Finset.mem_filter] at hg
    obtain ⟨c, hc, hns⟩ := hg.2
    obtain ⟨a, haW, hac⟩ := hW c (Finset.mem_biUnion.2 ⟨g, Finset.mem_univ _, hc⟩) hns
    exact Finset.mem_biUnion.2 ⟨a, haW, Finset.mem_filter.2 ⟨Finset.mem_univ _, c, hc, hac⟩⟩
  have h1 : v ≤ D * W.card := by
    calc v ≤ _ := hv σ
      _ ≤ _ := Finset.card_le_card hsub
      _ ≤ ∑ a ∈ W, (Finset.univ.filter (fun g => ∃ c ∈ cl g, a ∈ addr c)).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ _a ∈ W, D := Finset.sum_le_sum (fun a _ => hdeg a)
      _ = D * W.card := by simp [Finset.sum_const, mul_comm]
  calc D * (2 * Fintype.card A) + v ≤ D * (2 * Fintype.card A) + D * W.card := by omega
    _ = D * (2 * Fintype.card A + W.card) := by ring
    _ ≤ D * H.card := Nat.mul_le_mul_left D hcard

/-- YES side: a satisfying assignment gives a hitting set of size exactly `≤ 2|A|`. -/
theorem yes_side (C : Finset (Clause A)) (σ : A → Bool) (hσ : ∀ c ∈ C, satBy σ c) :
    ∃ H : Finset (A × Block), Valid C H ∧ H.card ≤ 2 * Fintype.card A := by
  obtain ⟨H, hV, hc⟩ := robust_upper C σ ∅ (fun c hc hns => absurd (hσ c hc) hns)
  exact ⟨H, hV, by simpa using hc⟩

/-- Cap: every instance whose clauses each mention an address has `h ≤ 3|A|`. -/
theorem cap (C : Finset (Clause A)) (hne : ∀ c ∈ C, (addr c).Nonempty) :
    ∃ H : Finset (A × Block), Valid C H ∧ H.card ≤ 3 * Fintype.card A := by
  obtain ⟨H, hV, hc⟩ := robust_upper C (fun _ => false) Finset.univ
    (fun c hc _ => by obtain ⟨a, ha⟩ := hne c hc; exact ⟨a, Finset.mem_univ _, ha⟩)
  exact ⟨H, hV, by simp [Finset.card_univ] at hc; omega⟩

/-- LP fact behind `τ* = 2|A|`: the four points `pt1 0, pt2 0, pt1 1, pt2 1`, each with weight
`1/2`, give weight exactly `1` to every gadget pattern (two of the four lie in it) and weight
`1/2` to every literal test (exactly one of the four lies in it). -/
lemma half_cover_gadget : ∀ g ∈ gadget,
    ([pt1 false, pt2 false, pt1 true, pt2 true].filter (fun w => decide (inPat g w))).length = 2 := by
  decide
lemma half_cover_test : ∀ l : Bool,
    ([pt1 false, pt2 false, pt1 true, pt2 true].filter (fun w => decide (inPat (T l) w))).length = 1 := by
  decide

end Wildcard

#print axioms Wildcard.robust_lower
#print axioms Wildcard.robust_upper
#print axioms Wildcard.gap
#print axioms Wildcard.gap_tests
#print axioms Wildcard.yes_side
#print axioms Wildcard.cap
#print axioms Wildcard.half_cover_gadget
#print axioms Wildcard.half_cover_test
#print axioms Wildcard.two_points_classify
