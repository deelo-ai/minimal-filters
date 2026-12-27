import Mathlib

/-!
# SUBCUBE-HIT on genuine points: the antipodal gadget and the exact budget (Theorem N1 core)

This strengthens `supplement/subcube-hit/lean/Gadget.lean`. There, points were already reduced
("dominated") to pairs `(address, active block)`. Here, points are arbitrary 0/1 vectors
`σ : ι → Bool` over the coordinate set `ι = AB ⊕ (J × Fin 3)`: address bits `AB` and `J` data
blocks of three bits. Patterns are arbitrary vectors `ι → Option Bool` (`none` = `*`).
No domination step is assumed.

* `act : (AB → Bool) → J` is the active block of an address.
* A clause `c` is an address subcube `c.α : AB → Option Bool` together with a literal
  `c.lit a` for every address `a ∈ c.α`. It is well formed if `act` is injective on `c.α`.
* `clausePat act c` is the pattern `pat(α, L)` of README.md §4.2: address part `α`, block
  `act a` equal to `T (lit a)` for `a ∈ α`, all other blocks `***`.
* `gadPat act a γ` is the P1 pattern: address `a`, block `act a = γ`, all other blocks `111`.

Main results:
* `lower_bound` : every hitting set of `Fam act C` has at least `2 · |Addr|` points;
* `reduction`   : a hitting set of size `≤ 2 · |Addr|` exists iff the clause set is satisfiable;
* `exact_budget` : the two together, `h = 2|Addr|` iff satisfiable, phrased with `IsMinHit`.
-/

namespace SubcubeHit

set_option linter.unusedSectionVars false
set_option linter.deprecated false

/-- `σ` hits the pattern (subcube) `p`. -/
def Hits {ι : Type*} (σ : ι → Bool) (p : ι → Option Bool) : Prop :=
  ∀ i, p i = none ∨ p i = some (σ i)

instance {ι : Type*} [Fintype ι] (σ : ι → Bool) (p : ι → Option Bool) :
    Decidable (Hits σ p) := by
  unfold Hits; infer_instance

/-- `H` hits every pattern of the family `F`. -/
def HitsAll {ι : Type*} (H : Finset (ι → Bool)) (F : Set (ι → Option Bool)) : Prop :=
  ∀ p ∈ F, ∃ σ ∈ H, Hits σ p

/-! ## The 3-bit gadget (Lemma N.1), all by `decide` -/

abbrev Block := Fin 3 → Bool
abbrev BPat := Fin 3 → Option Bool

instance instDecHitsBlock (w : Block) (g : BPat) : Decidable (Hits w g) := by
  unfold Hits; infer_instance

def gadget : List BPat :=
  [![some false, none, none], ![some true, none, none],
   ![none, some false, none], ![none, some true, none],
   ![none, none, some false], ![none, none, some true],
   ![none, some false, some true]]

/-- `T false = 11*`, `T true = 1*1`. -/
def T : Bool → BPat
  | false => ![some true, some true, none]
  | true  => ![some true, none, some true]

def pt1 : Bool → Block
  | false => ![true, true, false]
  | true  => ![true, false, true]
def pt2 : Bool → Block
  | false => ![false, false, true]
  | true  => ![false, true, false]

lemma pair_hits_gadget : ∀ l : Bool, ∀ g ∈ gadget, Hits (pt1 l) g ∨ Hits (pt2 l) g := by
  decide

lemma pair_hits_test : ∀ l : Bool, Hits (pt1 l) (T l) := by decide

lemma two_points_classify : ∀ w w' : Block, (∀ g ∈ gadget, Hits w g ∨ Hits w' g) →
    (w = pt1 false ∧ w' = pt2 false) ∨ (w = pt2 false ∧ w' = pt1 false) ∨
    (w = pt1 true ∧ w' = pt2 true) ∨ (w = pt2 true ∧ w' = pt1 true) := by
  decide

lemma test_reads_bit : ∀ l l' : Bool, ∀ w : Block, (w = pt1 l' ∨ w = pt2 l') →
    Hits w (T l) → l = l' := by
  decide

lemma needs_two : ∀ w : Block, ¬ (∀ g ∈ gadget, Hits w g) := by decide

/-- (d) of Lemma N.1: the tests fix only ones. -/
lemma T_only_ones : ∀ (l : Bool) (r : Fin 3), T l r = none ∨ T l r = some true := by decide

lemma g0_mem : (![some false, none, none] : BPat) ∈ gadget := by simp [gadget]
lemma g1_mem : (![some true, none, none] : BPat) ∈ gadget := by simp [gadget]

/-! ## The layout -/

variable {AB J : Type} [Fintype AB] [DecidableEq AB] [Fintype J] [DecidableEq J]

abbrev Addr (AB : Type) := AB → Bool
abbrev Coord (AB J : Type) := AB ⊕ (J × Fin 3)

def addrOf (σ : Coord AB J → Bool) : Addr AB := fun b => σ (Sum.inl b)
def blockOf (σ : Coord AB J → Bool) (j : J) : Block := fun r => σ (Sum.inr (j, r))

/-- A clause: an address subcube and a literal for each of its addresses. -/
structure Clause (AB : Type) where
  α : AB → Option Bool
  lit : Addr AB → Bool

/-- `act` is injective on the addresses of the clause. -/
def WF (act : Addr AB → J) (c : Clause AB) : Prop :=
  ∀ a a', Hits a c.α → Hits a' c.α → act a = act a' → a = a'

/-- The pattern `pat(α, L)`. -/
noncomputable def clausePat (act : Addr AB → J) (c : Clause AB) : Coord AB J → Option Bool
  | Sum.inl b => c.α b
  | Sum.inr (j, r) =>
      if h : ∃ a, Hits a c.α ∧ act a = j then T (c.lit h.choose) r else none

/-- The P1 pattern at address `a` for `γ ∈ gadget`. -/
def gadPat (act : Addr AB → J) (a : Addr AB) (γ : BPat) : Coord AB J → Option Bool
  | Sum.inl b => some (a b)
  | Sum.inr (j, r) => if j = act a then γ r else some true

/-- The family `𝓕 = P1 ∪ {pat(α,L) : clauses}`. -/
def Fam (act : Addr AB → J) (C : Set (Clause AB)) : Set (Coord AB J → Option Bool) :=
  {p | (∃ a, ∃ γ ∈ gadget, p = gadPat act a γ) ∨ ∃ c ∈ C, p = clausePat act c}

/-- Satisfiability of the clause set. -/
def Sat (C : Set (Clause AB)) : Prop :=
  ∃ σ : Addr AB → Bool, ∀ c ∈ C, ∃ a, Hits a c.α ∧ σ a = c.lit a

/-- The point with address `a`, active block `w`, all other blocks `111`. -/
def mkPt (act : Addr AB → J) (a : Addr AB) (w : Block) : Coord AB J → Bool
  | Sum.inl b => a b
  | Sum.inr (j, r) => if j = act a then w r else true

lemma addrOf_of_hits_gad {act : Addr AB → J} {a : Addr AB} {γ : BPat}
    {σ : Coord AB J → Bool} (h : Hits σ (gadPat act a γ)) : addrOf σ = a := by
  funext b
  rcases h (Sum.inl b) with h1 | h1 <;> simp [gadPat] at h1
  exact h1.symm

lemma block_of_hits_gad {act : Addr AB → J} {a : Addr AB} {γ : BPat}
    {σ : Coord AB J → Bool} (h : Hits σ (gadPat act a γ)) : Hits (blockOf σ (act a)) γ := by
  intro r
  have := h (Sum.inr (act a, r))
  simpa [gadPat, blockOf] using this

lemma mkPt_hits_gad (act : Addr AB → J) (a : Addr AB) (w : Block) (γ : BPat)
    (hw : Hits w γ) : Hits (mkPt act a w) (gadPat act a γ) := by
  intro i
  rcases i with b | ⟨j, r⟩
  · right; simp [gadPat, mkPt]
  · by_cases hj : j = act a
    · subst hj; simpa [gadPat, mkPt] using hw r
    · right; simp [gadPat, mkPt, hj]

lemma mkPt_hits_clause (act : Addr AB → J) (c : Clause AB) (hwf : WF act c) (a : Addr AB)
    (ha : Hits a c.α) (w : Block) (hw : Hits w (T (c.lit a))) :
    Hits (mkPt act a w) (clausePat act c) := by
  intro i
  rcases i with b | ⟨j, r⟩
  · simpa [clausePat, mkPt] using ha b
  · by_cases h : ∃ a', Hits a' c.α ∧ act a' = j
    · have hc := h.choose_spec
      by_cases hj : j = act a
      · have heq : h.choose = a := hwf _ _ hc.1 ha (hc.2.trans hj)
        subst hj
        simp only [clausePat, mkPt, dif_pos h, heq]
        exact hw r
      · simp only [clausePat, mkPt, dif_pos h, if_neg hj]
        rcases T_only_ones (c.lit h.choose) r with h1 | h1
        · exact Or.inl h1
        · exact Or.inr h1
    · left; simp [clausePat, dif_neg h]

lemma clause_hit_addr {act : Addr AB → J} {c : Clause AB} {σ : Coord AB J → Bool}
    (h : Hits σ (clausePat act c)) : Hits (addrOf σ) c.α := by
  intro b
  simpa [clausePat, addrOf] using h (Sum.inl b)

lemma clause_hit_block {act : Addr AB → J} {c : Clause AB} (hwf : WF act c)
    {σ : Coord AB J → Bool} (h : Hits σ (clausePat act c)) :
    Hits (blockOf σ (act (addrOf σ))) (T (c.lit (addrOf σ))) := by
  have ha := clause_hit_addr h
  have hex : ∃ a', Hits a' c.α ∧ act a' = act (addrOf σ) := ⟨_, ha, rfl⟩
  have heq : hex.choose = addrOf σ := hwf _ _ hex.choose_spec.1 ha hex.choose_spec.2
  intro r
  have := h (Sum.inr (act (addrOf σ), r))
  simp only [clausePat, dif_pos hex, heq] at this
  simpa [blockOf] using this

/-! ## Fibres and counting -/

def fiber (H : Finset (Coord AB J → Bool)) (a : Addr AB) : Finset (Coord AB J → Bool) :=
  H.filter (fun x => addrOf x = a)

lemma card_eq_sum_fibers (H : Finset (Coord AB J → Bool)) :
    H.card = ∑ a, (fiber H a).card := by
  unfold fiber
  rw [Finset.card_eq_sum_card_fiberwise (f := fun x => addrOf x) (t := Finset.univ)]
  intro x _; exact Finset.mem_univ _

lemma fiber_two (act : Addr AB → J) (C : Set (Clause AB)) (H : Finset (Coord AB J → Bool))
    (hH : HitsAll H (Fam act C)) (a : Addr AB) : 2 ≤ (fiber H a).card := by
  obtain ⟨x, hx, hxg⟩ := hH _ (Or.inl ⟨a, _, g0_mem, rfl⟩)
  obtain ⟨y, hy, hyg⟩ := hH _ (Or.inl ⟨a, _, g1_mem, rfl⟩)
  have hxa := addrOf_of_hits_gad hxg
  have hya := addrOf_of_hits_gad hyg
  have bx := block_of_hits_gad hxg 0
  have by' := block_of_hits_gad hyg 0
  have hne : x ≠ y := by
    intro hxy; subst hxy
    simp [blockOf] at bx by'
    rw [bx] at by'
    exact Bool.false_ne_true by'
  have hsub : ({x, y} : Finset _) ⊆ fiber H a := by
    intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl <;> simp [fiber, *]
  have := Finset.card_le_card hsub
  rwa [Finset.card_pair hne] at this

/-- **Lower bound** `h(𝓕) ≥ 2 |Addr|`. -/
theorem lower_bound (act : Addr AB → J) (C : Set (Clause AB))
    (H : Finset (Coord AB J → Bool)) (hH : HitsAll H (Fam act C)) :
    2 * Fintype.card (Addr AB) ≤ H.card := by
  rw [card_eq_sum_fibers]
  calc 2 * Fintype.card (Addr AB) = ∑ _a : Addr AB, 2 := by simp [Finset.sum_const, mul_comm]
    _ ≤ ∑ a, (fiber H a).card := Finset.sum_le_sum (fun a _ => fiber_two act C H hH a)

lemma fibers_exactly_two (act : Addr AB → J) (C : Set (Clause AB))
    (H : Finset (Coord AB J → Bool)) (hH : HitsAll H (Fam act C))
    (hc : H.card ≤ 2 * Fintype.card (Addr AB)) (a : Addr AB) : (fiber H a).card = 2 := by
  have hle : ∀ b ∈ (Finset.univ : Finset (Addr AB)), 2 ≤ (fiber H b).card :=
    fun b _ => fiber_two act C H hH b
  have hsum : ∑ b, (fiber H b).card ≤ ∑ _b : Addr AB, 2 := by
    rw [← card_eq_sum_fibers]; simpa [Finset.sum_const, mul_comm] using hc
  have heq := (Finset.sum_eq_sum_iff_of_le hle).1 (le_antisymm (Finset.sum_le_sum hle) hsum)
  exact (heq a (Finset.mem_univ a)).symm

/-- **Exact budget.** Over genuine points, a hitting set of size `≤ 2|Addr|` exists iff the
clause set is satisfiable (well-formed clauses). -/
theorem reduction (act : Addr AB → J) (C : Set (Clause AB)) (hwf : ∀ c ∈ C, WF act c) :
    (∃ H : Finset (Coord AB J → Bool), HitsAll H (Fam act C) ∧
        H.card ≤ 2 * Fintype.card (Addr AB)) ↔ Sat C := by
  constructor
  · rintro ⟨H, hH, hc⟩
    have key : ∀ a, ∃ l : Bool, ∀ x ∈ H, addrOf x = a →
        (blockOf x (act a) = pt1 l ∨ blockOf x (act a) = pt2 l) := by
      intro a
      obtain ⟨x, y, hxy, hfib⟩ := Finset.card_eq_two.1 (fibers_exactly_two act C H hH hc a)
      have mem : ∀ z ∈ H, addrOf z = a → z = x ∨ z = y := by
        intro z hz hza
        have : z ∈ fiber H a := by simp [fiber, hz, hza]
        rw [hfib] at this; simpa using this
      have hg : ∀ g ∈ gadget, Hits (blockOf x (act a)) g ∨ Hits (blockOf y (act a)) g := by
        intro g hgm
        obtain ⟨z, hz, hzg⟩ := hH _ (Or.inl ⟨a, g, hgm, rfl⟩)
        rcases mem z hz (addrOf_of_hits_gad hzg) with rfl | rfl
        · exact Or.inl (block_of_hits_gad hzg)
        · exact Or.inr (block_of_hits_gad hzg)
      have hl := two_points_classify _ _ hg
      have pick : ∃ l : Bool, (blockOf x (act a) = pt1 l ∨ blockOf x (act a) = pt2 l) ∧
          (blockOf y (act a) = pt1 l ∨ blockOf y (act a) = pt2 l) := by
        rcases hl with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact ⟨false, Or.inl h1, Or.inr h2⟩
        · exact ⟨false, Or.inr h1, Or.inl h2⟩
        · exact ⟨true, Or.inl h1, Or.inr h2⟩
        · exact ⟨true, Or.inr h1, Or.inl h2⟩
      obtain ⟨l, hl1, hl2⟩ := pick
      refine ⟨l, fun z hz hza => ?_⟩
      rcases mem z hz hza with rfl | rfl
      · exact hl1
      · exact hl2
    choose σ hσ using key
    refine ⟨σ, fun c hcC => ?_⟩
    obtain ⟨x, hx, hxc⟩ := hH _ (Or.inr ⟨c, hcC, rfl⟩)
    refine ⟨addrOf x, clause_hit_addr hxc, ?_⟩
    exact (test_reads_bit _ _ _ (hσ (addrOf x) x hx rfl) (clause_hit_block (hwf c hcC) hxc)).symm
  · rintro ⟨σ, hσ⟩
    let H : Finset (Coord AB J → Bool) :=
      Finset.univ.biUnion (fun a => {mkPt act a (pt1 (σ a)), mkPt act a (pt2 (σ a))})
    refine ⟨H, ?_, ?_⟩
    · rintro p (⟨a, γ, hγ, rfl⟩ | ⟨c, hcC, rfl⟩)
      · rcases pair_hits_gadget (σ a) γ hγ with h | h
        · exact ⟨_, Finset.mem_biUnion.2 ⟨a, Finset.mem_univ _, by simp⟩,
            mkPt_hits_gad act a _ γ h⟩
        · exact ⟨_, Finset.mem_biUnion.2 ⟨a, Finset.mem_univ _, by simp⟩,
            mkPt_hits_gad act a _ γ h⟩
      · obtain ⟨a, ha, hla⟩ := hσ c hcC
        refine ⟨mkPt act a (pt1 (σ a)), Finset.mem_biUnion.2 ⟨a, Finset.mem_univ _, by simp⟩, ?_⟩
        apply mkPt_hits_clause act c (hwf c hcC) a ha
        rw [← hla]; exact pair_hits_test _
    · calc H.card ≤ ∑ a, ({mkPt act a (pt1 (σ a)), mkPt act a (pt2 (σ a))} :
              Finset (Coord AB J → Bool)).card := Finset.card_biUnion_le
        _ ≤ ∑ _a : Addr AB, 2 := Finset.sum_le_sum (fun a _ => Finset.card_le_two)
        _ = 2 * Fintype.card (Addr AB) := by simp [Finset.sum_const, mul_comm]

/-- `h` is the hitting number of `F`. -/
def IsMinHit {ι : Type*} (F : Set (ι → Option Bool)) (h : ℕ) : Prop :=
  (∃ H : Finset (ι → Bool), HitsAll H F ∧ H.card = h) ∧
    ∀ H : Finset (ι → Bool), HitsAll H F → h ≤ H.card

/-- **Theorem N1 core (exact form).** If `h` is the hitting number of `𝓕`, then
`h ≥ 2|Addr|`, and `h = 2|Addr|` iff the clause set is satisfiable. -/
theorem exact_budget (act : Addr AB → J) (C : Set (Clause AB)) (hwf : ∀ c ∈ C, WF act c)
    (h : ℕ) (hh : IsMinHit (Fam act C) h) :
    2 * Fintype.card (Addr AB) ≤ h ∧ (h = 2 * Fintype.card (Addr AB) ↔ Sat C) := by
  obtain ⟨⟨H, hH, rfl⟩, hmin⟩ := hh
  have hlb := lower_bound act C H hH
  refine ⟨hlb, ⟨fun heq => (reduction act C hwf).1 ⟨H, hH, heq.le⟩, fun hs => ?_⟩⟩
  obtain ⟨H', hH', hc'⟩ := (reduction act C hwf).2 hs
  exact le_antisymm ((hmin H' hH').trans hc') hlb

end SubcubeHit

#print axioms SubcubeHit.lower_bound
#print axioms SubcubeHit.reduction
#print axioms SubcubeHit.exact_budget
