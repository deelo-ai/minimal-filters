import Mathlib
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

/-!
# Cell covers, Helly for subcubes, the LY collapse, and the swap-family lower bound

Companion to `README.md` of track `gap-lc` (round 3).

* `Sep.compatible_of_separates` + `Sep.cellCover_of_separator` (Theorem K, lower half):
  a complete DFA separating `L(F1)` from `L(F0)` (NFA-presented) gives a cover of all cells by
  `#states` Bad-independent sets.  Everything is from first principles: words are lists, the NFA
  is a relation, `Bad u v` is "some suffix leads `u` into `F1` and `v` into `F0`" (or vice versa).
* `Subcube.helly`: a finite pairwise-intersecting family of subcube patterns has a common point.
* `Subcube.two_points_of_bipartite` (Proposition H): if the disjointness graph of a family is
  2-coloured, two points hit the whole family.
* `Subcube.indep_mem_pat`, `Subcube.union_indep` (Theorem K, identity `κ = h(Pat)`).
* `Swap.four_mul_le_sq` (Theorem Q, lower half): the closure argument behind
  `min_sep ≥ 2√N` for the swap family.
-/

namespace Sep

variable {V Sym Q : Type*}

/-- NFA run relation on words (lists): `run δ u w v` iff `v` is reachable from `u` reading `w`. -/
inductive run (δ : V → Sym → V → Prop) : V → List Sym → V → Prop
  | nil (u : V) : run δ u [] u
  | cons {u v w : V} {a : Sym} {x : List Sym} : δ u a v → run δ v x w → run δ u (a :: x) w

theorem run_append (δ : V → Sym → V → Prop) {u v w : V} {x y : List Sym} :
    run δ u x v → run δ v y w → run δ u (x ++ y) w := by
  intro h1 h2
  induction h1 with
  | nil _ => simpa using h2
  | cons hd _ ih => exact run.cons hd (ih h2)

/-- The cell of a word: states reachable from the initial set. -/
def cell (δ : V → Sym → V → Prop) (I : Set V) (w : List Sym) : Set V :=
  {v | ∃ i ∈ I, run δ i w v}

/-- language of a final set -/
def lang (δ : V → Sym → V → Prop) (I : Set V) (F : Set V) : Set (List Sym) :=
  {w | ∃ v ∈ cell δ I w, v ∈ F}

/-- `Bad u v`: some common suffix leads `u` into `F1` and `v` into `F0`, or vice versa. -/
def Bad (δ : V → Sym → V → Prop) (F1 F0 : Set V) (u v : V) : Prop :=
  ∃ x : List Sym, (∃ f ∈ F1, run δ u x f) ∧ (∃ g ∈ F0, run δ v x g) ∨
                 (∃ f ∈ F0, run δ u x f) ∧ (∃ g ∈ F1, run δ v x g)

/-- extended transition function of a DFA -/
def dstar (d : Q → Sym → Q) : Q → List Sym → Q
  | q, [] => q
  | q, a :: x => dstar d (d q a) x

theorem dstar_append (d : Q → Sym → Q) (q : Q) (x y : List Sym) :
    dstar d q (x ++ y) = dstar d (dstar d q x) y := by
  induction x generalizing q with
  | nil => rfl
  | cons a x ih => exact ih (d q a)

/-- `(d, q0, acc)` separates: accepts `L(F1)`, rejects `L(F0)`. -/
def Separates (δ : V → Sym → V → Prop) (I F1 F0 : Set V) (d : Q → Sym → Q) (q0 : Q)
    (acc : Q → Prop) : Prop :=
  (∀ w ∈ lang δ I F1, acc (dstar d q0 w)) ∧ (∀ w ∈ lang δ I F0, ¬ acc (dstar d q0 w))

theorem mem_lang_of {δ : V → Sym → V → Prop} {I F : Set V} {w x : List Sym} {u f : V}
    (hu : u ∈ cell δ I w) (hf : f ∈ F) (hr : run δ u x f) : w ++ x ∈ lang δ I F := by
  obtain ⟨i, hi, hiw⟩ := hu
  exact ⟨f, ⟨i, hi, run_append δ hiw hr⟩, hf⟩

/-- Theorem K, key step: two words that a separator sends to the same state have
Bad-compatible cells. -/
theorem compatible_of_separates {δ : V → Sym → V → Prop} {I F1 F0 : Set V}
    {d : Q → Sym → Q} {q0 : Q} {acc : Q → Prop} (hS : Separates δ I F1 F0 d q0 acc)
    {w w' : List Sym} (hst : dstar d q0 w = dstar d q0 w')
    {u v : V} (hu : u ∈ cell δ I w) (hv : v ∈ cell δ I w') : ¬ Bad δ F1 F0 u v := by
  rintro ⟨x, ⟨⟨f, hf, hfr⟩, ⟨g, hg, hgr⟩⟩ | ⟨⟨f, hf, hfr⟩, ⟨g, hg, hgr⟩⟩⟩
  · have h1 := hS.1 _ (mem_lang_of hu hf hfr)
    have h0 := hS.2 _ (mem_lang_of hv hg hgr)
    rw [dstar_append, hst, ← dstar_append] at h1
    exact h0 h1
  · have h0 := hS.2 _ (mem_lang_of hu hf hfr)
    have h1 := hS.1 _ (mem_lang_of hv hg hgr)
    rw [dstar_append, hst, ← dstar_append] at h0
    exact h0 h1

/-- Theorem K (lower half): the union of the cells of the words reaching a state is a
Bad-independent set, and these `#Q` sets cover every cell.  Hence `κ ≤ #states`. -/
theorem cellCover_of_separator {δ : V → Sym → V → Prop} {I F1 F0 : Set V}
    {d : Q → Sym → Q} {q0 : Q} {acc : Q → Prop} (hS : Separates δ I F1 F0 d q0 acc) :
    ∃ U : Q → Set V,
      (∀ q, ∀ u ∈ U q, ∀ v ∈ U q, ¬ Bad δ F1 F0 u v) ∧
      (∀ w, cell δ I w ⊆ U (dstar d q0 w)) := by
  refine ⟨fun q => {v | ∃ w, dstar d q0 w = q ∧ v ∈ cell δ I w}, ?_, ?_⟩
  · rintro q u ⟨w, hw, hu⟩ v ⟨w', hw', hv⟩
    exact compatible_of_separates hS (hw.trans hw'.symm) hu hv
  · intro w v hv
    exact ⟨w, rfl, hv⟩

end Sep

namespace Subcube

variable {m : ℕ}

/-- a subcube pattern: `none` = free coordinate -/
abbrev Pat (m : ℕ) := Fin m → Option Bool

def Mem (σ : Fin m → Bool) (p : Pat m) : Prop := ∀ i b, p i = some b → σ i = b

/-- Helly property for subcubes. -/
theorem helly (F : Finset (Pat m))
    (hpair : ∀ p ∈ F, ∀ q ∈ F, ∃ σ, Mem σ p ∧ Mem σ q) :
    ∃ σ, ∀ p ∈ F, Mem σ p := by
  classical
  refine ⟨fun i => decide (∃ p ∈ F, p i = some true), ?_⟩
  intro p hp i b hpb
  cases b with
  | true => simp only [decide_eq_true_eq]; exact ⟨p, hp, hpb⟩
  | false =>
    simp only [decide_eq_false_iff_not, not_exists, not_and]
    intro q hq hqi
    obtain ⟨τ, hτp, hτq⟩ := hpair p hp q hq
    have h1 := hτp i false hpb
    have h2 := hτq i true hqi
    rw [h1] at h2
    exact Bool.false_ne_true h2

/-- Proposition H: a family whose disjointness graph is properly 2-coloured is hit by two points. -/
theorem two_points_of_bipartite (F : Finset (Pat m)) (col : Pat m → Bool)
    (hcol : ∀ p ∈ F, ∀ q ∈ F, col p = col q → ∃ σ, Mem σ p ∧ Mem σ q) :
    ∃ σ : Bool → (Fin m → Bool), ∀ p ∈ F, Mem (σ (col p)) p := by
  classical
  have h : ∀ c : Bool, ∃ σ, ∀ p ∈ F.filter (fun p => col p = c), Mem σ p := by
    intro c
    apply helly
    intro p hp q hq
    simp only [Finset.mem_filter] at hp hq
    exact hcol p hp.1 q hq.1 (hp.2.trans hq.2.symm)
  choose σ hσ using h
  exact ⟨σ, fun p hp => hσ (col p) p (by simp [hp])⟩

/-- Proposition H (general form, "flag relaxation"): if the patterns of a family are coloured
with colours in `K` so that any two patterns of the same colour have a common point (for instance a
common *legit* point), then `|K|` points hit the family.  So `h(F) ≤ χ(G_co)`, where `G_co`
joins two patterns with no common legit point: set-cover soundness is replaced by colouring the
co-coverage graph. -/
theorem points_of_coloring {K : Type*} (F : Finset (Pat m)) (col : Pat m → K)
    (hcol : ∀ p ∈ F, ∀ q ∈ F, col p = col q → ∃ σ, Mem σ p ∧ Mem σ q) :
    ∃ σ : K → (Fin m → Bool), ∀ p ∈ F, Mem (σ (col p)) p := by
  classical
  have h : ∀ c : K, ∃ σ, ∀ p ∈ F.filter (fun p => col p = c), Mem σ p := by
    intro c
    apply helly
    intro p hp q hq
    simp only [Finset.mem_filter] at hp hq
    exact hcol p hp.1 q hq.1 (hp.2.trans hq.2.symm)
  choose σ hσ using h
  exact ⟨σ, fun p hp => hσ (col p) p (by simp [hp])⟩

/-! ### The identity `κ = h(Pat)`.
States are `Fin m`; a cell `S` gives the pattern `pat S`: `1` on `S`, `0` on `Bad(S)`, free
elsewhere (cells are independent, so the two parts are disjoint). -/

variable (Bad : Fin m → Fin m → Prop) [DecidableRel Bad]

def badSet (S : Finset (Fin m)) : Finset (Fin m) := Finset.univ.filter (fun v => ∃ u ∈ S, Bad u v)

def pat (S : Finset (Fin m)) : Pat m := fun i =>
  if i ∈ S then some true else if i ∈ badSet Bad S then some false else none

def Indep (U : Finset (Fin m)) : Prop := ∀ u ∈ U, ∀ v ∈ U, ¬ Bad u v

/-- an independent superset of a cell lies (as a 0/1 point) in the cell's pattern -/
theorem indep_mem_pat (S U : Finset (Fin m)) (hSU : S ⊆ U) (hU : Indep Bad U) :
    Mem (fun i => decide (i ∈ U)) (pat Bad S) := by
  intro i b hb
  unfold pat at hb
  by_cases hi : i ∈ S
  · simp only [hi, ite_true, Option.some.injEq] at hb
    subst hb; simp [hSU hi]
  · simp only [hi, ite_false] at hb
    by_cases hb' : i ∈ badSet Bad S
    · simp only [hb', ite_true, Option.some.injEq] at hb
      subst hb
      simp only [decide_eq_false_iff_not]
      intro hiU
      obtain ⟨u, huS, hbad⟩ := (Finset.mem_filter.mp hb').2
      exact hU u (hSU huS) i hiU hbad
    · simp [hb'] at hb

/-- conversely, if `σ` lies in the patterns of two (independent) cells `S`, `S'`, there is no
Bad pair between them.  So the cells hit by one point have an independent union, and a hitting
set of size `k` gives a cell cover of size `k`. -/
theorem union_indep (σ : Fin m → Bool) (S S' : Finset (Fin m)) (hS : Indep Bad S)
    (h : Mem σ (pat Bad S)) (h' : Mem σ (pat Bad S')) :
    ∀ u ∈ S, ∀ v ∈ S', ¬ Bad u v := by
  intro u hu v hv hbad
  have hvS : σ v = true := h' v true (by simp [pat, hv])
  by_cases hvS0 : v ∈ S
  · exact hS u hu v hvS0 hbad
  · have hvb : v ∈ badSet Bad S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, u, hu, hbad⟩
    have : σ v = false := h v false (by simp [pat, hvS0, hvb])
    rw [hvS] at this; simp at this

end Subcube

namespace Swap

/-- Theorem Q (closure lower bound, abstract form).  `c i` = state after `x_i`;
`d q j` = state reached from `q` on `y_j`.  Depth-1 states differ from depth-2 states (`h1`, the
`#` conflict), and swapped depth-2 prefixes differ (`h2`, the `t_ij` conflict).  Then
`4N ≤ #states²`, i.e. `#states ≥ 2√N`. -/
theorem four_mul_le_sq {S : Type*} [Fintype S] [DecidableEq S] (N : ℕ)
    (c : Fin N → S) (d : S → Fin N → S)
    (h1 : ∀ i k j, c i ≠ d (c k) j)
    (h2 : ∀ i j, i ≠ j → d (c i) j ≠ d (c j) i) :
    4 * N ≤ (Fintype.card S) ^ 2 := by
  classical
  rcases Nat.eq_zero_or_pos N with hN | hN
  · subst hN; simp
  -- image of `c` and a largest fibre
  set T := Finset.univ.image c with hT
  have hTne : T.Nonempty := ⟨c ⟨0, hN⟩, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
  obtain ⟨q, hqT, hqmax⟩ := T.exists_max_image (fun q => (Finset.univ.filter (fun i => c i = q)).card) hTne
  set A := Finset.univ.filter (fun i => c i = q) with hA
  -- pigeonhole: N ≤ |T| * |A|
  have hpig : N ≤ T.card * A.card := by
    have hsum : (Finset.univ : Finset (Fin N)).card =
        ∑ r ∈ T, (Finset.univ.filter (fun i => c i = r)).card :=
      Finset.card_eq_sum_card_image c Finset.univ
    simp only [Finset.card_univ, Fintype.card_fin] at hsum
    calc N = ∑ r ∈ T, (Finset.univ.filter (fun i => c i = r)).card := hsum
      _ ≤ ∑ r ∈ T, A.card := Finset.sum_le_sum (fun r hr => hqmax r hr)
      _ = T.card * A.card := by rw [Finset.sum_const, smul_eq_mul]
  -- the map j ↦ d q j is injective on A
  have hinj : Set.InjOn (fun j => d q j) A := by
    intro j hj j' hj' heq
    by_contra hne
    simp only [hA, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hj hj'
    have := h2 j' j (Ne.symm hne)
    rw [hj', hj] at this
    exact this heq
  set D := A.image (fun j => d q j) with hD
  have hDcard : D.card = A.card := Finset.card_image_of_injOn hinj
  have hdisj : Disjoint T D := by
    rw [Finset.disjoint_left]
    intro s hsT hsD
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hsT
    obtain ⟨j, hj, hjeq⟩ := Finset.mem_image.mp hsD
    obtain ⟨k, _, hk⟩ := Finset.mem_image.mp hqT
    exact h1 i k j (by rw [hk]; exact hjeq.symm)
  have hcard : T.card + A.card ≤ Fintype.card S := by
    rw [← hDcard, ← Finset.card_union_of_disjoint hdisj]
    exact Finset.card_le_univ _
  -- (a+b)^2 ≥ 4ab ≥ 4N
  have key : 4 * (T.card * A.card) ≤ (T.card + A.card) ^ 2 := by
    nlinarith [sq_nonneg ((T.card : ℤ) - A.card)]
  calc 4 * N ≤ 4 * (T.card * A.card) := by omega
    _ ≤ (T.card + A.card) ^ 2 := key
    _ ≤ (Fintype.card S) ^ 2 := Nat.pow_le_pow_left hcard 2

end Swap

namespace Index

/-- Theorem Q (index family, closure lower bound, abstract form).  `c i` = state after reading
`i ∈ {0,1}^n`; `d q k` = state reached from `q` on the index letter `y_k`.  `h1`: depth-1 and
depth-2 states differ (the `#` conflict).  `h2`: prefixes `(i,k)`, `(i',k')` with `k ≠ k'` and
`i_k ≠ i'_{k'}` reach different states (the `σ` conflict).  Then `#states ≥ n + 1`, although
the cell-cover number of the family is `3`. -/
theorem lower {S : Type*} [Fintype S] [DecidableEq S] (n : ℕ)
    (c : (Fin n → Bool) → S) (d : S → Fin n → S)
    (h1 : ∀ i i' k, c i ≠ d (c i') k)
    (h2 : ∀ i i' k k', k ≠ k' → i k ≠ i' k' → d (c i) k ≠ d (c i') k') :
    n + 1 ≤ Fintype.card S := by
  classical
  set T := Finset.univ.image c with hT
  have hTne : T.Nonempty := ⟨c (fun _ => false), Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
  obtain ⟨q, hqT, hqmax⟩ :=
    T.exists_max_image (fun q => (Finset.univ.filter (fun i => c i = q)).card) hTne
  set A := Finset.univ.filter (fun i => c i = q) with hA
  have hpig : 2 ^ n ≤ T.card * A.card := by
    have hsum : (Finset.univ : Finset (Fin n → Bool)).card =
        ∑ r ∈ T, (Finset.univ.filter (fun i => c i = r)).card :=
      Finset.card_eq_sum_card_image c Finset.univ
    simp only [Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at hsum
    calc 2 ^ n = ∑ r ∈ T, (Finset.univ.filter (fun i => c i = r)).card := hsum
      _ ≤ ∑ r ∈ T, A.card := Finset.sum_le_sum (fun r hr => hqmax r hr)
      _ = T.card * A.card := by rw [Finset.sum_const, smul_eq_mul]
  -- free coordinates of the class `A`
  set F := Finset.univ.filter (fun k => ∃ a ∈ A, ∃ b ∈ A, a k ≠ b k) with hF
  -- |A| ≤ 2^|F|
  have hAF : A.card ≤ 2 ^ F.card := by
    have hinj : Set.InjOn (fun a : Fin n → Bool => fun k : F => a k) A := by
      intro a ha b hb hab
      funext k
      by_cases hk : k ∈ F
      · exact congrFun hab ⟨k, hk⟩
      · by_contra hne
        exact hk (Finset.mem_filter.mpr ⟨Finset.mem_univ _, a, ha, b, hb, hne⟩)
    have := Finset.card_le_card_of_injOn (fun a : Fin n → Bool => fun k : F => a k)
      (t := (Finset.univ : Finset (F → Bool))) (fun a _ => Finset.mem_univ _) hinj
    simpa [Fintype.card_fun, Fintype.card_bool, Fintype.card_coe] using this
  -- the states `d q k`, `k ∈ F`, are pairwise distinct
  have hqA : ∀ a ∈ A, c a = q := fun a ha => (Finset.mem_filter.mp ha).2
  have hinjD : Set.InjOn (fun k => d q k) F := by
    intro k hk k' hk' heq
    by_contra hne
    obtain ⟨a, ha, b, hb, hab⟩ := (Finset.mem_filter.mp hk).2
    -- pick `x = a`; compare its value at `k'`
    by_cases hv : a k' = a k
    · -- use `b`: `b k ≠ a k = a k'`
      have := h2 b a k k' hne (by rw [hv]; exact Ne.symm hab)
      rw [hqA b hb, hqA a ha] at this
      exact this heq
    · have := h2 a a k k' hne (Ne.symm hv)
      rw [hqA a ha] at this
      exact this heq
  set D := F.image (fun k => d q k) with hD
  have hDcard : D.card = F.card := Finset.card_image_of_injOn hinjD
  have hdisj : Disjoint T D := by
    rw [Finset.disjoint_left]
    intro s hsT hsD
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hsT
    obtain ⟨k, _, hk⟩ := Finset.mem_image.mp hsD
    obtain ⟨i', _, hi'⟩ := Finset.mem_image.mp hqT
    exact h1 i i' k (by rw [hi']; exact hk.symm)
  have hcard : T.card + F.card ≤ Fintype.card S := by
    rw [← hDcard, ← Finset.card_union_of_disjoint hdisj]
    exact Finset.card_le_univ _
  -- arithmetic: 2^n ≤ t * 2^f, t ≥ 1  ⇒  t + f ≥ n + 1
  have ht1 : 1 ≤ T.card := Finset.card_pos.mpr hTne
  have h2n : 2 ^ n ≤ T.card * 2 ^ F.card :=
    hpig.trans (Nat.mul_le_mul_left _ hAF)
  have arith : n + 1 ≤ T.card + F.card := by
    by_contra hlt
    push_neg at hlt
    -- f < n and t ≤ n - f
    have hf : F.card < n := by omega
    have ht : T.card ≤ n - F.card := by omega
    have hpow : n - F.card + 1 ≤ 2 ^ (n - F.card) := by
      have := Nat.lt_two_pow_self (n := n - F.card); omega
    have : 2 ^ n = 2 ^ (n - F.card) * 2 ^ F.card := by
      rw [← pow_add]; congr 1; omega
    have hlt2 : T.card * 2 ^ F.card < 2 ^ (n - F.card) * 2 ^ F.card :=
      Nat.mul_lt_mul_of_pos_right (by omega) (by positivity)
    omega
  omega

end Index

#print axioms Sep.compatible_of_separates
#print axioms Sep.cellCover_of_separator
#print axioms Subcube.helly
#print axioms Subcube.two_points_of_bipartite
#print axioms Subcube.indep_mem_pat
#print axioms Subcube.union_indep
#print axioms Swap.four_mul_le_sq
#print axioms Index.lower
#print axioms Subcube.points_of_coloring
