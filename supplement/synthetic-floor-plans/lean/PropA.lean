import Mathlib

/-!
# Proposition A (generalised) and the no-pair lower bound

Regions `α`; `seg x` marks segments (the rest are offices).  `C` = `c`-door relation,
`O` = `o`-door relation, both symmetric.  `c`-doors join two segments; every `o`-door joins a
segment and an office.  Nothing else is assumed: the corridor multigraph is arbitrary (self-loops
allowed), offices may have several `o`-doors, segments several offices.

Histories are stored REVERSED (`l :: s` = history `s` followed by letter `l`).  `V s` is the belief
after `s`, from `V [] = univ` (global localisation).  A total deterministic estimator is valid
(Zhang–Shell union semantics, identity task) iff its answer lies in `V s` whenever `V s ≠ ∅`.
(Totality loses nothing: if `V s = ∅` then `V (s·w) = ∅` for every `w`.)
-/

namespace PropA

inductive L | c | o
deriving DecidableEq

variable {α : Type*} (seg : α → Prop) (C O : α → α → Prop)

def step (S : Set α) : L → Set α
  | L.c => {y | ∃ x ∈ S, C x y}
  | L.o => {y | ∃ x ∈ S, O x y}

def V : List L → Set α
  | [] => Set.univ
  | l :: s => step C O (V s) l

structure World : Prop where
  Csym : ∀ x y, C x y → C y x
  Osym : ∀ x y, O x y → O y x
  Cseg : ∀ x y, C x y → seg x ∧ seg y
  Omix : ∀ x y, O x y → (seg x ∧ ¬ seg y) ∨ (¬ seg x ∧ seg y)

/-- the 2-state estimator's state: parity of the trailing run of `o` events -/
def par : List L → Bool
  | [] => false
  | L.c :: _ => false
  | L.o :: s => !(par s)

variable {seg C O}

lemma o_seg_to_off (W : World seg C O) {x y : α} (h : O x y) (hx : seg x) : ¬ seg y := by
  rcases W.Omix x y h with h1 | h1
  · exact h1.2
  · exact absurd hx h1.1

lemma o_off_to_seg (W : World seg C O) {x y : α} (h : O x y) (hx : ¬ seg x) : seg y := by
  rcases W.Omix x y h with h1 | h1
  · exact absurd h1.1 hx
  · exact h1.2

/-- self-sustaining set lemma: whenever the belief contains a segment it contains `a` and `b`;
whenever it contains an office it contains `ma` and `mb`. -/
theorem selfsust (W : World seg C O) (a b ma mb : α) (hab : C a b) (ha : O a ma) (hb : O b mb)
    (s : List L) :
    ((∃ x ∈ V C O s, seg x) → a ∈ V C O s ∧ b ∈ V C O s) ∧
    ((∃ x ∈ V C O s, ¬ seg x) → ma ∈ V C O s ∧ mb ∈ V C O s) := by
  induction s with
  | nil => exact ⟨fun _ => ⟨trivial, trivial⟩, fun _ => ⟨trivial, trivial⟩⟩
  | cons l s ih =>
    cases l with
    | c =>
      refine ⟨?_, ?_⟩
      · rintro ⟨x, ⟨y, hy, hyx⟩, _⟩
        obtain ⟨ha', hb'⟩ := ih.1 ⟨y, hy, (W.Cseg y x hyx).1⟩
        exact ⟨⟨b, hb', W.Csym a b hab⟩, ⟨a, ha', hab⟩⟩
      · rintro ⟨x, ⟨y, _, hyx⟩, hx⟩
        exact absurd (W.Cseg y x hyx).2 hx
    | o =>
      refine ⟨?_, ?_⟩
      · rintro ⟨x, ⟨y, hy, hyx⟩, hx⟩
        have hyn : ¬ seg y := fun h => o_seg_to_off W hyx h hx
        obtain ⟨hma, hmb⟩ := ih.2 ⟨y, hy, hyn⟩
        exact ⟨⟨ma, hma, W.Osym a ma ha⟩, ⟨mb, hmb, W.Osym b mb hb⟩⟩
      · rintro ⟨x, ⟨y, hy, hyx⟩, hx⟩
        have hys : seg y := by
          by_contra h; exact hx (o_off_to_seg W hyx h)
        obtain ⟨ha', hb'⟩ := ih.1 ⟨y, hy, hys⟩
        exact ⟨⟨a, ha', ha⟩, ⟨b, hb', hb⟩⟩

/-- correctness of the 2-state estimator: answer `ma` after an odd trailing `o`-run, else `a`.
(The `c`-door `a`–`b` may be a self-loop, `a = b`.) -/
theorem correct (W : World seg C O) (a b ma mb : α) (hab : C a b) (ha : O a ma) (hb : O b mb)
    (s : List L) (hne : (V C O s).Nonempty) :
    (if par s then ma else a) ∈ V C O s := by
  induction s with
  | nil => trivial
  | cons l s ih =>
    cases l with
    | c =>
      obtain ⟨x, ⟨y, hy, hyx⟩⟩ := hne
      have := (selfsust W a b ma mb hab ha hb (L.c :: s)).1 ⟨x, ⟨y, hy, hyx⟩, (W.Cseg y x hyx).2⟩
      simpa [par] using this.1
    | o =>
      obtain ⟨x, ⟨y, hy, _⟩⟩ := hne
      have ih' := ih ⟨y, hy⟩
      show (if !(par s) then ma else a) ∈ V C O (L.o :: s)
      cases hp : par s with
      | false =>
        rw [hp] at ih'
        exact ⟨a, ih', ha⟩
      | true =>
        rw [hp] at ih'
        exact ⟨ma, ih', W.Osym a ma ha⟩

/-- a total deterministic estimator with an answer function -/
structure Est (α : Type*) where
  Q : Type
  q0 : Q
  δ : Q → L → Q
  out : Q → α

def Est.run {α : Type*} (D : Est α) : List L → D.Q
  | [] => D.q0
  | l :: s => D.δ (D.run s) l

variable (C O) in
def Est.valid (D : Est α) : Prop :=
  ∀ s, (V C O s).Nonempty → D.out (D.run s) ∈ V C O s

/-- the parity estimator as an `Est` (2 states) is valid -/
def parEst (a ma : α) : Est α where
  Q := Bool
  q0 := false
  δ := fun q l => match l with | L.c => false | L.o => !q
  out := fun q => if q then ma else a

lemma parEst_run (a ma : α) (s : List L) : (parEst a ma).run s = par s := by
  induction s with
  | nil => rfl
  | cons l s ih =>
    cases l with
    | c => rfl
    | o => show (!((parEst a ma).run s)) = !(par s); rw [ih]

theorem parEst_valid (W : World seg C O) (a b ma mb : α) (hab : C a b) (ha : O a ma)
    (hb : O b mb) : (parEst a ma).valid C O := by
  intro s hs
  have h := correct W a b ma mb hab ha hb s hs
  have e : (parEst a ma).out ((parEst a ma).run s) = (if par s then ma else a) := by
    have r := parEst_run a ma s
    dsimp only [parEst] at r ⊢
    rw [r]
  rw [e]; exact h

/-- two histories with disjoint nonempty beliefs must reach different states -/
lemma sep (D : Est α) (hv : D.valid C O) (s t : List L)
    (hs : (V C O s).Nonempty) (ht : (V C O t).Nonempty)
    (hd : ∀ x, x ∈ V C O s → x ∉ V C O t) : D.run s ≠ D.run t := by
  intro h
  have h1 := hv s hs
  have h2 := hv t ht
  rw [h] at h1
  exact hd _ h1 h2

/-- lower bound `min ≥ 2` once some segment `a` has a `c`-door and an `o`-door -/
theorem lb2 (W : World seg C O) (a b ma : α) (hab : C a b) (ha : O a ma)
    (D : Est α) (hv : D.valid C O) :
    D.run [L.c] ≠ D.run [L.o, L.c] := by
  apply sep D hv
  · exact ⟨a, ⟨b, trivial, W.Csym a b hab⟩⟩
  · exact ⟨ma, ⟨a, ⟨b, trivial, W.Csym a b hab⟩, ha⟩⟩
  · rintro x ⟨y, _, hyx⟩ ⟨z, ⟨w, _, hwz⟩, hzx⟩
    exact o_seg_to_off W hzx (W.Cseg w z hwz).2 (W.Cseg y x hyx).2

/-- no-pair lower bound `min ≥ 3`: if no `c`-door joins two segments that both have `o`-doors
(self-loops included), but some segment `p` with an office `mp` has a `c`-door to `q`, then the
histories `c·o·o`, `c·o`, `c·o·o·c` reach pairwise distinct states of any valid estimator. -/
theorem lb3 (W : World seg C O)
    (nopair : ∀ x y, C x y → (∃ z, O x z) → (∃ z, O y z) → False)
    (p q mp : α) (hpq : C p q) (hp : O p mp)
    (D : Est α) (hv : D.valid C O) :
    D.run [L.o, L.o, L.c] ≠ D.run [L.o, L.c] ∧
    D.run [L.o, L.c] ≠ D.run [L.c, L.o, L.o, L.c] ∧
    D.run [L.o, L.o, L.c] ≠ D.run [L.c, L.o, L.o, L.c] := by
  have vc : p ∈ V C O [L.c] := ⟨q, trivial, W.Csym p q hpq⟩
  have vco : mp ∈ V C O [L.o, L.c] := ⟨p, vc, hp⟩
  have vcoo : p ∈ V C O [L.o, L.o, L.c] := ⟨mp, vco, W.Osym p mp hp⟩
  have vcooc : q ∈ V C O [L.c, L.o, L.o, L.c] := ⟨p, vcoo, hpq⟩
  have sco : ∀ x ∈ V C O [L.o, L.c], ¬ seg x := by
    rintro x ⟨y, ⟨w, _, hwy⟩, hyx⟩
    exact o_seg_to_off W hyx (W.Cseg w y hwy).2
  have scoo : ∀ x ∈ V C O [L.o, L.o, L.c], seg x ∧ ∃ z, O x z := by
    rintro x ⟨y, hy, hyx⟩
    exact ⟨o_off_to_seg W hyx (sco y hy), ⟨y, W.Osym y x hyx⟩⟩
  have scooc : ∀ x ∈ V C O [L.c, L.o, L.o, L.c], seg x ∧ ¬ ∃ z, O x z := by
    rintro x ⟨y, hy, hyx⟩
    exact ⟨(W.Cseg y x hyx).2, fun hx => nopair y x hyx (scoo y hy).2 hx⟩
  refine ⟨?_, ?_, ?_⟩
  · exact sep D hv _ _ ⟨p, vcoo⟩ ⟨mp, vco⟩ (fun x h1 h2 => sco x h2 (scoo x h1).1)
  · exact sep D hv _ _ ⟨mp, vco⟩ ⟨q, vcooc⟩ (fun x h1 h2 => sco x h1 (scooc x h2).1)
  · exact sep D hv _ _ ⟨p, vcoo⟩ ⟨q, vcooc⟩ (fun x h1 h2 => (scooc x h2).2 (scoo x h1).2)


/-! ## Part 2 upper bound: the 3-state estimator D3 (no-pair case)

`Nr C r A` = regions reachable from `A` by exactly `r` corridor crossings.  The hypothesis `H` is
the shortest-odd-walk property of the chosen `p, p'` (proved on paper in `propA.md`, Part 2:
`p, p'` are endpoints of a shortest odd walk between office segments, or `p = p'` when there is
no odd walk): whenever an odd number `r` of crossings from a set of `o`-door regions can end at
an `o`-door region, `p` is reachable from `p'` and `p'` from `p` in exactly `r` crossings.
No "no-pair" assumption is needed for validity of D3 itself. -/

def Nc (C : α → α → Prop) (S : Set α) : Set α := {y | ∃ x ∈ S, C x y}

def Nr (C : α → α → Prop) (r : ℕ) (S : Set α) : Set α := (Nc C)^[r] S

def Odom (O : α → α → Prop) : Set α := {x | ∃ z, O x z}

inductive St | Y | Z | X
deriving DecidableEq

def d3 : St → L → St
  | St.Y, L.c => St.Z
  | St.Z, L.c => St.Y
  | St.X, L.c => St.Z
  | St.Y, L.o => St.X
  | St.Z, L.o => St.X
  | St.X, L.o => St.Y

def sig : List L → St
  | [] => St.Y
  | l :: s => d3 (sig s) l

lemma Nr_succ (r : ℕ) (S : Set α) : Nr C (r + 1) S = Nc C (Nr C r S) := by
  simp only [Nr]; rw [Function.iterate_succ_apply']

lemma Nr_zero (S : Set α) : Nr C 0 S = S := rfl

lemma Nr_mono (r : ℕ) {S T : Set α} (h : S ⊆ T) : Nr C r S ⊆ Nr C r T := by
  induction r with
  | zero => exact h
  | succ r ih =>
    rw [Nr_succ, Nr_succ]
    rintro y ⟨x, hx, hxy⟩; exact ⟨x, ih hx, hxy⟩

lemma back2 (W : World seg C O) (j : ℕ) (S : Set α) (x y : α) (hx : x ∈ Nr C j S)
    (hxy : C x y) : x ∈ Nr C (j + 2) S := by
  rw [Nr_succ, Nr_succ]
  exact ⟨y, ⟨x, hx, hxy⟩, W.Csym x y hxy⟩

lemma back2k (W : World seg C O) (j : ℕ) (S : Set α) (x y : α) (hx : x ∈ Nr C j S)
    (hxy : C x y) (i : ℕ) : x ∈ Nr C (j + 2 * i) S := by
  induction i with
  | zero => simpa using hx
  | succ i ih =>
    have := back2 W (j + 2 * i) S x y ih hxy
    have e : j + 2 * (i + 1) = j + 2 * i + 2 := by ring
    rw [e]; exact this

lemma Nr_seg (W : World seg C O) (r : ℕ) (S : Set α) (hr : 1 ≤ r) :
    ∀ x ∈ Nr C r S, seg x := by
  obtain ⟨k, rfl⟩ : ∃ k, r = k + 1 := ⟨r - 1, by omega⟩
  rw [Nr_succ]; rintro x ⟨y, _, hyx⟩; exact (W.Cseg y x hyx).2

theorem D3_valid (W : World seg C O) (p p' q q' mp mp' : α) (hpq : C p q) (hp'q' : C p' q')
    (hmp : O p mp) (hmp' : O p' mp')
    (H : ∀ r, Odd r → ∀ A : Set α, A ⊆ Odom O → (∃ y ∈ Nr C r A, y ∈ Odom O) →
      p ∈ Nr C r {p'} ∧ p' ∈ Nr C r {p}) :
    ∀ s, (V C O s).Nonempty →
      (sig s = St.Y → p ∈ V C O s) ∧ (sig s = St.Z → q ∈ V C O s) ∧
      (sig s = St.X → mp ∈ V C O s) := by
  let Aok : Set α → Prop := fun A => A = Set.univ ∨ (A ⊆ Odom O ∧ p ∈ A ∧ p' ∈ A)
  have memA : ∀ A, Aok A → p ∈ A ∧ p' ∈ A := by
    intro A hA
    rcases hA with h | h
    · rw [h]; exact ⟨trivial, trivial⟩
    · exact h.2
  -- key lemma (K)
  have Ka : ∀ A r, Aok A → Even r → p ∈ Nr C r A ∧ p' ∈ Nr C r A := by
    intro A r hA hr
    obtain ⟨i, rfl⟩ := hr
    obtain ⟨hpA, hp'A⟩ := memA A hA
    have e : i + i = 0 + 2 * i := by ring
    rw [e]
    exact ⟨back2k W 0 A p q hpA hpq i, back2k W 0 A p' q' hp'A hp'q' i⟩
  have Kb : ∀ A r, Aok A → Odd r → q ∈ Nr C r A := by
    intro A r hA hr
    obtain ⟨i, rfl⟩ := hr
    obtain ⟨hpA, _⟩ := memA A hA
    have h1 : q ∈ Nr C 1 A := by rw [Nr_succ]; exact ⟨p, hpA, hpq⟩
    have e : 2 * i + 1 = 1 + 2 * i := by ring
    rw [e]; exact back2k W 1 A q p h1 (W.Csym p q hpq) i
  have Kc : ∀ A r, Aok A → Odd r → (∃ y ∈ Nr C r A, y ∈ Odom O) →
      p ∈ Nr C r A ∧ p' ∈ Nr C r A := by
    intro A r hA hr hy
    rcases hA with h | h
    · obtain ⟨i, rfl⟩ := hr
      have h1 : p ∈ Nr C 1 A := by
        rw [Nr_succ]; exact ⟨q, by rw [Nr_zero, h]; trivial, W.Csym p q hpq⟩
      have h1' : p' ∈ Nr C 1 A := by
        rw [Nr_succ]; exact ⟨q', by rw [Nr_zero, h]; trivial, W.Csym p' q' hp'q'⟩
      have e : 2 * i + 1 = 1 + 2 * i := by ring
      rw [e]
      exact ⟨back2k W 1 A p q h1 hpq i, back2k W 1 A p' q' h1' hp'q' i⟩
    · obtain ⟨h1, h2⟩ := H r hr A h.1 hy
      exact ⟨Nr_mono r (Set.singleton_subset_iff.mpr h.2.2) h1,
             Nr_mono r (Set.singleton_subset_iff.mpr h.2.1) h2⟩
  have pO : p ∈ Odom O := ⟨mp, hmp⟩
  have p'O : p' ∈ Odom O := ⟨mp', hmp'⟩
  have mpO : mp ∈ Odom O := ⟨p, W.Osym p mp hmp⟩
  have post_univ : step C O (Set.univ : Set α) L.o = Odom O := by
    ext x; constructor
    · rintro ⟨y, _, hyx⟩; exact ⟨y, W.Osym y x hyx⟩
    · rintro ⟨z, hz⟩; exact ⟨z, trivial, W.Osym x z hz⟩
  have post_odom : step C O (Odom O) L.o = Odom O := by
    ext x; constructor
    · rintro ⟨y, _, hyx⟩; exact ⟨y, W.Osym y x hyx⟩
    · rintro ⟨z, hz⟩; exact ⟨z, ⟨x, W.Osym x z hz⟩, W.Osym x z hz⟩
  -- the invariant
  let Inv : List L → Prop := fun s =>
    (sig s = St.Y ∧ V C O s = Set.univ) ∨
    (sig s ≠ St.Z ∧ V C O s = Odom O) ∨
    (∃ A r, 1 ≤ r ∧ V C O s = Nr C r A ∧ Aok A ∧
        (Odd r → sig s = St.Z) ∧ (Even r → sig s = St.Y)) ∨
    (sig s = St.X ∧ mp ∈ V C O s ∧ mp' ∈ V C O s ∧ ∀ x ∈ V C O s, ¬ seg x) ∨
    (sig s = St.Y ∧ p ∈ V C O s ∧ p' ∈ V C O s ∧ ∀ x ∈ V C O s, seg x ∧ x ∈ Odom O)
  have inv : ∀ s, (V C O s).Nonempty → Inv s := by
    intro s
    induction s with
    | nil => intro _; exact Or.inl ⟨rfl, rfl⟩
    | cons l s ih =>
      intro hne
      have hne' : (V C O s).Nonempty := by
        cases l with
        | c => obtain ⟨x, y, hy, _⟩ := hne; exact ⟨y, hy⟩
        | o => obtain ⟨x, y, hy, _⟩ := hne; exact ⟨y, hy⟩
      have hsig : sig (l :: s) = d3 (sig s) l := rfl
      rcases ih hne' with ⟨hs, hv⟩ | ⟨hs, hv⟩ | ⟨A, r, hr, hv, hA, ho, he⟩ |
          ⟨hs, h1, h2, h3⟩ | ⟨hs, h1, h2, h3⟩
      · -- start: s = ε-like
        cases l with
        | c =>
          refine Or.inr (Or.inr (Or.inl ⟨Set.univ, 1, le_rfl, ?_, Or.inl rfl, ?_, ?_⟩))
          · show Nc C (V C O s) = _
            rw [hv, Nr_succ, Nr_zero]
          · intro _; rw [hsig, hs]; rfl
          · intro h; exact absurd h (by decide)
        | o =>
          refine Or.inr (Or.inl ⟨?_, ?_⟩)
          · rw [hsig, hs]; decide
          · show step C O (V C O s) L.o = _
            rw [hv]; exact post_univ
      · -- all o-door regions (s = o^k)
        cases l with
        | c =>
          refine Or.inr (Or.inr (Or.inl ⟨Odom O, 1, le_rfl, ?_, Or.inr ⟨le_rfl, pO, p'O⟩,
            ?_, ?_⟩))
          · show Nc C (V C O s) = _
            rw [hv, Nr_succ, Nr_zero]
          · intro _; rw [hsig]
            cases h : sig s with
            | Y => rfl
            | Z => exact absurd h hs
            | X => rfl
          · intro h; exact absurd h (by decide)
        | o =>
          refine Or.inr (Or.inl ⟨?_, ?_⟩)
          · rw [hsig]
            cases h : sig s with
            | Y => decide
            | Z => exact absurd h hs
            | X => decide
          · show step C O (V C O s) L.o = _
            rw [hv]; exact post_odom
      · -- inside a corridor run of length r from anchor A
        cases l with
        | c =>
          refine Or.inr (Or.inr (Or.inl ⟨A, r + 1, by omega, ?_, hA, ?_, ?_⟩))
          · show Nc C (V C O s) = _
            rw [hv, Nr_succ]
          · intro hodd
            have hev : Even r := by
              rcases Nat.even_or_odd r with h | h
              · exact h
              · exact absurd hodd (Nat.not_odd_iff_even.mpr (h.add_one))
            rw [hsig, he hev]; rfl
          · intro hev
            have hod : Odd r := by
              rcases Nat.even_or_odd r with h | h
              · exact absurd hev (Nat.not_even_iff_odd.mpr (h.add_one))
              · exact h
            rw [hsig, ho hod]; rfl
        | o =>
          obtain ⟨x, y, hy, hyx⟩ := hne
          have hyO : y ∈ Odom O := ⟨x, hyx⟩
          rw [hv] at hy
          have hpp : p ∈ Nr C r A ∧ p' ∈ Nr C r A := by
            rcases Nat.even_or_odd r with h | h
            · exact Ka A r hA h
            · exact Kc A r hA h ⟨y, hy, hyO⟩
          refine Or.inr (Or.inr (Or.inr (Or.inl ⟨?_, ?_, ?_, ?_⟩)))
          · rw [hsig]
            rcases Nat.even_or_odd r with h | h
            · rw [he h]; rfl
            · rw [ho h]; rfl
          · show mp ∈ step C O (V C O s) L.o
            rw [hv]; exact ⟨p, hpp.1, hmp⟩
          · show mp' ∈ step C O (V C O s) L.o
            rw [hv]; exact ⟨p', hpp.2, hmp'⟩
          · rintro z ⟨w, hw, hwz⟩
            rw [hv] at hw
            exact o_seg_to_off W hwz (Nr_seg W r A hr w hw)
      · -- odd o-run after a corridor run: offices only
        cases l with
        | c =>
          exfalso
          obtain ⟨x, y, hy, hyx⟩ := hne
          exact h3 y hy (W.Cseg y x hyx).1
        | o =>
          refine Or.inr (Or.inr (Or.inr (Or.inr ⟨?_, ?_, ?_, ?_⟩)))
          · rw [hsig, hs]; rfl
          · exact ⟨mp, h1, W.Osym p mp hmp⟩
          · exact ⟨mp', h2, W.Osym p' mp' hmp'⟩
          · rintro z ⟨w, hw, hwz⟩
            exact ⟨o_off_to_seg W hwz (h3 w hw), ⟨w, W.Osym w z hwz⟩⟩
      · -- even o-run after a corridor run: a new anchor
        cases l with
        | c =>
          refine Or.inr (Or.inr (Or.inl ⟨V C O s, 1, le_rfl, ?_,
            Or.inr ⟨fun x hx => (h3 x hx).2, h1, h2⟩, ?_, ?_⟩))
          · show Nc C (V C O s) = _
            rw [Nr_succ, Nr_zero]
          · intro _; rw [hsig, hs]; rfl
          · intro h; exact absurd h (by decide)
        | o =>
          refine Or.inr (Or.inr (Or.inr (Or.inl ⟨?_, ?_, ?_, ?_⟩)))
          · rw [hsig, hs]; rfl
          · exact ⟨p, h1, hmp⟩
          · exact ⟨p', h2, hmp'⟩
          · rintro z ⟨w, hw, hwz⟩
            exact o_seg_to_off W hwz (h3 w hw).1
  -- read off the answers
  intro s hne
  rcases inv s hne with ⟨hs, hv⟩ | ⟨hs, hv⟩ | ⟨A, r, hr, hv, hA, ho, he⟩ |
      ⟨hs, h1, h2, h3⟩ | ⟨hs, h1, h2, h3⟩
  · refine ⟨fun _ => by rw [hv]; trivial, fun h => ?_, fun h => ?_⟩ <;> rw [hs] at h <;>
      exact absurd h (by decide)
  · refine ⟨fun _ => by rw [hv]; exact pO, fun h => absurd h hs, fun _ => by rw [hv]; exact mpO⟩
  · rw [hv]
    rcases Nat.even_or_odd r with h | h
    · have hy := he h
      refine ⟨fun _ => (Ka A r hA h).1, fun h' => ?_, fun h' => ?_⟩ <;> rw [hy] at h' <;>
        exact absurd h' (by decide)
    · have hz := ho h
      refine ⟨fun h' => ?_, fun _ => Kb A r hA h, fun h' => ?_⟩ <;> rw [hz] at h' <;>
        exact absurd h' (by decide)
  · refine ⟨fun h => ?_, fun h => ?_, fun _ => h1⟩ <;> rw [hs] at h <;>
      exact absurd h (by decide)
  · refine ⟨fun _ => h1, fun h => ?_, fun h => ?_⟩ <;> rw [hs] at h <;>
      exact absurd h (by decide)

/-- `H` holds when `p, p'` realise the shortest odd walk length `rs` between `o`-door regions. -/
theorem H_of_min (W : World seg C O) (p p' q q' : α) (hpq : C p q) (hp'q' : C p' q') (rs : ℕ)
    (hrs : Odd rs) (h1 : p ∈ Nr C rs {p'}) (h2 : p' ∈ Nr C rs {p})
    (hmin : ∀ r, Odd r → ∀ A : Set α, A ⊆ Odom O → (∃ y ∈ Nr C r A, y ∈ Odom O) → rs ≤ r) :
    ∀ r, Odd r → ∀ A : Set α, A ⊆ Odom O → (∃ y ∈ Nr C r A, y ∈ Odom O) →
      p ∈ Nr C r {p'} ∧ p' ∈ Nr C r {p} := by
  intro r hr A hA hy
  have hle := hmin r hr A hA hy
  obtain ⟨a, rfl⟩ := hrs
  obtain ⟨b, rfl⟩ := hr
  have e : 2 * b + 1 = (2 * a + 1) + 2 * (b - a) := by omega
  rw [e]
  exact ⟨back2k W _ _ p q h1 hpq _, back2k W _ _ p' q' h2 hp'q' _⟩

/-- `H` holds vacuously when no odd walk joins two `o`-door regions (take `p' = p`). -/
theorem H_of_none (p p' : α)
    (hnone : ∀ r, Odd r → ∀ A : Set α, A ⊆ Odom O → ¬ ∃ y ∈ Nr C r A, y ∈ Odom O) :
    ∀ r, Odd r → ∀ A : Set α, A ⊆ Odom O → (∃ y ∈ Nr C r A, y ∈ Odom O) →
      p ∈ Nr C r {p'} ∧ p' ∈ Nr C r {p} := by
  intro r hr A hA hy; exact absurd hy (hnone r hr A hA)

end PropA

#print axioms PropA.selfsust
#print axioms PropA.correct
#print axioms PropA.parEst_valid
#print axioms PropA.lb2
#print axioms PropA.lb3
#print axioms PropA.D3_valid
#print axioms PropA.H_of_min
#print axioms PropA.H_of_none
