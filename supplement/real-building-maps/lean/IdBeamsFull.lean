import Mathlib

/-!
# Theorem 1 (unique undirected beams): min = n iff the room graph is triangle-free

Rooms `α`, doors `δ`, `ends d = (x, y)` with `x ≠ y`.  Observation = door identity, no direction.
Histories are stored REVERSED (`d :: s` = history `s` followed by door `d`).  `V s` is the belief
(`V [] = univ`: unknown start).  An estimator (complete DFA, any state type `Q`) is valid
(Zhang–Shell union semantics, identity colours) iff its output lies in `V s` whenever `V s ≠ ∅`.

* `upper`     : triangle-free  ⇒  the `α`-state estimator `next` is valid       (min ≤ n)
* `lower`     : every singleton reachable ⇒ every valid estimator has ≥ |α| states (min ≥ n)
* `lower_tri` : every singleton reachable and a triangle ⇒ ≥ |α| + 1 states     (min ≥ n+1)
-/

namespace IdBeams

open Classical

variable {α δ : Type*} (ends : δ → α × α)

def crosses (d : δ) (x y : α) : Prop := ends d = (x, y) ∨ ends d = (y, x)

def V : List δ → Set α
  | [] => Set.univ
  | d :: s => {y | ∃ x ∈ V s, crosses ends d x y}

def Adj (x y : α) : Prop := ∃ d, crosses ends d x y

def TriFree : Prop := ∀ a b c : α, Adj ends a b → Adj ends b c → Adj ends a c → False

/-- the n-state estimator: state = claimed room -/
noncomputable def next (c : α) (d : δ) : α :=
  if c = (ends d).1 then (ends d).2
  else if c = (ends d).2 then (ends d).1
  else if Adj ends c (ends d).1 then (ends d).2 else (ends d).1

noncomputable def run (r0 : α) : List δ → α
  | [] => r0
  | d :: s => next ends (run r0 s) d

variable {ends}

lemma crosses_symm {d : δ} {x y : α} (h : crosses ends d x y) : crosses ends d y x := by
  unfold crosses at *; tauto

lemma crosses_fst {d : δ} : crosses ends d (ends d).1 (ends d).2 := Or.inl rfl
lemma crosses_snd {d : δ} : crosses ends d (ends d).2 (ends d).1 := Or.inr rfl

lemma mem_ends {d : δ} {x y : α} (h : crosses ends d x y) :
    (x = (ends d).1 ∧ y = (ends d).2) ∨ (x = (ends d).2 ∧ y = (ends d).1) := by
  rcases h with h | h <;> simp [h]

/-- after at least one door, the belief lies in the endpoints of the last door -/
lemma V_sub {d : δ} {s : List δ} {z : α} (hz : z ∈ V ends (d :: s)) :
    z = (ends d).1 ∨ z = (ends d).2 := by
  obtain ⟨x, -, hx⟩ := hz
  rcases mem_ends hx with ⟨-, h⟩ | ⟨-, h⟩ <;> simp [h]

theorem upper (hdist : ∀ d, (ends d).1 ≠ (ends d).2) (htf : TriFree ends) (r0 : α) :
    ∀ s : List δ, (V ends s).Nonempty → run ends r0 s ∈ V ends s := by
  intro s
  induction s with
  | nil => intro _; trivial
  | cons d s ih =>
    intro hne
    obtain ⟨y, x, hxV, hxy⟩ := hne
    have hc : run ends r0 s ∈ V ends s := ih ⟨x, hxV⟩
    set c := run ends r0 s with hcdef
    show next ends c d ∈ V ends (d :: s)
    unfold next
    by_cases h1 : c = (ends d).1
    · rw [if_pos h1]; exact ⟨c, hc, h1 ▸ crosses_fst⟩
    rw [if_neg h1]
    by_cases h2 : c = (ends d).2
    · rw [if_pos h2]; exact ⟨c, hc, h2 ▸ crosses_snd⟩
    rw [if_neg h2]
    -- c is not an endpoint of d; x ∈ V s is an endpoint of d
    have hx' : x = (ends d).1 ∨ x = (ends d).2 := by
      rcases mem_ends hxy with ⟨h, -⟩ | ⟨h, -⟩ <;> simp [h]
    cases s with
    | nil =>
      -- V [] = univ: both endpoints are in the new belief
      by_cases h3 : Adj ends c (ends d).1
      · rw [if_pos h3]; exact ⟨(ends d).1, trivial, crosses_fst⟩
      · rw [if_neg h3]; exact ⟨(ends d).2, trivial, crosses_snd⟩
    | cons e s0 =>
      -- c and x both lie in the endpoints of e, and c ≠ x, so c ~ x via e
      have hxc : x ≠ c := by
        rintro rfl; rcases hx' with h | h; exact h1 h; exact h2 h
      have hadj : Adj ends c x := by
        refine ⟨e, ?_⟩
        rcases V_sub hc with hc1 | hc1 <;> rcases V_sub hxV with hx1 | hx1
        · exact absurd (hx1.trans hc1.symm) hxc
        · left; rw [hc1, hx1]
        · right; rw [hc1, hx1]
        · exact absurd (hx1.trans hc1.symm) hxc
      rcases hx' with hx1 | hx1
      · rw [hx1] at hadj
        rw [if_pos hadj]; exact ⟨x, hxV, hx1 ▸ crosses_fst⟩
      · have hn : ¬ Adj ends c (ends d).1 := by
          intro h3
          rw [hx1] at hadj
          exact htf c (ends d).1 (ends d).2 h3 ⟨d, crosses_fst⟩ hadj
        rw [if_neg hn]; exact ⟨x, hxV, hx1 ▸ crosses_snd⟩

/-! ## Lower bounds, for an arbitrary estimator with state type `Q` -/

variable {Q : Type*} [Fintype Q] [Fintype α]

/-- a complete deterministic estimator -/
structure Est (α δ Q : Type*) where
  q0 : Q
  tr : Q → δ → Q
  out : Q → α

def Est.run (M : Est α δ Q) : List δ → Q
  | [] => M.q0
  | d :: s => M.tr (M.run s) d

def Valid (M : Est α δ Q) : Prop := ∀ s, (V ends s).Nonempty → M.out (M.run s) ∈ V ends s

theorem lower (M : Est α δ Q) (hM : Valid (ends := ends) M)
    (hloc : ∀ v : α, ∃ s, V ends s = {v}) : Fintype.card α ≤ Fintype.card Q := by
  choose sv hsv using hloc
  refine Fintype.card_le_of_injective (fun v => M.run (sv v)) ?_
  intro u v huv
  have hu := hM (sv u) (by rw [hsv u]; exact Set.singleton_nonempty u)
  have hv := hM (sv v) (by rw [hsv v]; exact Set.singleton_nonempty v)
  rw [hsv u] at hu; rw [hsv v] at hv
  simp only [Set.mem_singleton_iff] at hu hv
  simp only at huv
  rw [huv] at hu; exact hu.symm.trans hv

lemma V_single {s : List δ} {d : δ} {v u : α} (hdist : ∀ d, (ends d).1 ≠ (ends d).2)
    (hs : V ends s = {v}) (h : crosses ends d v u) : V ends (d :: s) = {u} := by
  ext y
  simp only [V, hs, Set.mem_singleton_iff, exists_eq_left, Set.mem_setOf_eq]
  constructor
  · intro hy
    rcases mem_ends hy with ⟨a1, a2⟩ | ⟨a1, a2⟩ <;> rcases mem_ends h with ⟨b1, b2⟩ | ⟨b1, b2⟩
    · rw [a2, b2]
    · exact absurd (a1.symm.trans b1) (hdist d)
    · exact absurd (b1.symm.trans a1) (hdist d)
    · rw [a2, b2]
  · rintro rfl; exact h

theorem lower_tri (hdist : ∀ d, (ends d).1 ≠ (ends d).2) (M : Est α δ Q)
    (hM : Valid (ends := ends) M) (hloc : ∀ v : α, ∃ s, V ends s = {v})
    (a b c : α) (hab : Adj ends a b) (hbc : Adj ends b c) (hac : Adj ends a c) :
    Fintype.card α < Fintype.card Q := by
  rcases (lower M hM hloc).lt_or_eq with h | h
  · exact h
  exfalso
  choose sv hsv using hloc
  set f : α → Q := fun v => M.run (sv v) with hf
  have outs : ∀ {s v}, V ends s = {v} → M.out (M.run s) = v := by
    intro s v hs
    have := hM s (by rw [hs]; exact Set.singleton_nonempty v)
    rwa [hs, Set.mem_singleton_iff] at this
  have finj : Function.Injective f := by
    intro u v huv
    have h1 := outs (hsv u); have h2 := outs (hsv v)
    simp only [hf] at huv; rw [huv] at h1; exact h1.symm.trans h2
  have fbij : Function.Bijective f := (Fintype.bijective_iff_injective_and_card f).2 ⟨finj, h⟩
  -- every history with a singleton belief {v} ends in f v
  have atf : ∀ {s v}, V ends s = {v} → M.run s = f v := by
    intro s v hs
    obtain ⟨w, hw⟩ := fbij.2 (M.run s)
    have h1 := outs hs
    have h2 := outs (hsv w)
    rw [← hw] at h1; simp only [hf] at h1; rw [h2] at h1; rw [← hw, h1]
  -- forcing: the transition of f v on a door v–u is f u
  have force : ∀ {v u d}, crosses ends d v u → M.tr (f v) d = f u := by
    intro v u d hd
    have := atf (V_single hdist (hsv v) hd)
    simpa [Est.run, hf] using this
  -- a pair {x, y} (door d) is the belief of [d]; it is reached at f x for some history
  have pair_at : ∀ {x y d}, crosses ends d x y → ∃ s, V ends s = {x, y} ∧ M.run s = f x := by
    intro x y d hd
    have hV : V ends [d] = {x, y} := by
      ext z
      simp only [V, Set.mem_univ, true_and, Set.mem_insert_iff, Set.mem_singleton_iff,
        Set.mem_setOf_eq]
      constructor
      · rintro ⟨w, hw⟩
        rcases mem_ends hw with ⟨-, h2⟩ | ⟨-, h2⟩ <;> rcases mem_ends hd with ⟨b1, b2⟩ | ⟨b1, b2⟩
        · right; rw [h2, b2]
        · left; rw [h2, b1]
        · left; rw [h2, b1]
        · right; rw [h2, b2]
      · rintro (rfl | rfl)
        · exact ⟨y, crosses_symm hd⟩
        · exact ⟨x, hd⟩
    obtain ⟨w, hw⟩ := fbij.2 (M.run [d])
    have hout := hM [d] (by rw [hV]; exact ⟨x, Or.inl rfl⟩)
    rw [hV, ← hw] at hout
    have hfw := outs (hsv w)
    simp only [hf] at hfw ⊢
    rw [hfw] at hout
    rcases hout with hwx | hwy
    · exact ⟨[d], hV, by rw [← hw, hwx]⟩
    · refine ⟨d :: [d], ?_, ?_⟩
      · ext z
        have hV' : ∀ t, t ∈ V ends [d] ↔ t = x ∨ t = y := by
          intro t; rw [hV]; simp
        show (∃ u ∈ V ends [d], crosses ends d u z) ↔ z ∈ ({x, y} : Set α)
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
        constructor
        · rintro ⟨u, -, hz⟩
          rcases mem_ends hz with ⟨a1, a2⟩ | ⟨a1, a2⟩ <;> rcases mem_ends hd with ⟨b1, b2⟩ | ⟨b1, b2⟩
          · right; rw [a2, b2]
          · left; rw [a2, b1]
          · left; rw [a2, b1]
          · right; rw [a2, b2]
        · rintro (h | h)
          · rw [h]; exact ⟨y, (hV' y).2 (Or.inr rfl), crosses_symm hd⟩
          · rw [h]; exact ⟨x, (hV' x).2 (Or.inl rfl), hd⟩
      · show M.tr (M.run [d]) d = M.run (sv x)
        rw [← hw, hwy]; exact force (crosses_symm hd)
  obtain ⟨dab, hdab⟩ := hab
  obtain ⟨dac, hdac⟩ := hac
  obtain ⟨dbc, hdbc⟩ := hbc
  have hab' : a ≠ b := by
    intro e; subst e; rcases mem_ends hdab with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact hdist dab (h1.symm.trans h2)
    · exact hdist dab (h2.symm.trans h1)
  have hac' : a ≠ c := by
    intro e; subst e; rcases mem_ends hdac with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact hdist dac (h1.symm.trans h2)
    · exact hdist dac (h2.symm.trans h1)
  have hbc' : b ≠ c := by
    intro e; subst e; rcases mem_ends hdbc with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact hdist dbc (h1.symm.trans h2)
    · exact hdist dbc (h2.symm.trans h1)
  obtain ⟨h1, hV1, hq1⟩ := pair_at hdab
  obtain ⟨h2, hV2, hq2⟩ := pair_at hdac
  -- {a,b} --dbc--> {c} ;  {a,c} --dbc--> {b}
  have post : ∀ {x y z w : α} {s : List δ}, V ends s = {x, y} → crosses ends dbc y z →
      x ≠ (ends dbc).1 → x ≠ (ends dbc).2 → V ends (dbc :: s) = {z} := by
    intro x y z w s hs hyz hx1 hx2
    ext t
    simp only [V, hs, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_setOf_eq]
    constructor
    · rintro ⟨u, hu, hut⟩
      rcases hu with rfl | rfl
      · rcases mem_ends hut with ⟨e1, -⟩ | ⟨e1, -⟩
        · exact absurd e1 hx1
        · exact absurd e1 hx2
      · rcases mem_ends hut with ⟨a1, a2⟩ | ⟨a1, a2⟩ <;> rcases mem_ends hyz with ⟨b1, b2⟩ | ⟨b1, b2⟩
        · rw [a2, b2]
        · exact absurd (a1.symm.trans b1) (hdist dbc)
        · exact absurd (b1.symm.trans a1) (hdist dbc)
        · rw [a2, b2]
    · intro ht; rw [ht]; exact ⟨y, Or.inr rfl, hyz⟩
  have ea : a ≠ (ends dbc).1 ∧ a ≠ (ends dbc).2 := by
    rcases mem_ends hdbc with ⟨e1, e2⟩ | ⟨e1, e2⟩
    · exact ⟨fun h => hab' (h.trans e1.symm), fun h => hac' (h.trans e2.symm)⟩
    · exact ⟨fun h => hac' (h.trans e2.symm), fun h => hab' (h.trans e1.symm)⟩
  have V1 := post (w := a) hV1 hdbc ea.1 ea.2
  have V2 := post (w := a) hV2 (crosses_symm hdbc) ea.1 ea.2
  have o1 := outs V1
  have o2 := outs V2
  simp only [Est.run] at o1 o2
  rw [hq1] at o1; rw [hq2] at o2
  exact hbc' (o2.symm.trans o1)


/-! ## Round 3: Lemma 0 (localisation) and the closed `iff` statement -/

lemma V_one (d : δ) : V ends [d] = {(ends d).1, (ends d).2} := by
  ext z
  simp only [V, Set.mem_univ, true_and, Set.mem_insert_iff, Set.mem_singleton_iff,
    Set.mem_setOf_eq]
  constructor
  · rintro ⟨w, hw⟩
    rcases mem_ends hw with ⟨-, h2⟩ | ⟨-, h2⟩
    · right; exact h2
    · left; exact h2
  · rintro (rfl | rfl)
    · exact ⟨(ends d).2, crosses_snd⟩
    · exact ⟨(ends d).1, crosses_fst⟩

/-- a path from inside `S` to outside `S` has an edge leaving `S` -/
lemma exit_edge (S : Set α) {x z : α} (h : Relation.ReflTransGen (Adj ends) x z)
    (hx : x ∈ S) (hz : z ∉ S) : ∃ u ∈ S, ∃ w, w ∉ S ∧ Adj ends u w := by
  induction h with
  | refl => exact absurd hx hz
  | @tail b c _ hbc ih =>
    by_cases hb : b ∈ S
    · exact ⟨b, hb, c, hz, hbc⟩
    · exact ih hb

/-- from a localised room, walking along a path keeps the robot localised -/
lemma walk (hdist : ∀ d, (ends d).1 ≠ (ends d).2) {w v : α} {s : List δ}
    (hs : V ends s = {w}) (h : Relation.ReflTransGen (Adj ends) w v) :
    ∃ s', V ends s' = {v} := by
  induction h with
  | refl => exact ⟨s, hs⟩
  | tail _ hbc ih =>
    obtain ⟨s1, hs1⟩ := ih
    obtain ⟨d, hd⟩ := hbc
    exact ⟨d :: s1, V_single hdist hs1 hd⟩

def Conn (e : δ → α × α) : Prop := ∀ u v : α, Relation.ReflTransGen (Adj e) u v

/-- **Lemma 0.** In a connected building with at least 3 rooms every singleton is reachable. -/
theorem loc (hdist : ∀ d, (ends d).1 ≠ (ends d).2) (hconn : Conn ends)
    (h3 : 2 < Fintype.card α) : ∀ v : α, ∃ s, V ends s = {v} := by
  intro v
  obtain ⟨x, y, hxy⟩ := Fintype.exists_pair_of_one_lt_card (by omega : 1 < Fintype.card α)
  -- some door d0 exists
  obtain ⟨d0, -⟩ : ∃ d0 : δ, True := by
    rcases Relation.ReflTransGen.cases_tail (hconn x y) with h | ⟨c, -, d, -⟩
    · exact absurd h.symm hxy
    · exact ⟨d, trivial⟩
  set x' := (ends d0).1
  set y' := (ends d0).2
  let S : Set α := {t | t = x' ∨ t = y'}
  -- a third room z outside {x', y'}
  obtain ⟨z, hz⟩ : ∃ z, z ∉ S := by
    by_contra hcon
    push_neg at hcon
    have hsub : (Finset.univ : Finset α) ⊆ {x', y'} := by
      intro t _
      rcases hcon t with h | h <;> simp [h]
    have := Finset.card_le_card hsub
    rw [Finset.card_univ] at this
    have h2 : ({x', y'} : Finset α).card ≤ 2 := Finset.card_le_two
    omega
  obtain ⟨u, hu, w, hw, d1, hd1⟩ := exit_edge S (hconn x' z) (Or.inl rfl) hz
  -- V [d1, d0] = {w}
  have hV : V ends (d1 :: [d0]) = {w} := by
    have h0 : V ends [d0] = {x', y'} := V_one d0
    ext t
    show (∃ p ∈ V ends [d0], crosses ends d1 p t) ↔ t ∈ ({w} : Set α)
    rw [h0]
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨p, hp, hpt⟩
      have hpS : p ∈ S := hp
      have hpw : p ≠ w := fun e => hw (e ▸ hpS)
      rcases mem_ends hpt with ⟨a1, a2⟩ | ⟨a1, a2⟩ <;>
        rcases mem_ends hd1 with ⟨b1, b2⟩ | ⟨b1, b2⟩
      · rw [a2, ← b2]
      · exact absurd (a1.trans b2.symm) hpw
      · exact absurd (a1.trans b2.symm) hpw
      · rw [a2, ← b2]
    · intro ht
      rw [ht]
      exact ⟨u, hu, hd1⟩
  exact walk hdist hV (hconn w v)

/-- Theorem 1(1) without hypotheses on reachability: `min ≥ n`. -/
theorem min_ge (hdist : ∀ d, (ends d).1 ≠ (ends d).2) (hconn : Conn ends)
    (h3 : 2 < Fintype.card α) (M : Est α δ Q) (hM : Valid (ends := ends) M) :
    Fintype.card α ≤ Fintype.card Q :=
  lower M hM (loc hdist hconn h3)

/-- Theorem 1(3a): a triangle forces `min ≥ n + 1`. -/
theorem min_gt_of_triangle (hdist : ∀ d, (ends d).1 ≠ (ends d).2) (hconn : Conn ends)
    (h3 : 2 < Fintype.card α) (htri : ¬ TriFree ends) (M : Est α δ Q)
    (hM : Valid (ends := ends) M) : Fintype.card α < Fintype.card Q := by
  unfold TriFree at htri
  push_neg at htri
  obtain ⟨a, b, c, hab, hbc, hac, -⟩ := htri
  exact lower_tri hdist M hM (loc hdist hconn h3) a b c hab hbc hac

/-- **Theorem 1 (closed form).** For a connected building with `n ≥ 3` rooms, a valid complete
deterministic estimator with exactly `n` states exists iff the room graph is triangle-free.
Together with `min_ge` this is `min = n ↔ triangle-free`. -/
theorem exists_n_iff (hdist : ∀ d, (ends d).1 ≠ (ends d).2) (hconn : Conn ends)
    (h3 : 2 < Fintype.card α) :
    (∃ M : Est α δ (Fin (Fintype.card α)), Valid (ends := ends) M) ↔ TriFree ends := by
  constructor
  · rintro ⟨M, hM⟩
    by_contra htri
    have := min_gt_of_triangle hdist hconn h3 htri M hM
    simp at this
  · intro htf
    obtain ⟨r0⟩ : Nonempty α := Fintype.card_pos_iff.mp (by omega)
    let e := Fintype.equivFin α
    let M : Est α δ (Fin (Fintype.card α)) :=
      { q0 := e r0, tr := fun q d => e (next ends (e.symm q) d), out := fun q => e.symm q }
    have hrun : ∀ s, M.run s = e (run ends r0 s) := by
      intro s
      induction s with
      | nil => rfl
      | cons d s ih =>
        show M.tr (M.run s) d = e (next ends (run ends r0 s) d)
        rw [ih]
        show e (next ends (e.symm (e (run ends r0 s))) d) = _
        rw [Equiv.symm_apply_apply]
    refine ⟨M, fun s hs => ?_⟩
    rw [hrun s]
    show e.symm (e (run ends r0 s)) ∈ V ends s
    rw [Equiv.symm_apply_apply]
    exact upper hdist htf r0 s hs

end IdBeams

#print axioms IdBeams.upper
#print axioms IdBeams.lower
#print axioms IdBeams.lower_tri
#print axioms IdBeams.loc
#print axioms IdBeams.min_ge
#print axioms IdBeams.min_gt_of_triangle
#print axioms IdBeams.exists_n_iff
