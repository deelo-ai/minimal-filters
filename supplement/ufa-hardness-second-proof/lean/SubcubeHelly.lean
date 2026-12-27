import Mathlib

/-! Helly property for subcubes (patterns over {0,1,*}), used in the h(T+1) lower bound (Thm S.3'):
a set of pairwise-intersecting subcubes has a common point. Hence the DFA-state classes of
pattern-strings p (or p#v for a fixed v), which must be pairwise intersecting, each have a common
point, so their number is at least the hitting number h. -/

/-- a pattern: `none` = `*`, `some b` = fixed bit `b`. -/
abbrev Pat (m : ℕ) := Fin m → Option Bool

def Pat.hits {m : ℕ} (p : Pat m) (x : Fin m → Bool) : Prop := ∀ i, p i = none ∨ p i = some (x i)

theorem subcube_helly {m : ℕ} (S : Set (Pat m))
    (hpair : ∀ p ∈ S, ∀ q ∈ S, ∃ y, p.hits y ∧ q.hits y) :
    ∃ x, ∀ p ∈ S, p.hits x := by
  classical
  refine ⟨fun i => if ∃ q ∈ S, q i = some true then true else false, ?_⟩
  intro p hp i
  rcases hpi : p i with _ | b
  · exact Or.inl rfl
  · right
    cases b with
    | true =>
      have : ∃ q ∈ S, q i = some true := ⟨p, hp, hpi⟩
      simp [this]
    | false =>
      have hno : ¬ ∃ q ∈ S, q i = some true := by
        rintro ⟨q, hq, hqi⟩
        obtain ⟨y, hy1, hy2⟩ := hpair p hp q hq
        rcases hy1 i with h1 | h1 <;> rcases hy2 i with h2 | h2
        · simp_all
        · simp_all
        · simp_all
        · rw [hpi] at h1; rw [hqi] at h2
          have e1 := Option.some.inj h1; have e2 := Option.some.inj h2
          rw [← e1] at e2; exact Bool.noConfusion e2
      simp [hno]

/-- Counting corollary: if a finite family `fam` is split by a map `cls` into classes that are
pairwise intersecting, then the number of classes used is at least the size of the smallest hitting set,
i.e. there is a hitting set of size ≤ |image of cls|. -/
theorem hitting_le_classes {m : ℕ} {ι : Type} [DecidableEq ι] (fam : Finset (Pat m)) (cls : Pat m → ι)
    (hcls : ∀ p ∈ fam, ∀ q ∈ fam, cls p = cls q → ∃ y, p.hits y ∧ q.hits y) :
    ∃ H : Finset (Fin m → Bool), H.card ≤ (fam.image cls).card ∧ ∀ p ∈ fam, ∃ x ∈ H, p.hits x := by
  classical
  have key : ∀ c, ∃ x : Fin m → Bool, ∀ p ∈ fam, cls p = c → p.hits x := by
    intro c
    obtain ⟨x, hx⟩ := subcube_helly {p | p ∈ fam ∧ cls p = c}
      (fun p hp q hq => hcls p hp.1 q hq.1 (hp.2.trans hq.2.symm))
    exact ⟨x, fun p hp hc => hx p ⟨hp, hc⟩⟩
  choose pt hpt using key
  refine ⟨(fam.image cls).image pt, Finset.card_image_le, ?_⟩
  intro p hp
  exact ⟨pt (cls p), Finset.mem_image.2 ⟨cls p, Finset.mem_image_of_mem _ hp, rfl⟩, hpt _ p hp rfl⟩

#print axioms subcube_helly
#print axioms hitting_le_classes
