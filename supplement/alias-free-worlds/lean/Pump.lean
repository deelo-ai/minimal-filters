import Mathlib

/-!
# Pumping probes for partial injections (track rev-polyk)

Core of the completeness direction of Theorem V: in a world whose letters act by partial
injections, inserting a high power of a word that is *closed for the base* (survivor position
and estimator state) never moves a surviving token; it only kills tokens.
-/

namespace RevPolyK

variable {α : Type*}

/-- `g` is a partial injection. -/
def PInj (g : α → Option α) : Prop := ∀ x y z, g x = some z → g y = some z → x = y

/-- iterate of a partial map -/
def piter (g : α → Option α) : ℕ → α → Option α
  | 0, x => some x
  | (n+1), x => (piter g n x).bind g

lemma piter_add (g : α → Option α) (a b : ℕ) (x : α) :
    piter g (a + b) x = (piter g a x).bind (piter g b) := by
  induction b with
  | zero => simp [piter]
  | succ b ih =>
    rw [← Nat.add_assoc]; simp only [piter]; rw [ih]
    cases piter g a x <;> simp [piter]

lemma piter_none_mono (g : α → Option α) (x : α) {m n : ℕ} (hmn : m ≤ n)
    (h : piter g m x = none) : piter g n x = none := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hmn
  rw [piter_add, h]; rfl

/-- cancellation: equal values at times i < j give a period j - i at the start point. -/
lemma piter_cancel (g : α → Option α) (hg : PInj g) :
    ∀ (i j : ℕ) (x y : α), i ≤ j → piter g i x = some y → piter g j x = some y →
      piter g (j - i) x = some x := by
  intro i
  induction i with
  | zero => intro j x y _ h0 hj; simp [piter] at h0; subst h0; simpa using hj
  | succ i ih =>
    intro j x y hij hi hj
    obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
    simp only [piter] at hi hj
    cases hpi : piter g i x with
    | none => rw [hpi] at hi; simp at hi
    | some y1 =>
      cases hpj : piter g j' x with
      | none => rw [hpj] at hj; simp at hj
      | some y2 =>
        rw [hpi] at hi; rw [hpj] at hj
        simp only [Option.bind_some] at hi hj
        have := hg _ _ _ hi hj; subst this
        have := ih j' x y1 (by omega) hpi hpj
        simpa [Nat.add_sub_add_right] using this

section Fin
variable [Fintype α]

/-- orbit lemma: a point either dies within `card α` steps or is periodic with a period
`1 ≤ p ≤ card α`. -/
lemma orbit (g : α → Option α) (hg : PInj g) (x : α) :
    (∃ m ≤ Fintype.card α, piter g m x = none) ∨
    (∃ p, 1 ≤ p ∧ p ≤ Fintype.card α ∧ piter g p x = some x) := by
  by_cases hd : ∃ m ≤ Fintype.card α, piter g m x = none
  · exact Or.inl hd
  · right
    push Not at hd
    have hs : ∀ n : Fin (Fintype.card α + 1), ∃ y, piter g n x = some y := by
      intro n; exact Option.ne_none_iff_exists'.mp (hd n (by omega))
    choose f hf using hs
    obtain ⟨i, j, hne, hij⟩ :=
      Fintype.exists_ne_map_eq_of_card_lt f (by simp)
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with h | h
    · refine ⟨j - i, by omega, by omega, ?_⟩
      exact piter_cancel g hg i j x (f i) h.le (hf i) (by rw [hf j, ← hij])
    · refine ⟨i - j, by omega, by omega, ?_⟩
      exact piter_cancel g hg j i x (f j) h.le (hf j) (by rw [hf i, hij])

omit [Fintype α] in
lemma piter_mul (g : α → Option α) (x : α) (p : ℕ) (hp : piter g p x = some x) :
    ∀ k, piter g (p * k) x = some x := by
  intro k; induction k with
  | zero => simp [piter]
  | succ k ih => rw [Nat.mul_succ, piter_add, ih]; simpa using hp

/-- **Uniform pumping.** `N = (card α)!` works for every point simultaneously:
`g^N` is the identity on periodic points and undefined elsewhere. -/
theorem pump (g : α → Option α) (hg : PInj g) :
    ∃ N, 1 ≤ N ∧ ∀ x, (piter g N x = some x ∨ piter g N x = none) ∧
      (piter g N x = none ↔ ∃ m, piter g m x = none) := by
  refine ⟨(Fintype.card α).factorial, Nat.factorial_pos _, fun x => ?_⟩
  rcases orbit g hg x with ⟨m, hm, hmx⟩ | ⟨p, hp1, hp2, hpx⟩
  · have : piter g (Fintype.card α).factorial x = none :=
      piter_none_mono g x (le_trans hm (Nat.self_le_factorial _)) hmx
    exact ⟨Or.inr this, ⟨fun _ => ⟨m, hmx⟩, fun _ => this⟩⟩
  · obtain ⟨k, hk⟩ := Nat.dvd_factorial (by omega) hp2
    have hfix : piter g (Fintype.card α).factorial x = some x := by
      rw [hk]; exact piter_mul g x p hpx k
    refine ⟨Or.inl hfix, ⟨fun h => by rw [hfix] at h; simp at h, ?_⟩⟩
    rintro ⟨m, hm⟩
    -- periodic points never die
    exfalso
    have hall : ∀ n, piter g n x ≠ none := by
      intro n
      have h1 : piter g (p * (n + 1)) x = some x := piter_mul g x p hpx (n + 1)
      have hle : n ≤ p * (n + 1) := by nlinarith
      intro hn
      have := piter_none_mono g x hle hn
      rw [h1] at this; simp at this
    exact hall m hm

end Fin

/-! ## Words, runs and probe insertion -/

variable {Λ : Type*}

/-- run of a word of letters, each acting by a partial map -/
def run (δ : Λ → α → Option α) : List Λ → α → Option α
  | [], x => some x
  | (z :: w), x => (δ z x).bind (run δ w)

lemma run_append (δ : Λ → α → Option α) (u v : List Λ) (x : α) :
    run δ (u ++ v) x = (run δ u x).bind (run δ v) := by
  induction u generalizing x with
  | nil => simp [run]
  | cons z u ih => simp only [List.cons_append, run]; cases δ z x <;> simp [ih]

lemma run_pinj (δ : Λ → α → Option α) (hδ : ∀ z, PInj (δ z)) : ∀ w, PInj (run δ w) := by
  intro w; induction w with
  | nil => intro x y z hx hy; simp [run] at hx hy; rw [hx, hy]
  | cons a w ih =>
    intro x y z hx hy
    simp only [run] at hx hy
    cases h1 : δ a x with
    | none => rw [h1] at hx; simp at hx
    | some x' =>
      cases h2 : δ a y with
      | none => rw [h2] at hy; simp at hy
      | some y' =>
        rw [h1] at hx; rw [h2] at hy
        simp only [Option.bind_some] at hx hy
        have := ih _ _ _ hx hy; subst this
        exact hδ a _ _ _ h1 h2

/-- `N`-fold repetition of a word -/
def rep (γ : List Λ) : ℕ → List Λ
  | 0 => []
  | (n+1) => rep γ n ++ γ

lemma run_rep (δ : Λ → α → Option α) (γ : List Λ) :
    ∀ n x, run δ (rep γ n) x = piter (run δ γ) n x := by
  intro n; induction n with
  | zero => intro x; simp [rep, run, piter]
  | succ n ih => intro x; simp only [rep, piter]; rw [run_append, ih]

/-- **Probe insertion (world side).** Let `γ` be any word and `N` its pumping exponent.
Inserting `γ^N` after `u` either kills a token or leaves its final position unchanged; it kills
every token at which `γ` is undefined (after `u`), and it keeps every token whose position
after `u` is `γ`-periodic, in particular every token that `γ` fixes. -/
theorem probe_insert [Fintype α] (δ : Λ → α → Option α) (hδ : ∀ z, PInj (δ z)) (γ : List Λ) :
    ∃ N, 1 ≤ N ∧ ∀ (u v : List Λ) (x : α),
      (run δ (u ++ rep γ N ++ v) x = none ∨ run δ (u ++ rep γ N ++ v) x = run δ (u ++ v) x) ∧
      (∀ y, run δ u x = some y → run δ γ y = none → run δ (u ++ rep γ N ++ v) x = none) ∧
      (∀ y, run δ u x = some y → run δ γ y = some y →
          run δ (u ++ rep γ N ++ v) x = run δ (u ++ v) x) := by
  obtain ⟨N, hN1, hN⟩ := pump (run δ γ) (run_pinj δ hδ γ)
  refine ⟨N, hN1, fun u v x => ⟨?_, ?_, ?_⟩⟩
  · rw [run_append, run_append, run_append]
    cases hu : run δ u x with
    | none => left; simp
    | some y =>
      simp only [Option.bind_some]; rw [run_rep]
      rcases (hN y).1 with h | h
      · right; rw [h]; simp
      · left; rw [h]; simp
  · intro y hu hγ
    rw [run_append, run_append, hu]; simp only [Option.bind_some]; rw [run_rep]
    have : piter (run δ γ) N y = none := (hN y).2.mpr ⟨1, by simp [piter, hγ]⟩
    rw [this]; simp
  · intro y hu hγ
    rw [run_append, run_append, run_append, hu]; simp only [Option.bind_some]; rw [run_rep]
    have hfix : piter (run δ γ) N y = some y := by
      have := piter_mul (run δ γ) y 1 (by simp [piter, hγ]) N
      simpa using this
    rw [hfix]; simp

/-- **Probe insertion (base side).** The base (survivor position together with the estimator
state) is a deterministic partial automaton; if `γ` is a closed walk at the base state reached
by `u`, then inserting `γ^N` does not change where the base ends after `u ++ γ^N ++ v`. -/
theorem base_insert {β : Type*} (step : Λ → β → Option β) (γ : List Λ) (b : β)
    (hγ : run step γ b = some b) (N : ℕ) (u v : List Λ) (b0 : β) (hu : run step u b0 = some b) :
    run step (u ++ rep γ N ++ v) b0 = run step (u ++ v) b0 := by
  rw [run_append, run_append, run_append, hu]; simp only [Option.bind_some]
  rw [run_rep]
  have := piter_mul (run step γ) b 1 (by simp [piter, hγ]) N
  simp at this; rw [this]; simp

/-- **Refutations survive probe insertion.** Suppose tokens move by partial injections,
the base by a deterministic partial map, and a refutation is judged by: the base end state is
`d`, and every token alive at the end lies in a set `Good` (union semantics: dead tokens impose
nothing). If `u ++ v` is a refutation, so is `u ++ γ^N ++ v` for a base-closed `γ`, and the
latter additionally kills every token undefined under `γ` after `u`. -/
theorem refutation_preserved [Fintype α] (δ : Λ → α → Option α) (hδ : ∀ z, PInj (δ z))
    {β : Type*} (step : Λ → β → Option β) (γ : List Λ) :
    ∃ N, 1 ≤ N ∧ ∀ (u v : List Λ) (b0 b d : β) (X : Finset α) (Good : α → Prop),
      run step u b0 = some b → run step γ b = some b →
      run step (u ++ v) b0 = some d →
      (∀ x ∈ X, ∀ y, run δ (u ++ v) x = some y → Good y) →
      run step (u ++ rep γ N ++ v) b0 = some d ∧
      (∀ x ∈ X, ∀ y, run δ (u ++ rep γ N ++ v) x = some y → Good y) := by
  obtain ⟨N, hN1, hN⟩ := probe_insert δ hδ γ
  refine ⟨N, hN1, fun u v b0 b d X Good hu hγ hd hgood => ⟨?_, ?_⟩⟩
  · rw [base_insert step γ b hγ N u v b0 hu, hd]
  · intro x hx y hy
    rcases (hN u v x).1 with h | h
    · rw [h] at hy; simp at hy
    · rw [h] at hy; exact hgood x hx y hy

/-! ## Killability is an invariant of the strongly connected component of the base -/

/-- a world vertex `b` (a token position) is *killable* at base state `bs` if some closed walk of
the base at `bs` is undefined at `b`. -/
def Killable {β : Type*} (δ : Λ → α → Option α) (step : Λ → β → Option β) (bs : β) (b : α) :
    Prop := ∃ γ, run step γ bs = some bs ∧ run δ γ b = none

lemma run_closed_rep {β : Type*} (step : Λ → β → Option β) (ρ : List Λ) (bs : β)
    (h : run step ρ bs = some bs) (n : ℕ) : run step (rep ρ n) bs = some bs := by
  rw [run_rep]; have := piter_mul (run step ρ) bs 1 (by simp [piter, h]) n; simpa using this

lemma piter_succ' (g : α → Option α) (n : ℕ) (x y : α) (h : g x = some y) :
    piter g (n + 1) x = piter g n y := by
  rw [Nat.add_comm, piter_add]; simp [piter, h]

/-- **Lemma 3 (invariance).** If `u` leads the base from `bs` to `bs'`, `u'` leads it back, and the
token at `b` is carried by `u` to `c`, then `b` is killable at `bs` iff `c` is killable at `bs'`. -/
theorem killable_invariant [Fintype α] (δ : Λ → α → Option α) (hδ : ∀ z, PInj (δ z))
    {β : Type*} (step : Λ → β → Option β) (bs bs' : β) (u u' : List Λ) (b c : α)
    (hu : run step u bs = some bs') (hu' : run step u' bs' = some bs)
    (hbc : run δ u b = some c) :
    Killable δ step bs b ↔ Killable δ step bs' c := by
  constructor
  · rintro ⟨γ, hγ, hkill⟩
    cases hc : run δ u' c with
    | none =>
      refine ⟨u' ++ u, ?_, ?_⟩
      · rw [run_append, hu']; simpa using hu
      · rw [run_append, hc]; rfl
    | some b2 =>
      set ρ := u ++ u' with hρ
      have hρc : run step ρ bs = some bs := by rw [hρ, run_append, hu]; simpa using hu'
      have hρb : run δ ρ b = some b2 := by rw [hρ, run_append, hbc]; simpa using hc
      rcases orbit (run δ ρ) (run_pinj δ hδ ρ) b with ⟨m, -, hm⟩ | ⟨p, hp1, -, hp⟩
      · -- the orbit of `b` under `ρ` dies at time `m ≥ 1`
        have hm1 : 1 ≤ m := by
          rcases Nat.eq_zero_or_pos m with h0 | h0
          · subst h0; simp [piter] at hm
          · exact h0
        obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
        refine ⟨u' ++ rep ρ m' ++ u, ?_, ?_⟩
        · rw [run_append, run_append, hu']; simp only [Option.bind_some]
          rw [run_closed_rep step ρ bs hρc]; simpa using hu
        · rw [run_append, run_append, hc]; simp only [Option.bind_some]
          rw [run_rep, ← piter_succ' _ m' b b2 hρb, hm]; rfl
      · -- `b` is `ρ`-periodic with period `p ≥ 1`
        obtain ⟨p', rfl⟩ : ∃ p', p = p' + 1 := ⟨p - 1, by omega⟩
        refine ⟨u' ++ rep ρ p' ++ γ ++ u, ?_, ?_⟩
        · rw [run_append, run_append, run_append, hu']; simp only [Option.bind_some]
          rw [run_closed_rep step ρ bs hρc]; simp only [Option.bind_some]; rw [hγ]; simpa using hu
        · rw [run_append, run_append, run_append, hc]; simp only [Option.bind_some]
          rw [run_rep, ← piter_succ' _ p' b b2 hρb, hp]; simp only [Option.bind_some]; rw [hkill]; rfl
  · rintro ⟨γ', hγ', hkill⟩
    refine ⟨u ++ γ' ++ u', ?_, ?_⟩
    · rw [run_append, run_append, hu]; simp only [Option.bind_some]; rw [hγ']; simpa using hu'
    · rw [run_append, run_append, hbc]; simp only [Option.bind_some]; rw [hkill]; rfl

/-- **Lemma 4(i).** A token that is not killable at `bs` survives every walk that keeps the
base inside the strongly connected component of `bs` (i.e. every walk that can be closed). -/
theorem unkillable_survives {β : Type*} (δ : Λ → α → Option α) (step : Λ → β → Option β)
    (bs bs' : β) (u u' : List Λ) (b : α)
    (hu : run step u bs = some bs') (hu' : run step u' bs' = some bs)
    (hk : ¬ Killable δ step bs b) : run δ u b ≠ none := by
  intro hnone
  apply hk
  refine ⟨u ++ u', ?_, ?_⟩
  · rw [run_append, hu]; simpa using hu'
  · rw [run_append, hnone]; rfl

end RevPolyK

#print axioms RevPolyK.killable_invariant
#print axioms RevPolyK.unkillable_survives

#print axioms RevPolyK.pump
#print axioms RevPolyK.probe_insert
#print axioms RevPolyK.refutation_preserved
