import ThmBDefs

/-!
# A generic layered NFA: position-wise letter constraints plus two parity checks

Let `ι` be a finite coordinate set, `e : ι ≃ Fin m` the reading order. A *branch* `b : B`
specifies, for every coordinate `j`, a set `allow b j` of admissible letters, and optional
parity targets `tx b`, `ty b` for the number of `1`s on two coordinate regions `rx`, `ry`.

`M` reads a word of length `m` letter by letter; its state is
`(branch, position, parity on rx so far, parity on ry so far)`, so it has
`|B| · (m+1) · 4` states. It guesses the branch at the start (all branches are initial).

Main result `acc_M`: `M` accepts `p : Fin m → Option Bool` iff some branch `b` admits every
letter of `p ∘ e` and the two parities of `p ∘ e` meet the targets of `b`.
-/

namespace Machine

open ThmB

set_option linter.unusedSectionVars false

variable {ι : Type} [Fintype ι] {m : ℕ} (e : ι ≃ Fin m) {B : Type}
  (allow : B → ι → Option Bool → Prop) (rx ry : ι → Bool) (tx ty : B → Option Bool)

/-- region test on positions -/
def rpos (r : ι → Bool) (i : ℕ) : Bool := if h : i < m then r (e.symm ⟨i, h⟩) else false

/-- number of `1`s at positions of region `r` in `w` -/
def pc (r : ι → Bool) (w : List (Option Bool)) : ℕ :=
  ((Finset.range w.length).filter (fun i => rpos e r i = true ∧ w[i]? = some (some true))).card

/-- parity of the number of `1`s of `q : ι → Option Bool` on region `r` -/
def par (r : ι → Bool) (q : ι → Option Bool) : Bool :=
  decide ((Finset.univ.filter (fun j => r j = true ∧ q j = some true)).card % 2 = 1)

abbrev St (B : Type) (m : ℕ) := B × Fin (m + 1) × Bool × Bool

def M : NFA (St B m) where
  init := {s | s.2.1 = 0 ∧ s.2.2.1 = false ∧ s.2.2.2 = false}
  δ s x := {s' | ∃ h : s.2.1.val < m, allow s.1 (e.symm ⟨s.2.1.val, h⟩) x ∧
      s'.1 = s.1 ∧ s'.2.1.val = s.2.1.val + 1 ∧
      s'.2.2.1 = xor s.2.2.1 (rx (e.symm ⟨s.2.1.val, h⟩) && decide (x = some true)) ∧
      s'.2.2.2 = xor s.2.2.2 (ry (e.symm ⟨s.2.1.val, h⟩) && decide (x = some true))}
  fin := {s | s.2.1.val = m ∧ (∀ π, tx s.1 = some π → s.2.2.1 = π) ∧
      (∀ π, ty s.1 = some π → s.2.2.2 = π)}

/-- the run invariant -/
def Inv (w : List (Option Bool)) (s : St B m) : Prop :=
  w.length ≤ m ∧ s.2.1.val = w.length ∧
    (∀ i (hi : i < w.length) (hm : i < m), allow s.1 (e.symm ⟨i, hm⟩) w[i]) ∧
    s.2.2.1 = decide (pc e rx w % 2 = 1) ∧ s.2.2.2 = decide (pc e ry w % 2 = 1)

lemma pc_nil (r : ι → Bool) : pc e r [] = 0 := by simp [pc]

lemma pc_snoc (r : ι → Bool) (w : List (Option Bool)) (x : Option Bool) :
    pc e r (w ++ [x]) = pc e r w +
      (if rpos e r w.length = true ∧ x = some true then 1 else 0) := by
  unfold pc
  rw [List.length_append, List.length_singleton, Finset.range_add_one, Finset.filter_insert]
  have hsame : (Finset.range w.length).filter
      (fun i => rpos e r i = true ∧ (w ++ [x])[i]? = some (some true)) =
      (Finset.range w.length).filter (fun i => rpos e r i = true ∧ w[i]? = some (some true)) := by
    apply Finset.filter_congr
    intro i hi
    rw [Finset.mem_range] at hi
    rw [List.getElem?_append_left hi]
  have hlast : (w ++ [x])[w.length]? = some x := by simp
  rw [hlast, hsame]
  by_cases hc : rpos e r w.length = true ∧ x = some true
  · rw [if_pos (by simpa using hc), if_pos hc, Finset.card_insert_of_notMem]
    simp
  · rw [if_neg (by simpa using hc), if_neg hc]; simp

lemma bool_xor_par (a : ℕ) (c : Bool) :
    xor (decide (a % 2 = 1)) c = decide ((a + if c = true then 1 else 0) % 2 = 1) := by
  by_cases h : a % 2 = 1 <;> cases c <;> simp [h] <;> omega

theorem run_M (w : List (Option Bool)) :
    (M e allow rx ry tx ty).run w = {s | Inv e allow rx ry w s} := by
  induction w using List.reverseRecOn with
  | nil =>
    ext s
    simp only [NFA.run, List.foldl_nil, M, Set.mem_setOf_eq, Inv, List.length_nil,
      Nat.zero_le, true_and, pc_nil, Nat.zero_mod, zero_ne_one, decide_false]
    constructor
    · rintro ⟨h0, h1, h2⟩
      refine ⟨by rw [h0]; rfl, fun i hi => absurd hi (Nat.not_lt_zero _), h1, h2⟩
    · rintro ⟨h0, -, h1, h2⟩
      exact ⟨Fin.ext h0, h1, h2⟩
  | append_singleton w x ih =>
    rw [NFA.run_snoc, ih]
    ext s'
    simp only [NFA.step, M, Set.mem_setOf_eq]
    constructor
    · rintro ⟨s, ⟨hl, hpos, hall, hpx, hpy⟩, h, hal, h1, h2, h3, h4⟩
      have hlt : w.length < m := by omega
      have hs : s.2.1.val = w.length := hpos
      refine ⟨by simp; omega, by simp; omega, ?_, ?_, ?_⟩
      · intro i hi
        simp only [List.length_append, List.length_singleton] at hi
        rw [h1]
        by_cases hiw : i < w.length
        · rw [List.getElem_append_left hiw]; exact hall i hiw
        · have : i = w.length := by omega
          subst this
          intro hm
          simp only [List.getElem_append_right (Nat.le_refl _), Nat.sub_self,
            List.getElem_cons_zero]
          have : (⟨w.length, hm⟩ : Fin m) = ⟨s.2.1.val, h⟩ := Fin.ext hs.symm
          rw [this]; exact hal
      · rw [h3, hpx, pc_snoc, bool_xor_par]
        congr 3
        simp only [rpos, dif_pos hlt]
        have : (⟨w.length, hlt⟩ : Fin m) = ⟨s.2.1.val, h⟩ := Fin.ext hs.symm
        rw [this]
        by_cases hx : x = some true <;> simp [hx]
      · rw [h4, hpy, pc_snoc, bool_xor_par]
        congr 3
        simp only [rpos, dif_pos hlt]
        have : (⟨w.length, hlt⟩ : Fin m) = ⟨s.2.1.val, h⟩ := Fin.ext hs.symm
        rw [this]
        by_cases hx : x = some true <;> simp [hx]
    · rintro ⟨hl, hpos, hall, hpx, hpy⟩
      simp only [List.length_append, List.length_singleton] at hl hpos hall
      have hlt : w.length < m := by omega
      refine ⟨(s'.1, ⟨w.length, by omega⟩, decide (pc e rx w % 2 = 1),
          decide (pc e ry w % 2 = 1)), ⟨by omega, rfl, ?_, rfl, rfl⟩, hlt, ?_, rfl, ?_, ?_, ?_⟩
      · intro i hi hm
        have := hall i (by omega) hm
        rwa [List.getElem_append_left hi] at this
      · have := hall w.length (by omega) hlt
        simpa [List.getElem_append_right] using this
      · simp only; omega
      · rw [hpx, pc_snoc, bool_xor_par]
        simp only [rpos, dif_pos hlt]
        by_cases hx : x = some true <;> simp [hx]
      · rw [hpy, pc_snoc, bool_xor_par]
        simp only [rpos, dif_pos hlt]
        by_cases hx : x = some true <;> simp [hx]

/-- the count over positions equals the count over coordinates -/
lemma pc_ofFn (r : ι → Bool) (p : Fin m → Option Bool) :
    pc e r (List.ofFn p) =
      (Finset.univ.filter (fun j => r j = true ∧ (p ∘ e) j = some true)).card := by
  unfold pc
  rw [List.length_ofFn]
  symm
  apply Finset.card_bij (fun j _ => (e j).val)
  · intro j hj
    rw [Finset.mem_filter] at hj
    rw [Finset.mem_filter, Finset.mem_range]
    refine ⟨(e j).2, ?_, ?_⟩
    · simp only [rpos, dif_pos (e j).2, Fin.eta, Equiv.symm_apply_apply]; exact hj.2.1
    · rw [List.getElem?_ofFn]; simp only [Fin.eta, (e j).2, dif_pos]
      exact congrArg some hj.2.2
  · intro j1 _ j2 _ h
    exact e.injective (Fin.ext h)
  · intro i hi
    rw [Finset.mem_filter, Finset.mem_range] at hi
    obtain ⟨him, hr, hp⟩ := hi
    refine ⟨e.symm ⟨i, him⟩, ?_, by simp⟩
    simp only [rpos, dif_pos him] at hr
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, hr, ?_⟩
    rw [List.getElem?_ofFn] at hp
    simp only [dif_pos him, Option.some.injEq] at hp
    simpa using hp

/-- **Language of the generic machine.** -/
theorem acc_M (p : Fin m → Option Bool) :
    ThmB.Acc (M e allow rx ry tx ty) m p ↔
      ∃ b, (∀ j, allow b j ((p ∘ e) j)) ∧
        (∀ π, tx b = some π → par rx (p ∘ e) = π) ∧ (∀ π, ty b = some π → par ry (p ∘ e) = π) := by
  simp only [ThmB.Acc, NFA.AccL, run_M]
  constructor
  · rintro ⟨s, ⟨hl, hpos, hall, hpx, hpy⟩, hfin, htx, hty⟩
    refine ⟨s.1, ?_, ?_, ?_⟩
    · intro j
      have := hall (e j).val (by simp) (e j).2
      simpa using this
    · intro π h
      rw [← htx π h, hpx, pc_ofFn]; rfl
    · intro π h
      rw [← hty π h, hpy, pc_ofFn]; rfl
  · rintro ⟨b, hall, htx, hty⟩
    refine ⟨(b, Fin.last m, par rx (p ∘ e), par ry (p ∘ e)),
      ⟨by simp, by simp, ?_, ?_, ?_⟩, by simp, ?_, ?_⟩
    · intro i hi hm
      have := hall (e.symm ⟨i, hm⟩)
      simpa using this
    · rw [pc_ofFn]; rfl
    · rw [pc_ofFn]; rfl
    · exact htx
    · exact hty

theorem card_St [Fintype B] : Fintype.card (St B m) = Fintype.card B * (m + 1) * 4 := by
  simp [St, Fintype.card_prod]; ring

end Machine

#print axioms Machine.acc_M
