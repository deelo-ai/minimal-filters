import ThmBSSO

/-!
# Non-vacuity of the hypotheses of `tiling_iff_pfdm`

* `hT_ok` : the threshold hypothesis `P_max + 1 < T` holds for the trie depth `D = 2m + 2`
  (so `log T = O(m)`: all numbers have polynomially many bits).
* `trieNFA` : for every pattern predicate there is an NFA (a trie, of exponential size) whose
  length-`m` language is exactly that predicate. This shows `hN` is satisfiable; it does **not**
  give a polynomial-size automaton (that is Lemma N.2, not formalised).
* `tiling_iff_pfdm_trie` : the hypothesis-free semantic corollary.
-/

namespace NonVacuity

open SubcubeHit TilingN1 ThmB Pfdm EndToEnd

lemma geom3_lt : ∀ n : ℕ, ∑ t ∈ Finset.range n, 3 ^ t < 3 ^ n
  | 0 => by simp
  | n + 1 => by
    rw [Finset.sum_range_succ, pow_succ]
    have := geom3_lt n
    omega

lemma hT_ok (m : ℕ) : Fintype.card (PIdx m) + 1 < Fintype.card (WIdx (2 * m + 2)) := by
  rw [card_PIdx, card_WIdx]
  have h1 := geom3_lt (m + 1)
  have h2 : 2 ^ (2 * m + 2) ≤ ∑ e ∈ Finset.range (2 * m + 2 + 1), 2 ^ e :=
    Finset.single_le_sum (f := fun e => 2 ^ e) (fun _ _ => Nat.zero_le _)
      (Finset.mem_range.2 (by omega))
  have h3 : 3 ^ (m + 1) < 2 ^ (2 * m + 2) := by
    rw [show 2 * m + 2 = 2 * (m + 1) by ring, pow_mul]
    exact Nat.pow_lt_pow_left (by norm_num) (by omega)
  omega

/-- The trie NFA for a predicate `P` on patterns of length `m`. -/
def trieNFA (m : ℕ) (P : (Fin m → Option Bool) → Prop) : NFA (List (Option Bool)) where
  init := {[]}
  δ w x := {w ++ [x]}
  fin := {w | ∃ p : Fin m → Option Bool, List.ofFn p = w ∧ P p}

lemma trie_run (m : ℕ) (P : (Fin m → Option Bool) → Prop) :
    ∀ w, (trieNFA m P).run w = {w} := by
  intro w
  induction w using List.reverseRecOn with
  | nil => rfl
  | append_singleton w x ih =>
    rw [NFA.run_snoc, ih]
    ext q
    show (∃ q0 ∈ ({w} : Set (List (Option Bool))), q ∈ (trieNFA m P).δ q0 x) ↔ q ∈ ({w ++ [x]} : Set _)
    simp [trieNFA]

lemma trie_acc (m : ℕ) (P : (Fin m → Option Bool) → Prop) (p : Fin m → Option Bool) :
    ThmB.Acc (trieNFA m P) m p ↔ P p := by
  simp only [ThmB.Acc, NFA.AccL, trie_run, Set.mem_singleton_iff, exists_eq_left]
  constructor
  · rintro ⟨p', hp', hP⟩
    rw [List.ofFn_injective hp'] at hP; exact hP
  · intro h; exact ⟨p, rfl, h⟩

/-- **Hypothesis-free semantic corollary** (with an exponential-size trie automaton). -/
theorem tiling_iff_pfdm_trie (I : Inst) :
    let m := Fintype.card (Coord (AB I) (Jb I))
    let e := Fintype.equivFin (Coord (AB I) (Jb I))
    let N := trieNFA m (fun p => p ∘ e ∈ family I)
    Tiling I ↔
      PFDMDec (FB N m (2 * m + 2)).toSpec
        (budget I * Fintype.card (WIdx (2 * m + 2)) + Fintype.card (PIdx m) + 2) := by
  intro m e N
  exact tiling_iff_pfdm I N e (fun p => trie_acc m _ p) (2 * m + 2) (hT_ok m)

/-- A concrete instance: the `1 × 1` grid with one tile is tileable, so the reduction's
threshold is met (sanity check that `Inst` and `Tiling` are inhabited as intended). -/
def tiny : Inst where
  n := 0
  d := 1
  β := 0
  Rh _ _ := True
  Rv _ _ := True
  t0 := 0
  code _ _ := true
  code_inj := fun a b _ => Subsingleton.elim a b

theorem tiny_tiling : Tiling tiny :=
  ⟨fun _ _ => (0 : Fin 1), rfl, fun _ _ _ => trivial, fun _ _ _ => trivial⟩

/-- An untileable instance: two tiles, the origin must be tile `0`, and no horizontal pair is
allowed, on the `2 × 2` grid. -/
def bad : Inst where
  n := 1
  d := 2
  β := 0
  Rh _ _ := False
  Rv _ _ := True
  t0 := 0
  code t _ := decide (t = 1)
  code_inj := by decide

theorem bad_not_tiling : ¬ Tiling bad := by
  rintro ⟨τ, -, hh, -⟩
  exact hh ⟨0, by decide⟩ ⟨0, by decide⟩ (by decide)

end NonVacuity

#print axioms NonVacuity.hT_ok
#print axioms NonVacuity.tiling_iff_pfdm_trie
#print axioms NonVacuity.tiny_tiling
#print axioms NonVacuity.bad_not_tiling
