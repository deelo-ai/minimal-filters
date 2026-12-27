import Pfdm.Construction
import Pfdm.Examples
import Mathlib.Data.Fintype.Pi

/-!
# Non-vacuity of `main_reduction` and `main_min_size` on concrete finite NFAs

`Pfdm/Examples.lean` checks that both sides of `core_theorem` (the output-table level) can hold
and can fail. This file does the same for the top-level statements about the literal filter
`theFilter N l` of the Construction, with two concrete NFAs that have **finitely many** states.

* `yes_top` : for the one-state NFA `allNFA` that accepts every word (no conflicts),
  `(theFilter allNFA 2, 21)` is a YES instance of PFDM-DEC; `yes_top_card_eq` : it has a
  deterministic output simulator with exactly `21` states.
* `no_top` : `eqNFA` (states: the words of length `≤ 5` read so far) accepts exactly
  `{u # u : |u| = 2}`. It is 2-reflexive and its conflict graph on `{0,1}^2` is `K₄`, which has no
  proper 3-colouring, so `(theFilter eqNFA 2, 21)` is a NO instance.
* `no_top_min_size` : every deterministic output simulator of `theFilter eqNFA 2` has at least
  `22` states.
* `eqNFA_states_finite`, `eqNFA_filter_finite` : the NFA and the input filter are finite.

So neither the hypotheses (`0 < l`, reflexivity) nor the construction make the main theorem
trivially true or trivially false: both answers occur for finite inputs.

This file was first written by the independent audit of the formalization
(`research/verify_lean.md`, Appendix) and is included here unchanged in substance.
-/

namespace Pfdm.ExamplesTop

open Pfdm

/-- YES side: the one-state NFA accepting every word. -/
def allNFA : NFA Unit := ⟨Set.univ, fun _ _ => Set.univ, Set.univ⟩

theorem allNFA_run (w : List NSym) : allNFA.run allNFA.I w = Set.univ := by
  induction w using List.reverseRecOn with
  | nil => rfl
  | append_singleton w a ih =>
    rw [NFA.run_concat, ih]; ext x; simp [NFA.step, allNFA]

theorem allNFA_acc (w : List NSym) : allNFA.Accepts w :=
  ⟨(), by rw [allNFA_run]; trivial, trivial⟩

theorem allNFA_refl : allNFA.Reflexive 2 := fun _ => allNFA_acc _

/-- **YES instance of `main_reduction`.** -/
theorem yes_top : PFDMDec (theFilter allNFA 2).toSpec (5 * 2 ^ 2 + 1) :=
  (main_reduction (by decide) allNFA allNFA_refl).mpr
    ⟨fun _ => 0, fun _ _ h => absurd (allNFA_acc _) h⟩

/-- On the YES instance the minimum simulator size `21` is attained. -/
theorem yes_top_card_eq :
    ∃ (V' : Type) (_ : Fintype V') (F' : Filter V' (Obs 2) (CF 2)),
      F'.IsDeterministic ∧ Fintype.card V' = 21 ∧ F'.OutputSimulates (theFilter allNFA 2) :=
  (main_min_size.{0} (by decide) allNFA allNFA_refl).2
    ⟨fun _ => 0, fun _ _ h => absurd (allNFA_acc _) h⟩

/-- NO side: a finite NFA whose states are the words of length `≤ 5` read so far;
it accepts exactly `{u # u : |u| = 2}`. Its conflict graph on `{0,1}^2` is `K₄`. -/
abbrev Q5 := {w : List NSym // w.length ≤ 5}

def eqNFA : NFA Q5 where
  I := {q | q.1 = []}
  Δ q a := {q' | q'.1 = q.1 ++ [a]}
  final := {q | ∃ u : Addr 2, q.1 = nword u.1 u.1}

theorem eqNFA_run (w : List NSym) : eqNFA.run eqNFA.I w = {q | q.1 = w} := by
  induction w using List.reverseRecOn with
  | nil => rfl
  | append_singleton w a ih =>
    rw [NFA.run_concat, ih]
    ext q'
    simp only [NFA.step, eqNFA, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨q, rfl, h⟩; exact h
    · intro h
      have hl : w.length ≤ 5 := by
        have := q'.2; rw [h] at this; simp at this; omega
      exact ⟨⟨w, hl⟩, rfl, h⟩

theorem length_nword (u x : Addr 2) : (nword u.1 x.1).length = 5 := by
  simp [nword, nbits, u.2, x.2]

theorem eqNFA_acc_iff (u x : Addr 2) :
    eqNFA.Accepts (nword u.1 x.1) ↔ ∃ y : Addr 2, nword u.1 x.1 = nword y.1 y.1 := by
  simp only [NFA.Accepts, eqNFA_run, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨q, hq, y, hy⟩; exact ⟨y, hq ▸ hy⟩
  · rintro ⟨y, hy⟩
    exact ⟨⟨nword u.1 x.1, by rw [length_nword]⟩, rfl, y, hy⟩

theorem nbits_inj {p q : List Bool} (h : nbits p = nbits q) : p = q :=
  List.map_injective_iff.mpr (fun a b h => by cases h; rfl) h

theorem nword_inj {u x v y : Addr 2} (h : nword u.1 x.1 = nword v.1 y.1) : u = v ∧ x = y := by
  unfold nword at h
  have hlen : (nbits u.1).length = (nbits v.1).length := by simp [nbits, u.2, v.2]
  obtain ⟨h1, h2⟩ := List.append_inj h hlen
  simp only [List.cons.injEq, true_and] at h2
  exact ⟨Subtype.ext (nbits_inj h1), Subtype.ext (nbits_inj h2)⟩

theorem eqNFA_refl : eqNFA.Reflexive 2 := fun u => (eqNFA_acc_iff u u).mpr ⟨u, rfl⟩

/-- The conflict relation of `eqNFA` is `u ≠ x` (the complete graph `K₄`). -/
theorem eqNFA_conflict (u x : Addr 2) : ¬ eqNFA.Accepts (nword u.1 x.1) ↔ u ≠ x := by
  rw [eqNFA_acc_iff]
  constructor
  · rintro h rfl; exact h ⟨u, rfl⟩
  · rintro hne ⟨y, hy⟩
    obtain ⟨rfl, rfl⟩ := nword_inj hy
    exact hne rfl

/-- **NO instance of `main_reduction`.** -/
theorem no_top : ¬ PFDMDec (theFilter eqNFA 2).toSpec (5 * 2 ^ 2 + 1) := by
  rw [main_reduction (by decide) eqNFA eqNFA_refl]
  rintro ⟨χ, hχ⟩
  have hni : ¬ Function.Injective (χ ∘ Examples.addr2) := by
    intro h
    have := Fintype.card_le_of_injective _ h
    simp at this
  apply hni
  intro i j hij
  by_contra hne
  exact hχ _ _ ((eqNFA_conflict _ _).mpr (fun h => hne (Examples.addr2_injective h))) hij

/-- **Every deterministic output simulator of the NO instance has at least `22` states.** -/
theorem no_top_min_size {V' : Type*} [Fintype V'] (F' : Filter V' (Obs 2) (CF 2))
    (hdet : F'.IsDeterministic) (hsim : F'.OutputSimulates (theFilter eqNFA 2)) :
    22 ≤ Fintype.card V' := by
  have h := ((main_min_size (by decide) eqNFA eqNFA_refl).1 V' F' hdet hsim).2
  have hno : ¬ ∃ χ : Addr 2 → Fin 3, ∀ u v, ¬ eqNFA.Accepts (nword u.1 v.1) → χ u ≠ χ v := by
    rw [← main_reduction (by decide) eqNFA eqNFA_refl]; exact no_top
  simpa using h hno

/-! ### Finiteness of the NO instance -/

instance finite_NSym : Finite NSym :=
  Finite.of_injective (β := Option Bool)
    (fun s : NSym => match s with | .bit a => some a | .hash => none)
    (by intro x y h; cases x <;> cases y <;> simp_all)

instance finite_Q5 : Finite Q5 := by
  have : Fintype NSym := Fintype.ofFinite _
  refine Finite.of_injective (fun q : Q5 => fun i : Fin 5 => q.1[i.val]?) ?_
  intro p q h
  apply Subtype.ext
  apply List.ext_getElem?
  intro n
  by_cases hn : n < 5
  · exact congrFun h ⟨n, hn⟩
  · rw [List.getElem?_eq_none (by have := p.2; omega), List.getElem?_eq_none (by have := q.2; omega)]

/-- The NFA `eqNFA` has finitely many states. -/
theorem eqNFA_states_finite : Finite Q5 := inferInstance

/-- The vertex type of `theFilter eqNFA 2` is finite (a finite input filter). -/
theorem eqNFA_filter_finite : Finite {v : FV Q5 // v.Valid 2} := inferInstance

end Pfdm.ExamplesTop
