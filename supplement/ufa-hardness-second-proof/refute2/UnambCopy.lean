import Mathlib.Data.Set.Basic

/-!
# Lemma U.0 (sso-hard README.md, Sec. U), in a slightly more general form

An NFA (no acceptance yet) is given by a set of initial vertices and a successor relation.
Words are stored *reversed* (head = last letter) and runs are stored reversed
(head = last vertex), which makes the induction on the last letter structural.

* `run_unique_of_locInj` : if the automaton is locally injective on reached sets, then for every word
  and every end vertex there is at most one run.  (No assumption on the number of initial vertices:
  the sso-hard proof assumes `|V_0| = 1`, which is not needed.)
* `unambiguous_of_spine` : if moreover every reached set meets `P` in at most one vertex, then the
  NFA with any final set `Fin ⊆ P` has at most one accepting run per word.
-/

namespace UnambLemma

variable {V Y : Type*}

structure NFA (V Y : Type*) where
  init : Set V
  step : V → Y → Set V

variable (A : NFA V Y)

/-- reached set of a reversed word -/
def reach : List Y → Set V
  | [] => A.init
  | (y :: s) => {w | ∃ v ∈ reach s, w ∈ A.step v y}

/-- `IsRun s p`: `p` (reversed) is a run on the reversed word `s`. -/
def IsRun : List Y → List V → Prop
  | [], [v] => v ∈ A.init
  | (y :: s), (w :: v :: p) => w ∈ A.step v y ∧ IsRun s (v :: p)
  | _, _ => False

lemma isRun_head_mem : ∀ (s : List Y) (w : V) (p : List V), IsRun A s (w :: p) → w ∈ reach A s
  | [], w, [], h => h
  | [], _, (_ :: _), h => by simp [IsRun] at h
  | (_ :: _), _, [], h => by simp [IsRun] at h
  | (y :: s), w, (v :: p), h => by
      rcases h with ⟨hw, hr⟩
      exact ⟨v, isRun_head_mem s v p hr, hw⟩

/-- local injectivity on reached sets -/
def LocInj : Prop :=
  ∀ (s : List Y) (y : Y) (w v₁ v₂ : V), v₁ ∈ reach A s → v₂ ∈ reach A s →
    w ∈ A.step v₁ y → w ∈ A.step v₂ y → v₁ = v₂

theorem run_unique_of_locInj (h : LocInj A) :
    ∀ (s : List Y) (w : V) (p₁ p₂ : List V), IsRun A s (w :: p₁) → IsRun A s (w :: p₂) → p₁ = p₂
  | [], w, [], [], _, _ => rfl
  | [], _, (_ :: _), _, h1, _ => by simp [IsRun] at h1
  | [], _, _, (_ :: _), _, h2 => by simp [IsRun] at h2
  | (_ :: _), _, [], _, h1, _ => by simp [IsRun] at h1
  | (_ :: _), _, _, [], _, h2 => by simp [IsRun] at h2
  | (y :: s), w, (v₁ :: p₁), (v₂ :: p₂), h1, h2 => by
      rcases h1 with ⟨hw1, hr1⟩
      rcases h2 with ⟨hw2, hr2⟩
      have hv : v₁ = v₂ :=
        h s y w v₁ v₂ (isRun_head_mem A s v₁ p₁ hr1) (isRun_head_mem A s v₂ p₂ hr2) hw1 hw2
      subst hv
      have := run_unique_of_locInj h s v₁ p₁ p₂ hr1 hr2
      rw [this]

/-- spine exactness (the "at most one" half) -/
def SpineAtMostOne (P : Set V) : Prop :=
  ∀ (s : List Y) (u₁ u₂ : V), u₁ ∈ reach A s → u₂ ∈ reach A s → u₁ ∈ P → u₂ ∈ P → u₁ = u₂

/-- Lemma U.0: the NFA with final set `Fin ⊆ P` is unambiguous. -/
theorem unambiguous_of_spine (P Fin : Set V) (hFin : Fin ⊆ P) (hli : LocInj A)
    (hsp : SpineAtMostOne A P) :
    ∀ (s : List Y) (r₁ r₂ : List V), IsRun A s r₁ → IsRun A s r₂ →
      (∀ w, r₁.head? = some w → w ∈ Fin) → (∀ w, r₂.head? = some w → w ∈ Fin) → r₁ = r₂ := by
  intro s r₁ r₂ h1 h2 f1 f2
  match r₁, r₂, h1, h2 with
  | [], _, h1, _ => cases s <;> simp [IsRun] at h1
  | _, [], _, h2 => cases s <;> simp [IsRun] at h2
  | (w₁ :: p₁), (w₂ :: p₂), h1, h2 =>
    have hw : w₁ = w₂ :=
      hsp s w₁ w₂ (isRun_head_mem A s w₁ p₁ h1) (isRun_head_mem A s w₂ p₂ h2)
        (hFin (f1 w₁ rfl)) (hFin (f2 w₂ rfl))
    subst hw
    rw [run_unique_of_locInj A hli s w₁ p₁ p₂ h1 h2]

end UnambLemma

#print axioms UnambLemma.unambiguous_of_spine
#print axioms UnambLemma.run_unique_of_locInj

-- refute2 sanity: hypotheses are satisfiable (non-vacuous) on a 2-vertex example with two initial vertices
namespace UnambLemma
def ex : NFA Bool Unit := ⟨Set.univ, fun v _ => {w | w = v}⟩
example : LocInj ex := by
  intro s y w v1 v2 _ _ h1 h2
  simp [ex] at h1 h2; rw [← h1, ← h2]
end UnambLemma
