import Mathlib

/-!
# Probing in reversible deterministic filters (track robot, deepening pass)

A *reversible deterministic automaton* over an alphabet with an involution `inv`
(directional beams: `inv λ = λ̄`; undirected beams: `inv λ = λ`) is a partial
transition function `δ` with `δ s a = some t → δ t (inv a) = some s`.

Main results (all machine-checked, no `sorry`):
* `run_back`      : walking a defined path backwards returns to its start;
* `run_cancel`    : Lemma 9 (free cancellation does not change a defined run);
* `refute_iff`    : Claim A of README.md (Theorem R(b)): a string whose information state
                    misses colour `c` exists iff for some hypothesis `i` and some `u ∈ L(x i)`
                    every hypothesis `j` with `L(x i) ⊆ L(x j)` ends outside colour `c`.
* `refute_imp_char_general` : the (⇒) half holds for arbitrary (non-reversible)
                    deterministic automata as well.
-/

namespace RevProbe

structure RevAut (σ α : Type*) where
  inv : α → α
  inv_inv : ∀ a, inv (inv a) = a
  δ : σ → α → Option σ
  rev : ∀ s a t, δ s a = some t → δ t (inv a) = some s

variable {σ α : Type*} (A : RevAut σ α)

/-- run of a word from a state (partial) -/
def run : σ → List α → Option σ
  | s, [] => some s
  | s, a :: w => (A.δ s a).bind (fun t => run t w)

@[simp] lemma run_nil (s : σ) : run A s [] = some s := rfl
@[simp] lemma run_cons (s : σ) (a : α) (w : List α) :
    run A s (a :: w) = (A.δ s a).bind (fun t => run A t w) := rfl

lemma run_append (s : σ) (u v : List α) :
    run A s (u ++ v) = (run A s u).bind (fun t => run A t v) := by
  induction u generalizing s with
  | nil => simp
  | cons a u ih =>
    simp only [List.cons_append, run_cons]
    cases h : A.δ s a with
    | none => simp
    | some t => simp [ih]

/-- the backward walk -/
def back (w : List α) : List α := (w.map A.inv).reverse

lemma back_cons (a : α) (w : List α) : back A (a :: w) = back A w ++ [A.inv a] := by
  simp [back]

lemma run_back {s t : σ} {w : List α} (h : run A s w = some t) :
    run A t (back A w) = some s := by
  induction w generalizing s with
  | nil => simpa [back] using h.symm
  | cons a w ih =>
    simp only [run_cons] at h
    cases hs : A.δ s a with
    | none => simp [hs] at h
    | some s1 =>
      rw [hs] at h
      simp only [Option.bind_some] at h
      rw [back_cons, run_append, ih h]
      simp [A.rev s a s1 hs]

/-- a probe `w ++ back w` returns to its start when defined -/
lemma run_probe {s t : σ} {w : List α} (h : run A s w = some t) :
    run A s (w ++ back A w) = some s := by
  rw [run_append, h]; simpa using run_back A h

/-- a probe either kills the run or returns to the start -/
lemma run_probe_cases (s : σ) (w : List α) :
    run A s (w ++ back A w) = none ∨ run A s (w ++ back A w) = some s := by
  cases h : run A s w with
  | none => left; rw [run_append, h]; rfl
  | some t => right; exact run_probe A h

lemma run_none_append {s : σ} {u : List α} (h : run A s u = none) (v : List α) :
    run A s (u ++ v) = none := by
  rw [run_append, h]; rfl

/-- Lemma 9: cancelling a factor `a (inv a)` does not change a defined run. -/
lemma run_cancel {s t : σ} (u v : List α) (a : α)
    (h : run A s (u ++ a :: A.inv a :: v) = some t) : run A s (u ++ v) = some t := by
  rw [run_append] at h ⊢
  cases hu : run A s u with
  | none => simp [hu] at h
  | some r =>
    rw [hu] at h
    simp only [Option.bind_some, run_cons] at h
    cases ha : A.δ r a with
    | none => simp [ha] at h
    | some r1 =>
      rw [ha] at h
      simp only [Option.bind_some] at h
      rw [A.rev r a r1 ha] at h
      simpa using h

/-- the concatenation of probes for a list of words -/
def probes (l : List (List α)) : List α := l.flatMap (fun w => w ++ back A w)

lemma probes_cases (s : σ) (l : List (List α)) :
    run A s (probes A l) = none ∨ run A s (probes A l) = some s := by
  induction l with
  | nil => right; rfl
  | cons w l ih =>
    simp only [probes, List.flatMap_cons] at ih ⊢
    rw [run_append]
    rcases run_probe_cases A s w with h | h
    · left; rw [h]; rfl
    · rw [h]; simpa using ih

lemma probes_all_defined (s : σ) (l : List (List α))
    (h : ∀ w ∈ l, (run A s w).isSome) : run A s (probes A l) = some s := by
  induction l with
  | nil => rfl
  | cons w l ih =>
    simp only [probes, List.flatMap_cons] at ih ⊢
    rw [run_append]
    obtain ⟨t, ht⟩ := Option.isSome_iff_exists.mp (h w (by simp))
    rw [run_probe A ht]
    simpa using ih (fun w' hw' => h w' (by simp [hw']))

lemma probes_kill (s : σ) (l : List (List α)) (w : List α) (hw : w ∈ l)
    (hn : run A s w = none) : run A s (probes A l) = none := by
  induction l with
  | nil => simp at hw
  | cons w' l ih =>
    simp only [probes, List.flatMap_cons] at ih ⊢
    rw [run_append]
    rcases List.mem_cons.mp hw with rfl | hw'
    · rw [run_none_append A hn]; rfl
    · rcases run_probe_cases A s w' with h | h
      · rw [h]; rfl
      · rw [h]; simpa using ih hw'

section Refute
variable {ι κ : Type*} [Fintype ι] (x : ι → σ) (col : σ → Set κ) (c : κ)

/-- `w` refutes the constant answer `c`: the information state after `w` is nonempty and
no vertex in it admits `c` (union semantics). -/
def Refutes (w : List α) : Prop :=
  (∃ i, (run A (x i) w).isSome) ∧ ∀ i t, run A (x i) w = some t → c ∉ col t

/-- `L(x i) ⊆ L(x j)` -/
def Sup (i j : ι) : Prop := ∀ v, (run A (x i) v).isSome → (run A (x j) v).isSome

/-- Claim A (characterisation behind Theorem R(b)). -/
theorem refute_iff :
    (∃ w, Refutes A x col c w) ↔
      ∃ i u t, run A (x i) u = some t ∧
        ∀ j, Sup A x i j → ∀ t', run A (x j) u = some t' → c ∉ col t' := by
  classical
  constructor
  · rintro ⟨w, ⟨i, hi⟩, hall⟩
    obtain ⟨t, ht⟩ := Option.isSome_iff_exists.mp hi
    exact ⟨i, w, t, ht, fun j _ t' ht' => hall j t' ht'⟩
  · rintro ⟨i, u, t, ht, hsup⟩
    -- a killing word for every hypothesis outside Sup(i)
    have hkill : ∀ j, ¬ Sup A x i j → ∃ v, (run A (x i) v).isSome ∧ run A (x j) v = none := by
      intro j hj
      simp only [Sup, not_forall] at hj
      obtain ⟨v, hv1, hv2⟩ := hj
      exact ⟨v, hv1, by simpa using hv2⟩
    let kw : ι → List α := fun j =>
      if h : Sup A x i j then [] else Classical.choose (hkill j h)
    let l : List (List α) := (Finset.univ.toList).map kw
    have hli : ∀ w ∈ l, (run A (x i) w).isSome := by
      intro w hw
      simp only [l, List.mem_map] at hw
      obtain ⟨j, _, rfl⟩ := hw
      by_cases hj : Sup A x i j
      · simp [kw, hj]
      · simp only [kw, hj, dite_false]; exact (Classical.choose_spec (hkill j hj)).1
    refine ⟨probes A l ++ u, ⟨i, ?_⟩, ?_⟩
    · rw [run_append, probes_all_defined A _ l hli]; simp [ht]
    · intro j t' hj
      by_cases hs : Sup A x i j
      · have hlj : ∀ w ∈ l, (run A (x j) w).isSome := fun w hw => hs w (hli w hw)
        rw [run_append, probes_all_defined A _ l hlj] at hj
        exact hsup j hs t' (by simpa using hj)
      · have hmem : kw j ∈ l := by
          simp only [l, List.mem_map]; exact ⟨j, by simp, rfl⟩
        have hn : run A (x j) (kw j) = none := by
          simp only [kw, hs, dite_false]; exact (Classical.choose_spec (hkill j hs)).2
        rw [run_append, probes_kill A _ l _ hmem hn] at hj
        simp at hj

end Refute

/-! The (⇒) half needs no reversibility. -/
section General
variable {ι κ : Type*} (δ : σ → α → Option σ)

def runG : σ → List α → Option σ
  | s, [] => some s
  | s, a :: w => (δ s a).bind (fun t => runG t w)

theorem refute_imp_char_general (x : ι → σ) (col : σ → Set κ) (c : κ) (w : List α)
    (hne : ∃ i, (runG δ (x i) w).isSome)
    (hall : ∀ i t, runG δ (x i) w = some t → c ∉ col t) :
    ∃ i u t, runG δ (x i) u = some t ∧
      ∀ j, (∀ v, (runG δ (x i) v).isSome → (runG δ (x j) v).isSome) →
        ∀ t', runG δ (x j) u = some t' → c ∉ col t' := by
  obtain ⟨i, hi⟩ := hne
  obtain ⟨t, ht⟩ := Option.isSome_iff_exists.mp hi
  exact ⟨i, w, t, ht, fun j _ t' ht' => hall j t' ht'⟩
end General

end RevProbe

#print axioms RevProbe.refute_iff
#print axioms RevProbe.run_cancel
#print axioms RevProbe.run_back
#print axioms RevProbe.refute_imp_char_general
example : (1:ℕ) + 1 = 2 := rfl
