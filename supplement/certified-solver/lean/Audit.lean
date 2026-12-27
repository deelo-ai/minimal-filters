import Mathlib

/-!
# Soundness of LazyMin lower-bound certificates (track `algo`, deepening round)

Union-semantics filter `F`, complete single-output DFA `M`.  We prove:
* `separation`      : incompatible info states are visited by different states of any simulator;
* `clique_bound`    : a family of `m` pairwise incompatible reachable info states forces `m ≤ |Q|`;
* `chromatic_bound` : the certified incompatibility graph is `|Q|`-colourable (Lemma 9);
* `RM_*`            : the canonical relation of a simulator satisfies every clause group of
                      `P_k(X)` (initial, closure, colour, coverage, incompatibility) — Lemma 3;
* `progress`        : any relation satisfying the clauses of `P_k(X)` forces admissible outputs on
                      every string whose prefixes stay in `X` (Lemma 4), and
* `model_complete`  : hence, for `X ⊇ I(F)`, every model is a simulator.
-/

namespace LazyCert

variable {V Y C : Type*}

structure Filt (V Y C : Type*) where
  step : V → Y → Set V
  init : Set V
  col  : V → Set C

variable (F : Filt V Y C)

def post (S : Set V) (a : Y) : Set V := {w | ∃ v ∈ S, w ∈ F.step v a}
def postw (S : Set V) (w : List Y) : Set V := w.foldl (post F) S
def reach (s : List Y) : Set V := postw F F.init s
def Cs (S : Set V) : Set C := {o | ∃ v ∈ S, o ∈ F.col v}

def Incompatible (S S' : Set V) : Prop :=
  ∃ w : List Y, (postw F S w).Nonempty ∧ (postw F S' w).Nonempty ∧
    Disjoint (Cs F (postw F S w)) (Cs F (postw F S' w))

structure CsDFA (Q Y C : Type*) where
  δ : Q → Y → Q
  q0 : Q
  out : Q → C

def run {Q : Type*} (M : CsDFA Q Y C) (q : Q) (w : List Y) : Q := w.foldl M.δ q

def Simulates {Q : Type*} (M : CsDFA Q Y C) : Prop :=
  ∀ s : List Y, (reach F s).Nonempty → M.out (run M M.q0 s) ∈ Cs F (reach F s)

lemma reach_append (s w : List Y) : reach F (s ++ w) = postw F (reach F s) w := by
  simp [reach, postw, List.foldl_append]

lemma reach_concat (s : List Y) (a : Y) : reach F (s ++ [a]) = post F (reach F s) a := by
  simp [reach, postw, List.foldl_append]

lemma run_append {Q : Type*} (M : CsDFA Q Y C) (q : Q) (s w : List Y) :
    run M q (s ++ w) = run M (run M q s) w := by
  simp [run, List.foldl_append]

lemma post_empty (a : Y) : post F (∅ : Set V) a = ∅ := by
  ext w; simp [post]

lemma postw_empty (w : List Y) : postw F (∅ : Set V) w = ∅ := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    simp only [postw, List.foldl_cons] at *
    rw [post_empty]; exact ih

theorem separation {Q : Type*} (M : CsDFA Q Y C) (hM : Simulates F M) (s s' : List Y)
    (h : Incompatible F (reach F s) (reach F s')) : run M M.q0 s ≠ run M M.q0 s' := by
  intro heq
  obtain ⟨w, h1, h2, hd⟩ := h
  have a1 := hM (s ++ w) (by rw [reach_append]; exact h1)
  have a2 := hM (s' ++ w) (by rw [reach_append]; exact h2)
  rw [reach_append, run_append] at a1 a2
  rw [heq] at a1
  exact Set.disjoint_left.mp hd a1 a2

theorem clique_bound {Q : Type*} [Fintype Q] (M : CsDFA Q Y C) (hM : Simulates F M) {m : ℕ}
    (acc : Fin m → List Y)
    (hinc : ∀ i j, i ≠ j → Incompatible F (reach F (acc i)) (reach F (acc j))) :
    m ≤ Fintype.card Q := by
  have hinj : Function.Injective (fun i => run M M.q0 (acc i)) := by
    intro i j hij
    by_contra hne
    exact separation F M hM _ _ (hinc i j hne) hij
  simpa using Fintype.card_le_of_injective _ hinj

theorem chromatic_bound {Q : Type*} [Fintype Q] (M : CsDFA Q Y C) (hM : Simulates F M)
    {ι : Type*} (G : SimpleGraph ι) (acc : ι → List Y)
    (hinc : ∀ i j, G.Adj i j → Incompatible F (reach F (acc i)) (reach F (acc j))) :
    G.Colorable (Fintype.card Q) :=
  (SimpleGraph.Coloring.mk (fun i => run M M.q0 (acc i))
    (fun {i j} h => separation F M hM _ _ (hinc i j h))).colorable

/-- The canonical relation `R_M` of Lemma 2. -/
def RM {Q : Type*} (M : CsDFA Q Y C) (S : Set V) (q : Q) : Prop :=
  ∃ s, (reach F s).Nonempty ∧ reach F s = S ∧ run M M.q0 s = q

theorem RM_init {Q : Type*} (M : CsDFA Q Y C) (hne : F.init.Nonempty) : RM F M F.init M.q0 :=
  ⟨[], by simpa [reach, postw] using hne, by simp [reach, postw], by simp [run]⟩

theorem RM_closed {Q : Type*} (M : CsDFA Q Y C) {S : Set V} {q : Q} (a : Y)
    (h : RM F M S q) (hne : (post F S a).Nonempty) : RM F M (post F S a) (M.δ q a) := by
  obtain ⟨s, -, rfl, rfl⟩ := h
  refine ⟨s ++ [a], ?_, ?_, ?_⟩
  · rw [reach_concat]; exact hne
  · rw [reach_concat]
  · simp [run, List.foldl_append]

theorem RM_colour {Q : Type*} (M : CsDFA Q Y C) (hM : Simulates F M) {S : Set V} {q : Q}
    (h : RM F M S q) : M.out q ∈ Cs F S := by
  obtain ⟨s, hne, rfl, rfl⟩ := h
  exact hM s hne

theorem RM_cover {Q : Type*} (M : CsDFA Q Y C) (s : List Y) (hne : (reach F s).Nonempty) :
    ∃ q, RM F M (reach F s) q := ⟨_, s, hne, rfl, rfl⟩

theorem RM_incompat {Q : Type*} (M : CsDFA Q Y C) (hM : Simulates F M) {S S' : Set V} {q : Q}
    (h : RM F M S q) (h' : RM F M S' q) : ¬ Incompatible F S S' := by
  obtain ⟨s, -, rfl, hs⟩ := h
  obtain ⟨s', -, rfl, hs'⟩ := h'
  intro hi
  exact separation F M hM s s' hi (hs.trans hs'.symm)

/-- Lemma 4 (progress): a relation satisfying the initial, closure (on `X`-internal edges) and
colour clauses forces an admissible output on every string all of whose prefixes stay in `X`. -/
theorem progress {Q : Type*} (M : CsDFA Q Y C) (X : Set (Set V)) (r : Set V → Q → Prop)
    (hinit : r F.init M.q0)
    (hclos : ∀ S q a, S ∈ X → post F S a ∈ X → r S q → r (post F S a) (M.δ q a))
    (hcol : ∀ S q, S ∈ X → r S q → M.out q ∈ Cs F S) :
    ∀ s : List Y, (∀ p, p <+: s → reach F p ∈ X) →
      M.out (run M M.q0 s) ∈ Cs F (reach F s) := by
  have aux : ∀ s : List Y, (∀ p, p <+: s → reach F p ∈ X) → r (reach F s) (run M M.q0 s) := by
    intro s
    induction s using List.reverseRecOn with
    | nil => intro _; simpa [reach, postw, run] using hinit
    | append_singleton t a ih =>
      intro hp
      have ht : ∀ p, p <+: t → reach F p ∈ X :=
        fun p hpt => hp p (hpt.trans (List.prefix_append t [a]))
      have h1 := ih ht
      have hX1 : reach F t ∈ X := ht t (List.prefix_refl t)
      have hX2 : reach F (t ++ [a]) ∈ X := hp _ (List.prefix_refl _)
      rw [reach_concat] at hX2 ⊢
      have : run M M.q0 (t ++ [a]) = M.δ (run M M.q0 t) a := by simp [run, List.foldl_append]
      rw [this]
      exact hclos _ _ a hX1 hX2 h1
  intro s hp
  exact hcol _ _ (hp s (List.prefix_refl s)) (aux s hp)

/-- With `X` containing every nonempty reachable info state, every model is a simulator. -/
theorem model_complete {Q : Type*} (M : CsDFA Q Y C) (X : Set (Set V)) (r : Set V → Q → Prop)
    (hX : ∀ s, (reach F s).Nonempty → reach F s ∈ X)
    (hinit : r F.init M.q0)
    (hclos : ∀ S q a, S ∈ X → post F S a ∈ X → r S q → r (post F S a) (M.δ q a))
    (hcol : ∀ S q, S ∈ X → r S q → M.out q ∈ Cs F S) : Simulates F M := by
  intro s hne
  apply progress F M X r hinit hclos hcol s
  intro p hp
  apply hX
  obtain ⟨w, rfl⟩ := hp
  by_contra hemp
  rw [Set.not_nonempty_iff_eq_empty] at hemp
  rw [reach_append, hemp, postw_empty] at hne
  exact Set.not_nonempty_empty hne

end LazyCert
#print axioms LazyCert.separation
#print axioms LazyCert.clique_bound
#print axioms LazyCert.chromatic_bound
#print axioms LazyCert.RM_closed
#print axioms LazyCert.RM_incompat
#print axioms LazyCert.progress
#print axioms LazyCert.model_complete
