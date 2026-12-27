import Pfdm.Filter
import Mathlib.Data.Fintype.Powerset

/-!
# Determinization: the subset construction (Lemma "determinization" of the note)

For a filter `F` with `V₀ ≠ ∅`, the subset construction `Det(F)` (here `Filter.det`) has as
states the non-empty sets of vertices of `F`, the initial state `V₀`, the transition
`S --y--> post(S, y)` whenever `post(S, y) ≠ ∅`, and the output `c_Det(S) = ⋃_{v ∈ S} c(v)`.

* `Filter.det_run` : the run of `s` in `Det(F)` ends in `V_F(s)` if this set is non-empty
  and crashes otherwise;
* `Filter.det_toSpec` : `Det(F)` has the same interaction language and the same outputs
  as `F`;
* `Filter.outputSimulates_det_iff` : a filter output simulates `Det(F)` iff it output
  simulates `F`;
* `Filter.detChoice` : choosing one colour per state of `Det(F)` gives a deterministic
  filter with `2^|V| - 1` states that output simulates `F` (`Filter.pfdmDec_det`);
* `Filter.pfdmDec_of_two_pow_le` : hence `(F, k)` is a YES instance of PFDM-DEC whenever
  `k ≥ max(1, 2^|V| - 1)` (step 1 of the NEXP algorithm, Theorem "upper bound").

The state set of `Det(F)` is the set of *all* non-empty subsets of `V`, a superset of the
reachable ones `V_F(s)`, `s ∈ L_I(F)`, used in the note; the unreachable states do not affect
the interaction language or the outputs.
-/

namespace Pfdm

variable {V : Type} {Y C : Type*}

namespace DetFilter

variable {Q : Type*}

theorem run_congr {D₁ D₂ : DetFilter Q Y C} (h : D₁.δ = D₂.δ) (q : Q) (s : List Y) :
    D₁.run q s = D₂.run q s := by
  induction s generalizing q with
  | nil => rfl
  | cons y s ih => simp only [run_cons, h, ih]

/-- **Recolouring.** Shrinking the outputs of a deterministic simulator (keeping its initial
state and transitions) preserves simulation. -/
theorem simulates_of_recolor {D D' : DetFilter Q Y C} (hinit : D'.init = D.init)
    (hδ : D'.δ = D.δ) (hc : ∀ q, D'.c q ⊆ D.c q) {S : Spec Y C}
    (h : D.toFilter.Simulates S) : D'.toFilter.Simulates S := by
  rw [toFilter_simulates_iff] at h ⊢
  intro s hs
  obtain ⟨q, hq, hcq⟩ := h s hs
  exact ⟨q, by rw [hinit, run_congr hδ]; exact hq, (hc q).trans hcq⟩

end DetFilter

namespace Filter

variable (F : Filter V Y C)

/-- Every filter output simulates itself. -/
theorem simulates_toSpec_self {V'' : Type*} (G : Filter V'' Y C) : G.Simulates G.toSpec :=
  ⟨subset_rfl, fun _ _ => subset_rfl⟩

open Classical in
/-- The subset construction `Det(F)`. -/
noncomputable def det (h0 : F.V0.Nonempty) : DetFilter {S : Set V // S.Nonempty} Y C where
  init := ⟨F.V0, h0⟩
  δ S y := if h : (F.post S.1 y).Nonempty then some ⟨F.post S.1 y, h⟩ else none
  c S := {o | ∃ v ∈ S.1, o ∈ F.c v}
  c_nonempty S := by
    obtain ⟨v, hv⟩ := S.2
    obtain ⟨o, ho⟩ := F.c_nonempty v
    exact ⟨o, v, hv, ho⟩

theorem post_empty (y : Y) : F.post ∅ y = ∅ := by
  ext w
  simp [post]

/-- The run of `s` in `Det(F)` ends in the state `S` iff `S = V_F(s)`. -/
theorem det_run (h0 : F.V0.Nonempty) (s : List Y) (S : {S : Set V // S.Nonempty}) :
    (F.det h0).run (F.det h0).init s = some S ↔ S.1 = F.reach s := by
  induction s using List.reverseRecOn generalizing S with
  | nil =>
    simp only [DetFilter.run_nil, Option.some.injEq, reach_nil]
    constructor
    · rintro rfl
      rfl
    · intro h
      exact (Subtype.ext h).symm
  | append_singleton s y ih =>
    rw [DetFilter.run_append, reach_concat]
    cases hr : (F.det h0).run (F.det h0).init s with
    | none =>
      have hempty : F.reach s = ∅ := by
        by_contra hne
        obtain ⟨v, hv⟩ := Set.ne_empty_iff_nonempty.mp hne
        have h1 := (ih ⟨F.reach s, ⟨v, hv⟩⟩).mpr rfl
        rw [hr] at h1
        exact absurd h1 (by simp)
      rw [hempty, post_empty]
      simp only [Option.bind_none]
      constructor
      · intro h
        exact absurd h (by simp)
      · intro h
        obtain ⟨w, hw⟩ := S.2
        rw [h] at hw
        exact absurd hw (Set.notMem_empty w)
    | some T =>
      have hT : T.1 = F.reach s := (ih T).mp hr
      simp only [Option.bind_some, DetFilter.run_cons, DetFilter.run_nil]
      rw [← hT]
      by_cases hne : (F.post T.1 y).Nonempty
      · have hδ : (F.det h0).δ T y = some ⟨F.post T.1 y, hne⟩ := by
          simp only [det, hne, dite_true]
        rw [hδ]
        simp only [Option.bind_some, Option.some.injEq]
        constructor
        · rintro rfl
          rfl
        · intro h
          exact (Subtype.ext h).symm
      · have hδ : (F.det h0).δ T y = none := by
          simp only [det, hne, dite_false]
        rw [hδ]
        simp only [Option.bind_none]
        constructor
        · intro h
          exact absurd h (by simp)
        · intro h
          exact absurd (h ▸ S.2) hne

theorem det_toFilter_reach (h0 : F.V0.Nonempty) (s : List Y) :
    (F.det h0).toFilter.reach s = {S | S.1 = F.reach s} := by
  rw [DetFilter.toFilter_reach]
  ext S
  exact F.det_run h0 s S

/-- **Lemma "determinization".** `Det(F)` has the same interaction language and the same
outputs as `F`. -/
theorem det_toSpec (h0 : F.V0.Nonempty) : (F.det h0).toFilter.toSpec = F.toSpec := by
  apply Spec.ext'
  · ext s
    change ((F.det h0).toFilter.reach s).Nonempty ↔ (F.reach s).Nonempty
    rw [det_toFilter_reach]
    constructor
    · rintro ⟨S, hS⟩
      have hS' : S.1 = F.reach s := hS
      rw [← hS']
      exact S.2
    · intro h
      exact ⟨⟨_, h⟩, rfl⟩
  · funext s
    ext o
    change (∃ S ∈ (F.det h0).toFilter.reach s, o ∈ (F.det h0).c S) ↔
      ∃ v ∈ F.reach s, o ∈ F.c v
    rw [det_toFilter_reach]
    constructor
    · rintro ⟨S, hS, v, hv, ho⟩
      have hS' : S.1 = F.reach s := hS
      exact ⟨v, hS' ▸ hv, ho⟩
    · rintro ⟨v, hv, ho⟩
      exact ⟨⟨F.reach s, ⟨v, hv⟩⟩, rfl, v, hv, ho⟩

/-- A filter output simulates `Det(F)` iff it output simulates `F`. -/
theorem outputSimulates_det_iff (h0 : F.V0.Nonempty) {V'' : Type*} {F' : Filter V'' Y C} :
    F'.OutputSimulates (F.det h0).toFilter ↔ F'.OutputSimulates F := by
  rw [outputSimulates_iff_simulates_toSpec, outputSimulates_iff_simulates_toSpec, det_toSpec]

/-- `Det(F)` with one colour chosen per state. -/
noncomputable def detChoice (h0 : F.V0.Nonempty) : DetFilter {S : Set V // S.Nonempty} Y C where
  init := (F.det h0).init
  δ := (F.det h0).δ
  c S := {((F.det h0).c_nonempty S).some}
  c_nonempty _ := Set.singleton_nonempty _

theorem detChoice_outputSimulates (h0 : F.V0.Nonempty) :
    (F.detChoice h0).toFilter.OutputSimulates F := by
  rw [outputSimulates_iff_simulates_toSpec]
  refine DetFilter.simulates_of_recolor (D := F.det h0) (D' := F.detChoice h0) rfl rfl ?_ ?_
  · intro S o ho
    rw [Set.mem_singleton_iff.mp ho]
    exact ((F.det h0).c_nonempty S).some_mem
  · rw [← det_toSpec F h0]
    exact simulates_toSpec_self _

theorem card_nonempty_set [Fintype V] [Fintype {S : Set V // S.Nonempty}] :
    Fintype.card {S : Set V // S.Nonempty} = 2 ^ Fintype.card V - 1 := by
  classical
  rw [← Fintype.card_set]
  have h1 : Fintype.card {S : Set V // ¬ (S = ∅)} =
      Fintype.card (Set V) - Fintype.card {S : Set V // S = ∅} :=
    Fintype.card_subtype_compl _
  rw [Fintype.card_subtype_eq] at h1
  rw [← h1]
  exact Fintype.card_congr (Equiv.subtypeEquivRight fun S => Set.ne_empty_iff_nonempty.symm)

/-- **Upper bound.** If `V₀ ≠ ∅`, the subset construction with one colour per state is a
deterministic filter with exactly `2^|V| - 1` states that output simulates `F`. -/
theorem pfdmDec_det [Fintype V] (h0 : F.V0.Nonempty) :
    PFDMDec F.toSpec (2 ^ Fintype.card V - 1) := by
  classical
  exact ⟨{S : Set V // S.Nonempty}, inferInstance, (F.detChoice h0).toFilter,
    DetFilter.toFilter_isDeterministic _, card_nonempty_set.le, F.detChoice_outputSimulates h0⟩

theorem _root_.Pfdm.PFDMDec.mono {S : Spec Y C} {k k' : ℕ} (h : PFDMDec S k) (hk : k ≤ k') :
    PFDMDec S k' := by
  obtain ⟨V', hV', F', hdet, hcard, hsim⟩ := h
  exact ⟨V', hV', F', hdet, hcard.trans hk, hsim⟩

/-- A one-state deterministic filter with no transitions simulates every filter with
`V₀ = ∅` (whose interaction language is empty). -/
theorem pfdmDec_of_V0_empty [Nonempty C] (h0 : F.V0 = ∅) : PFDMDec F.toSpec 1 := by
  let D : DetFilter Unit Y C :=
    { init := (), δ := fun _ _ => none, c := fun _ => {Classical.arbitrary C},
      c_nonempty := fun _ => Set.singleton_nonempty _ }
  refine ⟨Unit, inferInstance, D.toFilter, DetFilter.toFilter_isDeterministic _, by simp, ?_⟩
  have hL : ∀ s, s ∉ F.L := by
    rintro s ⟨w, v, hv, -⟩
    rw [h0] at hv
    exact hv
  exact ⟨fun s hs => absurd hs (hL s), fun s hs => absurd hs (hL s)⟩

/-- **Step 1 of the NEXP algorithm.** If `k ≥ 1` and `k ≥ 2^|V| - 1`, then `(F, k)` is a YES
instance of PFDM-DEC. -/
theorem pfdmDec_of_two_pow_le [Fintype V] [Nonempty C] {k : ℕ} (hk1 : 1 ≤ k)
    (hk : 2 ^ Fintype.card V - 1 ≤ k) : PFDMDec F.toSpec k := by
  rcases Set.eq_empty_or_nonempty F.V0 with h0 | h0
  · exact (F.pfdmDec_of_V0_empty h0).mono hk1
  · exact (F.pfdmDec_det h0).mono hk

end Filter

end Pfdm
