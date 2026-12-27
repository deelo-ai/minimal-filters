import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.EquivFin

/-!
# Procrustean filters, output simulation, and the fooling-set bound

This file formalizes the general definitions of Zhang and Shell
(*On nondeterminism in combinatorial filters*, ICRA 2022, Definitions 1 and 2)
and the general lemmas of §2 of the theory paper (`papers/theory.pdf`, Lemma 2.2; Section 2 of the
earlier report `pfdm.tex`, not included, see `supplement/INDEX.md`):

* `Pfdm.Filter` : a procrustean filter `(V, V₀, Y, τ, C, c)` with
  `τ : V → V → 2^Y` and `c : V → 2^C \ {∅}`;
* `Filter.Reaches`, `Filter.reach` (= `V_F(s)`), `Filter.L` (= `L_I(F)`),
  `Filter.out` (= `C(F,s)`, union semantics);
* `Filter.IsDeterministic` : `|V₀| = 1` and `τ(v₁,v₂) ∩ τ(v₁,v₃) = ∅` for `v₂ ≠ v₃`;
* `Spec` : a *specification*, i.e. a prefix-closed language with allowed-output sets;
  every filter `F` induces the specification `F.toSpec = (L_I(F), C(F,·))`;
* `Filter.Simulates` / `Filter.OutputSimulates` : output simulation (Def. 2);
* `PFDMDec S k` : there is a deterministic filter with at most `k` states that
  output simulates `S`;
* `Spec.Incompatible`, the incompatibility lemma `Filter.Simulates.reach_ne`
  and the fooling-set bound `card_le_of_fooling` (Lemma 5 / Corollary 6 of the note),
  together with its rigidity consequence `exists_reach_eq_of_fooling`.

No normal form is assumed: the deterministic filters in the lower-bound lemmas may have
multi-output vertices, partial transitions and unreachable states.
-/

namespace Pfdm

/-- A procrustean filter `(V, V₀, Y, τ, C, c)` (Zhang–Shell, Definition 1): states `V`,
initial states `V0`, observations `Y`, transition function `τ : V → V → 2^Y`,
outputs `C`, and an output function `c : V → 2^C \ {∅}`. -/
structure Filter (V : Type*) (Y : Type*) (C : Type*) where
  /-- the initial states `V₀` -/
  V0 : Set V
  /-- `τ v w` is the set of observations labelling the transition from `v` to `w` -/
  τ : V → V → Set Y
  /-- the output function -/
  c : V → Set C
  /-- every vertex has at least one output -/
  c_nonempty : ∀ v, (c v).Nonempty

/-- A *specification*: an interaction language `L` (a prefix-closed set of strings) together
with, for every string, the set `out s` of allowed outputs. -/
structure Spec (Y : Type*) (C : Type*) where
  /-- the interaction language -/
  L : Set (List Y)
  /-- the interaction language is prefix-closed -/
  prefix_closed : ∀ s t, s ++ t ∈ L → s ∈ L
  /-- the allowed outputs of a string -/
  out : List Y → Set C

variable {V V' : Type*} {Y C : Type*}

namespace Filter

variable (F : Filter V Y C)

/-- `F.Reaches v s w`: the string `s = y₁ ⋯ yₙ` reaches `w` from `v`, i.e. there are states
`w₀ = v, w₁, …, wₙ = w` with `yᵢ ∈ τ(wᵢ₋₁, wᵢ)` for all `i`. -/
inductive Reaches : V → List Y → V → Prop
  | nil (v : V) : Reaches v [] v
  | cons {v w u : V} {y : Y} {s : List Y} : y ∈ F.τ v w → Reaches w s u → Reaches v (y :: s) u

/-- `V_F(s)`: the set of states reached by `s` from some initial state. -/
def reach (s : List Y) : Set V := {w | ∃ v ∈ F.V0, F.Reaches v s w}

/-- The interaction language `L_I(F) = {s | V_F(s) ≠ ∅}`. -/
def L : Set (List Y) := {s | (F.reach s).Nonempty}

/-- The output `C(F,s) = ⋃_{v ∈ V_F(s)} c(v)` (union semantics). -/
def out (s : List Y) : Set C := {o | ∃ v ∈ F.reach s, o ∈ F.c v}

/-- A filter is deterministic if `|V₀| = 1` and `τ(v₁,v₂) ∩ τ(v₁,v₃) = ∅` whenever `v₂ ≠ v₃`. -/
def IsDeterministic : Prop :=
  (∃ v₀, F.V0 = {v₀}) ∧ ∀ v₁ v₂ v₃, v₂ ≠ v₃ → F.τ v₁ v₂ ∩ F.τ v₁ v₃ = ∅

/-- The successor set of a set of states under one observation. -/
def post (S : Set V) (y : Y) : Set V := {w | ∃ v ∈ S, y ∈ F.τ v w}

variable {F}

theorem reaches_nil_iff {v u : V} : F.Reaches v [] u ↔ u = v := by
  constructor
  · rintro ⟨⟩; rfl
  · rintro rfl; exact Reaches.nil _

theorem reaches_cons_iff {v u : V} {y : Y} {s : List Y} :
    F.Reaches v (y :: s) u ↔ ∃ w, y ∈ F.τ v w ∧ F.Reaches w s u := by
  constructor
  · rintro ⟨⟩
    rename_i w h1 h2
    exact ⟨w, h1, h2⟩
  · rintro ⟨w, h1, h2⟩
    exact Reaches.cons h1 h2

theorem reaches_append_iff {v u : V} {s t : List Y} :
    F.Reaches v (s ++ t) u ↔ ∃ w, F.Reaches v s w ∧ F.Reaches w t u := by
  induction s generalizing v with
  | nil =>
    simp only [List.nil_append, reaches_nil_iff]
    constructor
    · intro h; exact ⟨v, rfl, h⟩
    · rintro ⟨w, rfl, h⟩; exact h
  | cons y s ih =>
    simp only [List.cons_append, reaches_cons_iff, ih]
    constructor
    · rintro ⟨w', h1, w, h2, h3⟩; exact ⟨w, ⟨w', h1, h2⟩, h3⟩
    · rintro ⟨w, ⟨w', h1, h2⟩, h3⟩; exact ⟨w', h1, w, h2, h3⟩

theorem reaches_singleton_iff {v u : V} {y : Y} : F.Reaches v [y] u ↔ y ∈ F.τ v u := by
  simp [reaches_cons_iff, reaches_nil_iff]

@[simp] theorem reach_nil : F.reach [] = F.V0 := by
  ext w; simp [reach, reaches_nil_iff]

/-- `V_F(s t)` is determined by `V_F(s)` and `t`. -/
theorem reach_append (s t : List Y) :
    F.reach (s ++ t) = {u | ∃ w ∈ F.reach s, F.Reaches w t u} := by
  ext u
  simp only [reach, Set.mem_ofPred_eq, reaches_append_iff]
  constructor
  · rintro ⟨v, hv, w, h1, h2⟩; exact ⟨w, ⟨v, hv, h1⟩, h2⟩
  · rintro ⟨w, ⟨v, hv, h1⟩, h2⟩; exact ⟨v, hv, w, h1, h2⟩

theorem reach_concat (s : List Y) (y : Y) : F.reach (s ++ [y]) = F.post (F.reach s) y := by
  rw [reach_append]
  ext u
  simp [post, reaches_singleton_iff]

/-- Equal reached sets stay equal under extension (the key property `(⋆)` of the note,
valid for arbitrary filters). -/
theorem reach_append_congr {s t : List Y} (h : F.reach s = F.reach t) (w : List Y) :
    F.reach (s ++ w) = F.reach (t ++ w) := by
  rw [reach_append, reach_append, h]

theorem L_prefix_closed (s t : List Y) (h : s ++ t ∈ F.L) : s ∈ F.L := by
  obtain ⟨u, v, hv, hu⟩ := h
  obtain ⟨w, h1, -⟩ := reaches_append_iff.mp hu
  exact ⟨w, v, hv, h1⟩

variable (F) in
/-- The specification `(L_I(F), C(F, ·))` induced by a filter. -/
def toSpec : Spec Y C := ⟨F.L, L_prefix_closed, F.out⟩

/-- Output simulation of a specification: (i) `S.L ⊆ L_I(F')` and
(ii) `C(F', s) ⊆ S.out s` for every `s ∈ S.L`. -/
def Simulates (F' : Filter V' Y C) (S : Spec Y C) : Prop :=
  S.L ⊆ F'.L ∧ ∀ s ∈ S.L, F'.out s ⊆ S.out s

/-- Output simulation (Zhang–Shell, Definition 2): `F'` output simulates `F` if
(i) `L_I(F) ⊆ L_I(F')` and (ii) `C(F', s) ⊆ C(F, s)` for every `s ∈ L_I(F)`. -/
def OutputSimulates (F' : Filter V' Y C) (F : Filter V Y C) : Prop :=
  F.L ⊆ F'.L ∧ ∀ s ∈ F.L, F'.out s ⊆ F.out s

theorem outputSimulates_iff_simulates_toSpec {F' : Filter V' Y C} {F : Filter V Y C} :
    F'.OutputSimulates F ↔ F'.Simulates F.toSpec := Iff.rfl

theorem out_nonempty_of_mem_L {s : List Y} (hs : s ∈ F.L) : (F.out s).Nonempty := by
  obtain ⟨v, hv⟩ := hs
  obtain ⟨o, ho⟩ := F.c_nonempty v
  exact ⟨o, v, hv, ho⟩

end Filter

open Filter

/-- **PFDM-DEC** for a specification `S` and a bound `k`: there is a deterministic filter
with at most `k` states that output simulates `S`. For a filter `F`, the instance `(F, k)`
of PFDM-DEC is `PFDMDec F.toSpec k`. -/
def PFDMDec (S : Spec Y C) (k : ℕ) : Prop :=
  ∃ (V' : Type) (_ : Fintype V') (F' : Filter V' Y C),
    F'.IsDeterministic ∧ Fintype.card V' ≤ k ∧ F'.Simulates S

/-- Strings `s, t` are *incompatible* for `S` if some common extension `w` keeps both in the
language and gives them disjoint allowed-output sets. -/
def Spec.Incompatible (S : Spec Y C) (s t : List Y) : Prop :=
  ∃ w, s ++ w ∈ S.L ∧ t ++ w ∈ S.L ∧ S.out (s ++ w) ∩ S.out (t ++ w) = ∅

namespace Filter

variable {F : Filter V Y C} {F' : Filter V' Y C} {S : Spec Y C}

/-- **Incompatibility lemma.** If `F'` output simulates `S` and `s, t` are incompatible,
then `V_{F'}(s) ≠ V_{F'}(t)`. (No determinism is needed here.) -/
theorem Simulates.reach_ne (hsim : F'.Simulates S) {s t : List Y} (hst : S.Incompatible s t) :
    F'.reach s ≠ F'.reach t := by
  intro heq
  obtain ⟨w, hsw, htw, hdisj⟩ := hst
  obtain ⟨o, ho⟩ := out_nonempty_of_mem_L (hsim.1 hsw)
  have h1 : o ∈ S.out (s ++ w) := hsim.2 _ hsw ho
  have ho' : o ∈ F'.out (t ++ w) := by
    have : F'.out (s ++ w) = F'.out (t ++ w) := by
      simp only [out, reach_append_congr heq w]
    rwa [← this]
  have h2 : o ∈ S.out (t ++ w) := hsim.2 _ htw ho'
  have : o ∈ S.out (s ++ w) ∩ S.out (t ++ w) := ⟨h1, h2⟩
  rw [hdisj] at this
  exact this

theorem IsDeterministic.reaches_unique (hdet : F.IsDeterministic) {v u₁ u₂ : V} {s : List Y}
    (h₁ : F.Reaches v s u₁) (h₂ : F.Reaches v s u₂) : u₁ = u₂ := by
  induction s generalizing v with
  | nil =>
    rw [reaches_nil_iff] at h₁ h₂
    rw [h₁, h₂]
  | cons y s ih =>
    obtain ⟨w₁, hy₁, h₁⟩ := reaches_cons_iff.mp h₁
    obtain ⟨w₂, hy₂, h₂⟩ := reaches_cons_iff.mp h₂
    by_cases hw : w₁ = w₂
    · subst hw
      exact ih h₁ h₂
    · have := hdet.2 v w₁ w₂ hw
      have hy : y ∈ F.τ v w₁ ∩ F.τ v w₂ := ⟨hy₁, hy₂⟩
      rw [this] at hy
      exact absurd hy (Set.notMem_empty y)

/-- In a deterministic filter every reached set `V_F(s)` has at most one element. -/
theorem IsDeterministic.reach_subsingleton (hdet : F.IsDeterministic) (s : List Y) :
    (F.reach s).Subsingleton := by
  obtain ⟨v₀, hv₀⟩ := hdet.1
  rintro u₁ ⟨v₁, hv₁, h₁⟩ u₂ ⟨v₂, hv₂, h₂⟩
  rw [hv₀] at hv₁ hv₂
  rw [Set.mem_singleton_iff] at hv₁ hv₂
  subst hv₁ hv₂
  exact hdet.reaches_unique h₁ h₂

theorem reach_eq_of_subsingleton {s t : List Y} (hs : (F.reach s).Subsingleton)
    (ht : (F.reach t).Subsingleton) {v : V} (hvs : v ∈ F.reach s) (hvt : v ∈ F.reach t) :
    F.reach s = F.reach t := by
  rw [hs.eq_singleton_of_mem hvs, ht.eq_singleton_of_mem hvt]

/-- **Fooling-set bound** (Corollary 6 of the note). If `κ : ι → List Y` lists strings of `S.L`
that are pairwise incompatible, then every deterministic filter that output simulates `S`
has at least `|ι|` states. -/
theorem card_le_of_fooling [Fintype V'] (hdet : F'.IsDeterministic) (hsim : F'.Simulates S)
    {ι : Type*} [Fintype ι] (κ : ι → List Y) (hmem : ∀ i, κ i ∈ S.L)
    (hinc : ∀ i j, i ≠ j → S.Incompatible (κ i) (κ j)) :
    Fintype.card ι ≤ Fintype.card V' := by
  let β : ι → V' := fun i => (hsim.1 (hmem i)).some
  have hβ : ∀ i, β i ∈ F'.reach (κ i) := fun i => (hsim.1 (hmem i)).some_mem
  apply Fintype.card_le_of_injective β
  intro i j hij
  by_contra hne
  apply hsim.reach_ne (hinc i j hne)
  exact reach_eq_of_subsingleton (hdet.reach_subsingleton _) (hdet.reach_subsingleton _)
    (hβ i) (hij ▸ hβ j)

/-- **Rigidity.** If moreover `F'` has at most `|ι|` states, then every string of `S.L` reaches
the same (singleton) set as some member of the fooling set. -/
theorem exists_reach_eq_of_fooling [Fintype V'] (hdet : F'.IsDeterministic)
    (hsim : F'.Simulates S) {ι : Type*} [Fintype ι] (κ : ι → List Y) (hmem : ∀ i, κ i ∈ S.L)
    (hinc : ∀ i j, i ≠ j → S.Incompatible (κ i) (κ j))
    (hcard : Fintype.card V' ≤ Fintype.card ι) :
    ∀ s ∈ S.L, ∃ i, F'.reach s = F'.reach (κ i) := by
  let β : ι → V' := fun i => (hsim.1 (hmem i)).some
  have hβ : ∀ i, β i ∈ F'.reach (κ i) := fun i => (hsim.1 (hmem i)).some_mem
  have hinj : Function.Injective β := by
    intro i j hij
    by_contra hne
    apply hsim.reach_ne (hinc i j hne)
    exact reach_eq_of_subsingleton (hdet.reach_subsingleton _) (hdet.reach_subsingleton _)
      (hβ i) (hij ▸ hβ j)
  have hle := Fintype.card_le_of_injective β hinj
  have hbij : Function.Bijective β :=
    (Fintype.bijective_iff_injective_and_card β).mpr ⟨hinj, le_antisymm hle hcard⟩
  intro s hs
  obtain ⟨v, hv⟩ := hsim.1 hs
  obtain ⟨i, hi⟩ := hbij.2 v
  refine ⟨i, reach_eq_of_subsingleton (hdet.reach_subsingleton _) (hdet.reach_subsingleton _)
    hv ?_⟩
  rw [← hi]
  exact hβ i

/-- Two specifications with the same language and outputs are equal. -/
theorem _root_.Pfdm.Spec.ext' {S T : Spec Y C} (hL : S.L = T.L) (hout : S.out = T.out) :
    S = T := by
  cases S
  cases T
  simp only at hL hout
  subst hL hout
  rfl

/-! ### Trimming -/

/-- The restriction of a filter to the vertices satisfying `P`. -/
def restrict (F : Filter V Y C) (P : V → Prop) : Filter {v // P v} Y C where
  V0 := {v | v.1 ∈ F.V0}
  τ v w := F.τ v.1 w.1
  c v := F.c v.1
  c_nonempty v := F.c_nonempty v.1

theorem restrict_reaches_iff {F : Filter V Y C} {P : V → Prop}
    (hP : ∀ v w y, y ∈ F.τ v w → P v → P w) {v w : {v // P v}} {s : List Y} :
    (F.restrict P).Reaches v s w ↔ F.Reaches v.1 s w.1 := by
  induction s generalizing v with
  | nil =>
    rw [reaches_nil_iff, reaches_nil_iff, Subtype.ext_iff]
  | cons y s ih =>
    rw [reaches_cons_iff, reaches_cons_iff]
    constructor
    · rintro ⟨x, hx, h⟩
      exact ⟨x.1, hx, ih.mp h⟩
    · rintro ⟨x, hx, h⟩
      exact ⟨⟨x, hP _ _ _ hx v.2⟩, hx, ih.mpr h⟩

theorem reaches_closed {F : Filter V Y C} {P : V → Prop}
    (hP : ∀ v w y, y ∈ F.τ v w → P v → P w) {v w : V} {s : List Y} (h : F.Reaches v s w)
    (hv : P v) : P w := by
  induction h with
  | nil => exact hv
  | cons hy _ ih => exact ih (hP _ _ _ hy hv)

/-- **Trimming.** Restricting a filter to a set of vertices that contains the initial vertices
and is closed under transitions does not change its interaction language or its outputs. -/
theorem restrict_toSpec {F : Filter V Y C} {P : V → Prop} (hP0 : ∀ v ∈ F.V0, P v)
    (hP : ∀ v w y, y ∈ F.τ v w → P v → P w) : (F.restrict P).toSpec = F.toSpec := by
  have hreach : ∀ s (w : {v // P v}), w ∈ (F.restrict P).reach s ↔ w.1 ∈ F.reach s := by
    intro s w
    constructor
    · rintro ⟨v, hv, h⟩
      exact ⟨v.1, hv, (restrict_reaches_iff hP).mp h⟩
    · rintro ⟨v, hv, h⟩
      exact ⟨⟨v, hP0 v hv⟩, hv, (restrict_reaches_iff hP (v := ⟨v, hP0 v hv⟩)).mpr h⟩
  have hsub : ∀ s, ∀ w ∈ F.reach s, P w := by
    rintro s w ⟨v, hv, h⟩
    exact reaches_closed hP h (hP0 v hv)
  apply Spec.ext'
  · ext s
    change ((F.restrict P).reach s).Nonempty ↔ (F.reach s).Nonempty
    constructor
    · rintro ⟨w, hw⟩
      exact ⟨w.1, (hreach s w).mp hw⟩
    · rintro ⟨w, hw⟩
      exact ⟨⟨w, hsub s w hw⟩, (hreach s ⟨w, hsub s w hw⟩).mpr hw⟩
  · funext s
    ext o
    change (∃ w ∈ (F.restrict P).reach s, o ∈ F.c w.1) ↔ ∃ v ∈ F.reach s, o ∈ F.c v
    constructor
    · rintro ⟨w, hw, ho⟩
      exact ⟨w.1, (hreach s w).mp hw, ho⟩
    · rintro ⟨w, hw, ho⟩
      exact ⟨⟨w, hsub s w hw⟩, (hreach s ⟨w, hsub s w hw⟩).mpr hw, ho⟩

end Filter

/-! ### Deterministic filters given by a partial transition function -/

/-- A deterministic filter presented by a partial transition function `δ`, an initial state and
a nonempty output set per state. `DetFilter.toFilter` turns it into a `Filter` in the sense of
Definition 1, which is deterministic (`DetFilter.toFilter_isDeterministic`). -/
structure DetFilter (Q : Type*) (Y : Type*) (C : Type*) where
  /-- the initial state -/
  init : Q
  /-- the partial transition function -/
  δ : Q → Y → Option Q
  /-- the output function -/
  c : Q → Set C
  /-- every state has at least one output -/
  c_nonempty : ∀ q, (c q).Nonempty

namespace DetFilter

variable {Q : Type*} (D : DetFilter Q Y C)

/-- The run of a string from a state (`none` if it crashes). -/
def run : Q → List Y → Option Q
  | q, [] => some q
  | q, y :: s => (D.δ q y).bind fun q' => run q' s

@[simp] theorem run_nil (q : Q) : D.run q [] = some q := rfl

@[simp] theorem run_cons (q : Q) (y : Y) (s : List Y) :
    D.run q (y :: s) = (D.δ q y).bind fun q' => D.run q' s := rfl

theorem run_append (q : Q) (s t : List Y) :
    D.run q (s ++ t) = (D.run q s).bind fun q' => D.run q' t := by
  induction s generalizing q with
  | nil => simp
  | cons y s ih =>
    simp only [List.cons_append, run_cons]
    cases D.δ q y with
    | none => rfl
    | some q' => simp [ih]

/-- The filter `(Q, {init}, Y, τ, C, c)` with `τ v w = {y | δ v y = w}`. -/
def toFilter : Filter Q Y C where
  V0 := {D.init}
  τ v w := {y | D.δ v y = some w}
  c := D.c
  c_nonempty := D.c_nonempty

theorem toFilter_reaches_iff {v w : Q} {s : List Y} :
    D.toFilter.Reaches v s w ↔ D.run v s = some w := by
  induction s generalizing v with
  | nil =>
    rw [Filter.reaches_nil_iff, run_nil, Option.some.injEq, eq_comm]
  | cons y s ih =>
    rw [Filter.reaches_cons_iff, run_cons]
    constructor
    · rintro ⟨w', hw', h⟩
      have hw'' : D.δ v y = some w' := hw'
      rw [hw'']
      exact ih.mp h
    · intro h
      cases hδ : D.δ v y with
      | none => rw [hδ] at h; exact absurd h (by simp)
      | some w' =>
        rw [hδ] at h
        exact ⟨w', hδ, ih.mpr h⟩

theorem toFilter_reach (s : List Y) : D.toFilter.reach s = {w | D.run D.init s = some w} := by
  ext w
  simp only [Filter.reach, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨v, hv, h⟩
    have : v = D.init := hv
    subst this
    exact (D.toFilter_reaches_iff).mp h
  · intro h
    exact ⟨D.init, rfl, (D.toFilter_reaches_iff).mpr h⟩

theorem toFilter_isDeterministic : D.toFilter.IsDeterministic := by
  refine ⟨⟨D.init, rfl⟩, ?_⟩
  intro v₁ v₂ v₃ hne
  ext y
  simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
  intro h₂ h₃
  have h₂' : D.δ v₁ y = some v₂ := h₂
  have h₃' : D.δ v₁ y = some v₃ := h₃
  rw [h₂'] at h₃'
  exact hne (Option.some.inj h₃')

theorem toFilter_simulates_iff {S : Spec Y C} :
    D.toFilter.Simulates S ↔ ∀ s ∈ S.L, ∃ q, D.run D.init s = some q ∧ D.c q ⊆ S.out s := by
  constructor
  · rintro ⟨hL, hout⟩ s hs
    obtain ⟨q, hq⟩ := hL hs
    rw [toFilter_reach] at hq
    refine ⟨q, hq, ?_⟩
    intro o ho
    apply hout s hs
    exact ⟨q, by rw [toFilter_reach]; exact hq, ho⟩
  · intro h
    refine ⟨?_, ?_⟩
    · intro s hs
      obtain ⟨q, hq, -⟩ := h s hs
      exact ⟨q, by rw [toFilter_reach]; exact hq⟩
    · intro s hs o ho
      obtain ⟨q, hq, hc⟩ := h s hs
      obtain ⟨v, hv, hov⟩ := ho
      rw [toFilter_reach] at hv
      have : v = q := by
        have hv' : D.run D.init s = some v := hv
        rw [hq] at hv'
        exact (Option.some.inj hv').symm
      subst this
      exact hc hov

end DetFilter

/-! ### Changing the colour type

The colour set `C` is part of a PFDM-DEC instance: the simulator uses the same colours. The
lemmas below show that only the colours that occur as outputs matter: pulling a specification
back along a map `ι : C → C'` whose range contains all its outputs does not change the answer to
PFDM-DEC. -/

/-- Pulling a specification back along a map of colour types. -/
def Spec.comap {C' : Type*} (S : Spec Y C') (ι : C → C') : Spec Y C :=
  ⟨S.L, S.prefix_closed, fun s => ι ⁻¹' S.out s⟩

namespace Filter

variable {C' : Type*}

theorem reaches_congr {F : Filter V Y C} {G' : Filter V Y C'} (hτ : F.τ = G'.τ) {v w : V}
    {s : List Y} : F.Reaches v s w ↔ G'.Reaches v s w := by
  induction s generalizing v with
  | nil => rw [reaches_nil_iff, reaches_nil_iff]
  | cons y s ih => rw [reaches_cons_iff, reaches_cons_iff, hτ]; simp only [ih]

theorem reach_congr {F : Filter V Y C} {G' : Filter V Y C'} (hV0 : F.V0 = G'.V0)
    (hτ : F.τ = G'.τ) (s : List Y) : F.reach s = G'.reach s := by
  ext w
  simp only [reach, Set.mem_ofPred_eq, hV0, reaches_congr (F := F) hτ]

/-- Recolouring a filter along a map of colour types. -/
def mapColor (F : Filter V Y C) (ι : C → C') : Filter V Y C' where
  V0 := F.V0
  τ := F.τ
  c v := ι '' F.c v
  c_nonempty v := (F.c_nonempty v).image ι

open Classical in
/-- Pulling the colours of a filter back along `ι : C → C'` (a vertex whose colours all lie
outside the range of `ι` gets the colour `junk`). -/
noncomputable def pullColor (F : Filter V Y C') (ι : C → C') (junk : C) : Filter V Y C where
  V0 := F.V0
  τ := F.τ
  c v := if (ι ⁻¹' F.c v).Nonempty then ι ⁻¹' F.c v else {junk}
  c_nonempty v := by
    by_cases h : (ι ⁻¹' F.c v).Nonempty
    · simp only [h, ite_true]
    · simp only [h, ite_false, Set.singleton_nonempty]

theorem Simulates.mapColor {F' : Filter V Y C} {S : Spec Y C'} {ι : C → C'}
    (h : F'.Simulates (S.comap ι)) : (F'.mapColor ι).Simulates S := by
  have hr := reach_congr (F := F') (G' := F'.mapColor ι) rfl rfl
  refine ⟨fun s hs => ?_, fun s hs o ho => ?_⟩
  · have := h.1 hs
    change (F'.reach s).Nonempty at this
    change ((F'.mapColor ι).reach s).Nonempty
    rwa [← hr]
  · obtain ⟨v, hv, o', ho', rfl⟩ := ho
    rw [← hr] at hv
    exact h.2 s hs ⟨v, hv, ho'⟩

theorem Simulates.pullColor {F' : Filter V Y C'} {S : Spec Y C'} {ι : C → C'} (junk : C)
    (hrange : ∀ s ∈ S.L, S.out s ⊆ Set.range ι) (h : F'.Simulates S) :
    (F'.pullColor ι junk).Simulates (S.comap ι) := by
  have hr := reach_congr (F := F') (G' := F'.pullColor ι junk) rfl rfl
  refine ⟨fun s hs => ?_, fun s hs o ho => ?_⟩
  · have := h.1 hs
    change (F'.reach s).Nonempty at this
    change ((F'.pullColor ι junk).reach s).Nonempty
    rwa [← hr]
  · obtain ⟨v, hv, hov⟩ := ho
    rw [← hr] at hv
    have hcv : F'.c v ⊆ S.out s := fun o' ho' => h.2 s hs ⟨v, hv, ho'⟩
    have hne : (ι ⁻¹' F'.c v).Nonempty := by
      obtain ⟨o', ho'⟩ := F'.c_nonempty v
      obtain ⟨o'', rfl⟩ := hrange s hs (hcv ho')
      exact ⟨o'', ho'⟩
    have hov' : o ∈ ι ⁻¹' F'.c v := by
      have : (F'.pullColor ι junk).c v = ι ⁻¹' F'.c v := by
        simp only [Filter.pullColor, hne, ite_true]
      rw [← this]
      exact hov
    exact hcv hov'

end Filter

/-- **Changing the colour type.** If every output of `S` lies in the range of `ι : C → C'`
and `C` is non-empty, then `S` and its pull-back along `ι` have the same answer to PFDM-DEC. -/
theorem pfdmDec_comap_iff {C' : Type*} [Nonempty C] (S : Spec Y C') (ι : C → C')
    (hrange : ∀ s ∈ S.L, S.out s ⊆ Set.range ι) (k : ℕ) :
    PFDMDec (S.comap ι) k ↔ PFDMDec S k := by
  constructor
  · rintro ⟨V', hV', F', hdet, hcard, hsim⟩
    exact ⟨V', hV', F'.mapColor ι, hdet, hcard, hsim.mapColor⟩
  · rintro ⟨V', hV', F', hdet, hcard, hsim⟩
    exact ⟨V', hV', F'.pullColor ι (Classical.arbitrary C), hdet, hcard,
      hsim.pullColor _ hrange⟩

end Pfdm
