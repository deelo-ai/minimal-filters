import SSOCover
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Prod

/-!
# Theorem C(i): SSO PFDM-DEC reduces to DISJOINT-SEP (minimal separating complete DFA)

**DISJOINT-SEP.** An instance is an NFA `A = (Q, init, δ)` over an alphabet `Sg` with two final
sets `F₁, F₀`; `L₁ = L(A, F₁)`, `L₀ = L(A, F₀)`. The question `SepDec A k` asks for a *complete*
DFA with at most `k` states accepting every word of `L₁` and rejecting every word of `L₀`.
(The NEXP-hard instances below have `L₁ ∩ L₀ = ∅`, `sep_disjoint`.)

**The reduction** (`sepOf F col`, a variant of sso-upper Theorem C(i) with one query letter per
colour instead of `2⌈log₂|C|⌉` bit letters). States `V ⊕ {acc₀, acc₁}`, letters `Y ⊕ C`:
`v →^y w` for `y ∈ τ(v,w)`, and `v →^{c} acc_{[col v = c]}`; `F₁ = {acc₁}`, `F₀ = {acc₀}`.

**Theorem** (`pfdm_iff_sep`). If `F` is single-coloured by `col` and SSO, then for every `k ≥ 2`:
`PFDMDec F.toSpec k ↔ SepDec (sepOf F col) k`. Also `sep_disjoint`: `L₁ ∩ L₀ = ∅`.
-/

namespace Pfdm

open Filter

variable {V Y C : Type*}

/-- An NFA with two final sets (a DISJOINT-SEP instance). -/
structure SepInst (Q Sg : Type*) where
  init : Set Q
  δ : Q → Sg → Set Q
  F1 : Set Q
  F0 : Set Q

namespace SepInst

variable {Q Sg : Type*} (A : SepInst Q Sg)

def step (S : Set Q) (x : Sg) : Set Q := {q' | ∃ q ∈ S, q' ∈ A.δ q x}
def run (w : List Sg) : Set Q := w.foldl A.step A.init
def L1 : Set (List Sg) := {w | ∃ q ∈ A.run w, q ∈ A.F1}
def L0 : Set (List Sg) := {w | ∃ q ∈ A.run w, q ∈ A.F0}

lemma run_snoc (w : List Sg) (x : Sg) : A.run (w ++ [x]) = A.step (A.run w) x := by
  simp [run, List.foldl_append]

end SepInst

/-- A complete DFA. -/
structure CDFA (S Sg : Type*) where
  s0 : S
  δ : S → Sg → S
  acc : Set S

def CDFA.run {S Sg : Type*} (D : CDFA S Sg) (w : List Sg) : S := w.foldl D.δ D.s0

/-- **DISJOINT-SEP (decision form)**: a complete DFA with at most `k` states separates
`L₁` from `L₀`. -/
def SepDec {Q Sg : Type*} (A : SepInst Q Sg) (k : ℕ) : Prop :=
  ∃ (S : Type) (_ : Fintype S) (D : CDFA S Sg), Fintype.card S ≤ k ∧
    (∀ w ∈ A.L1, D.run w ∈ D.acc) ∧ (∀ w ∈ A.L0, D.run w ∉ D.acc)

/-- The separation instance of an SSO filter. -/
def sepOf [DecidableEq C] (F : Filter V Y C) (col : V → C) : SepInst (V ⊕ Bool) (Y ⊕ C) where
  init := {q | ∃ v ∈ F.V0, q = Sum.inl v}
  δ q x := match q, x with
    | Sum.inl v, Sum.inl y => {q' | ∃ w, y ∈ F.τ v w ∧ q' = Sum.inl w}
    | Sum.inl v, Sum.inr c => {q' | q' = Sum.inr (decide (col v = c))}
    | Sum.inr _, _ => ∅
  F1 := {Sum.inr true}
  F0 := {Sum.inr false}

variable [DecidableEq C] (F : Filter V Y C) (col : V → C)

lemma run_sepOf_map (s : List Y) :
    (sepOf F col).run (s.map Sum.inl) = {q : V ⊕ Bool | ∃ v ∈ F.reach s, q = Sum.inl v} := by
  induction s using List.reverseRecOn with
  | nil => ext q; simp [SepInst.run, sepOf]
  | append_singleton s y ih =>
    rw [List.map_append, List.map_singleton, SepInst.run_snoc, ih, reach_concat]
    ext q
    simp only [SepInst.step, Set.mem_setOf_eq, post]
    constructor
    · rintro ⟨q0, ⟨v, hv, rfl⟩, w, hw, rfl⟩
      exact ⟨w, ⟨v, hv, hw⟩, rfl⟩
    · rintro ⟨w, ⟨v, hv, hw⟩, rfl⟩
      exact ⟨Sum.inl v, ⟨v, hv, rfl⟩, w, hw, rfl⟩

lemma run_sepOf_query (s : List Y) (c : C) :
    (sepOf F col).run (s.map Sum.inl ++ [Sum.inr c]) =
      {q : V ⊕ Bool | ∃ v ∈ F.reach s, q = Sum.inr (decide (col v = c))} := by
  rw [SepInst.run_snoc, run_sepOf_map]
  ext q
  simp only [SepInst.step, Set.mem_setOf_eq]
  constructor
  · rintro ⟨q0, ⟨v, hv, rfl⟩, hq⟩; exact ⟨v, hv, by simpa [sepOf] using hq⟩
  · rintro ⟨v, hv, hq⟩; exact ⟨Sum.inl v, ⟨v, hv, rfl⟩, by simp [sepOf, hq]⟩

/-- every state reached by any word is of one of the two shapes -/
lemma run_sepOf_shape (w : List (Y ⊕ C)) (q : V ⊕ Bool) (hq : q ∈ (sepOf F col).run w) :
    (∃ s, w = s.map Sum.inl ∧ ∃ v ∈ F.reach s, q = Sum.inl v) ∨
    (∃ s c, w = s.map Sum.inl ++ [Sum.inr c] ∧ ∃ v ∈ F.reach s, q = Sum.inr (decide (col v = c))) := by
  induction w using List.reverseRecOn generalizing q with
  | nil =>
    left; refine ⟨[], rfl, ?_⟩
    obtain ⟨v, hv, rfl⟩ := hq
    exact ⟨v, by simpa using hv, rfl⟩
  | append_singleton w x ih =>
    rw [SepInst.run_snoc] at hq
    obtain ⟨q0, hq0, hq⟩ := hq
    rcases ih q0 hq0 with ⟨s, rfl, v, hv, rfl⟩ | ⟨s, c, rfl, v, hv, rfl⟩
    · rcases x with y | c
      · obtain ⟨w', hw', rfl⟩ := hq
        left; refine ⟨s ++ [y], by simp, w', ?_, rfl⟩
        rw [reach_concat]; exact ⟨v, hv, hw'⟩
      · right; exact ⟨s, c, rfl, v, hv, by simpa [sepOf] using hq⟩
    · exact absurd hq (by simp [sepOf])

lemma mem_L_sepOf (w : List (Y ⊕ C)) (b : Bool) :
    (∃ q ∈ (sepOf F col).run w, q = Sum.inr b) ↔
      ∃ s c, w = s.map Sum.inl ++ [Sum.inr c] ∧ ∃ v ∈ F.reach s, decide (col v = c) = b := by
  constructor
  · rintro ⟨q, hq, rfl⟩
    rcases run_sepOf_shape F col w _ hq with ⟨s, -, v, -, h⟩ | ⟨s, c, rfl, v, hv, h⟩
    · exact absurd h (by simp)
    · exact ⟨s, c, rfl, v, hv, by simpa using h.symm⟩
  · rintro ⟨s, c, rfl, v, hv, hb⟩
    exact ⟨_, by rw [run_sepOf_query]; exact ⟨v, hv, rfl⟩, by rw [hb]⟩

lemma L1_sepOf (w : List (Y ⊕ C)) : w ∈ (sepOf F col).L1 ↔
    ∃ s c, w = s.map Sum.inl ++ [Sum.inr c] ∧ ∃ v ∈ F.reach s, col v = c := by
  have := mem_L_sepOf F col w true
  show (∃ q ∈ (sepOf F col).run w, q ∈ ({Sum.inr true} : Set (V ⊕ Bool))) ↔ _
  simp only [Set.mem_singleton_iff]
  rw [this]; simp

lemma L0_sepOf (w : List (Y ⊕ C)) : w ∈ (sepOf F col).L0 ↔
    ∃ s c, w = s.map Sum.inl ++ [Sum.inr c] ∧ ∃ v ∈ F.reach s, col v ≠ c := by
  have := mem_L_sepOf F col w false
  show (∃ q ∈ (sepOf F col).run w, q ∈ ({Sum.inr false} : Set (V ⊕ Bool))) ↔ _
  simp only [Set.mem_singleton_iff]
  rw [this]; simp

lemma query_inj {s s' : List Y} {c c' : C}
    (h : s.map (Sum.inl (β := C)) ++ [Sum.inr c] = s'.map Sum.inl ++ [Sum.inr c']) :
    s = s' ∧ c = c' := by
  have := List.append_inj' h rfl
  refine ⟨List.map_injective_iff.2 Sum.inl_injective this.1, ?_⟩
  have h2 := this.2
  simpa using h2

/-- **The separation instance is a DISJOINT-SEP instance** (`L₁ ∩ L₀ = ∅`) when `F` is SSO. -/
theorem sep_disjoint (hsso : SSO F col) : (sepOf F col).L1 ∩ (sepOf F col).L0 = ∅ := by
  ext w
  simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
  intro h1 h0
  obtain ⟨s, c, rfl, v, hv, hc⟩ := (L1_sepOf F col w).1 h1
  obtain ⟨s', c', he, v', hv', hc'⟩ := (L0_sepOf F col _).1 h0
  obtain ⟨rfl, rfl⟩ := query_inj he
  exact hc' (by rw [hsso s v' hv' v hv, hc])

/-! ### (⇒) a simulator gives a separating DFA -/

section Fwd

variable {V' : Type} (F' : Filter V' Y C)

/-- a transition function extracted from a filter -/
noncomputable def detδ (q : V') (y : Y) : V' := by
  classical
  exact if h : ∃ w, y ∈ F'.τ q w then h.choose else q

lemma det_run_mem (hdet : F'.IsDeterministic) (v0 : V') (hv0 : F'.V0 = {v0}) :
    ∀ s ∈ F'.L, s.foldl (detδ F') v0 ∈ F'.reach s := by
  intro s
  induction s using List.reverseRecOn with
  | nil => intro _; simp [hv0]
  | append_singleton s y ih =>
    intro hs
    have hs' : s ∈ F'.L := L_prefix_closed s [y] hs
    have hr := ih hs'
    obtain ⟨u, hu⟩ := hs
    rw [reach_concat] at hu ⊢
    obtain ⟨u', hu', hy⟩ := hu
    have heq : u' = s.foldl (detδ F') v0 := hdet.reach_subsingleton s hu' hr
    subst heq
    rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
    have hex : ∃ w, y ∈ F'.τ (s.foldl (detδ F') v0) w := ⟨u, hy⟩
    refine ⟨_, hr, ?_⟩
    classical
    simp only [detδ, dif_pos hex]
    exact hex.choose_spec

end Fwd

theorem sep_of_pfdm (hc : SingleColour F col) (hsso : SSO F col) {k : ℕ} (hk : 2 ≤ k)
    (h : PFDMDec F.toSpec k) : SepDec (sepOf F col) k := by
  classical
  obtain ⟨V', hfin, F', hdet, hcard, hsim⟩ := h
  obtain ⟨v0, hv0⟩ := hdet.1
  have hS : Fintype.card (V' ⊕ Fin (k - Fintype.card V')) = k := by simp; omega
  obtain ⟨a1, a0, hne⟩ := Fintype.exists_pair_of_one_lt_card (α := V' ⊕ Fin (k - Fintype.card V')) (by omega)
  let D : CDFA (V' ⊕ Fin (k - Fintype.card V')) (Y ⊕ C) :=
    { s0 := Sum.inl v0
      δ := fun q x => match q, x with
        | Sum.inl q, Sum.inl y => Sum.inl (detδ F' q y)
        | Sum.inl q, Sum.inr c => if c ∈ F'.c q then a1 else a0
        | Sum.inr _, _ => a0
      acc := {a1} }
  have hrun : ∀ s : List Y, (s.map Sum.inl).foldl D.δ (Sum.inl v0) =
      Sum.inl (s.foldl (detδ F') v0) := by
    intro s
    induction s using List.reverseRecOn with
    | nil => rfl
    | append_singleton s y ih =>
      rw [List.map_append, List.foldl_append, ih, List.foldl_append]; rfl
  -- the colour of `F'` after `s ∈ L(F)` is exactly the colour of the cell
  have key : ∀ s, ∀ v ∈ F.reach s, ∀ c,
      (c ∈ F'.c (s.foldl (detδ F') v0) ↔ col v = c) := by
    intro s v hv c
    have hsL : s ∈ F.L := ⟨v, hv⟩
    have hmem := det_run_mem F' hdet v0 hv0 s (hsim.1 hsL)
    have hout : ∀ o ∈ F'.c (s.foldl (detδ F') v0), o = col v := by
      intro o ho
      obtain ⟨u, hu, hou⟩ := hsim.2 s hsL ⟨_, hmem, ho⟩
      rw [hc u] at hou
      rw [hou]; exact hsso s u hu v hv
    constructor
    · intro h; exact (hout c h).symm
    · rintro rfl
      obtain ⟨o, ho⟩ := F'.c_nonempty (s.foldl (detδ F') v0)
      rwa [← hout o ho]
  refine ⟨V' ⊕ Fin (k - Fintype.card V'), inferInstance, D, hS.le, ?_, ?_⟩
  · intro w hw
    obtain ⟨s, c, rfl, v, hv, hcv⟩ := (L1_sepOf F col w).1 hw
    show List.foldl D.δ D.s0 _ ∈ D.acc
    rw [List.foldl_append, hrun]
    show (if c ∈ F'.c _ then a1 else a0) ∈ ({a1} : Set (V' ⊕ Fin (k - Fintype.card V')))
    rw [if_pos ((key s v hv c).2 hcv)]; rfl
  · intro w hw
    obtain ⟨s, c, rfl, v, hv, hcv⟩ := (L0_sepOf F col w).1 hw
    show List.foldl D.δ D.s0 _ ∉ D.acc
    rw [List.foldl_append, hrun]
    show (if c ∈ F'.c _ then a1 else a0) ∉ ({a1} : Set (V' ⊕ Fin (k - Fintype.card V')))
    rw [if_neg (fun h => hcv ((key s v hv c).1 h))]
    exact fun h => hne h.symm

/-! ### (⇐) a separating DFA gives a simulator -/

theorem pfdm_of_sep [Nonempty C] (hc : SingleColour F col) {k : ℕ}
    (h : SepDec (sepOf F col) k) : PFDMDec F.toSpec k := by
  classical
  obtain ⟨S, hfin, D, hcard, h1, h0⟩ := h
  let cs : S → Set C := fun q =>
    if ({c | D.δ q (Sum.inr c) ∈ D.acc} : Set C).Nonempty then {c | D.δ q (Sum.inr c) ∈ D.acc}
    else Set.univ
  have cs_ne : ∀ q, (cs q).Nonempty := by
    intro q; simp only [cs]; split_ifs with h
    · exact h
    · exact Set.univ_nonempty
  let DF : DetFilter S Y C :=
    { init := D.s0, δ := fun q y => some (D.δ q (Sum.inl y)), c := cs, c_nonempty := cs_ne }
  have hrun : ∀ (s : List Y) (q : S), DF.run q s = some ((s.map Sum.inl).foldl D.δ q) := by
    intro s; induction s with
    | nil => intro q; rfl
    | cons y s ih => intro q; simp [DF, ih]
  refine ⟨S, hfin, DF.toFilter, DF.toFilter_isDeterministic, hcard, ?_⟩
  rw [DetFilter.toFilter_simulates_iff]
  intro s hs
  obtain ⟨v, hv⟩ := hs
  refine ⟨_, hrun s D.s0, ?_⟩
  set q := (s.map Sum.inl).foldl D.δ D.s0
  have hq1 : D.δ q (Sum.inr (col v)) ∈ D.acc := by
    have := h1 (s.map Sum.inl ++ [Sum.inr (col v)]) ((L1_sepOf F col _).2 ⟨s, col v, rfl, v, hv, rfl⟩)
    simpa [CDFA.run, List.foldl_append] using this
  have hne : ({c | D.δ q (Sum.inr c) ∈ D.acc} : Set C).Nonempty := ⟨col v, hq1⟩
  intro o ho
  have ho' : D.δ q (Sum.inr o) ∈ D.acc := by
    simp only [DF, cs, if_pos hne] at ho; exact ho
  have hoc : col v = o := by
    by_contra hneq
    have := h0 (s.map Sum.inl ++ [Sum.inr o]) ((L0_sepOf F col _).2 ⟨s, o, rfl, v, hv, hneq⟩)
    exact this (by simpa [CDFA.run, List.foldl_append] using ho')
  refine ⟨v, hv, ?_⟩
  show o ∈ F.c v
  rw [hc v, ← hoc]; rfl

/-- **Theorem C(i), machine-checked.** For an SSO filter with single-coloured vertices and any
`k ≥ 2`: `F` has a deterministic simulator with `≤ k` states iff the two (disjoint) NFA
languages of `sepOf F col` are separated by a complete DFA with `≤ k` states. -/
theorem pfdm_iff_sep [Nonempty C] (hc : SingleColour F col) (hsso : SSO F col) {k : ℕ}
    (hk : 2 ≤ k) : PFDMDec F.toSpec k ↔ SepDec (sepOf F col) k :=
  ⟨sep_of_pfdm F col hc hsso hk, pfdm_of_sep F col hc⟩

end Pfdm

#print axioms Pfdm.pfdm_iff_sep
#print axioms Pfdm.sep_disjoint
