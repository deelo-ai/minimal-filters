import Mathlib.Data.Fintype.Option
import Pfdm.Filter
import Pfdm.Upper
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Order.Lattice.Nat

/-!
# SSO filters: simulators are exactly closed monochromatic covers

Track `sso-hard`, Lemmas 2.1-2.3 of `README.md`, machine-checked on top of the
definitions of `Pfdm/Filter.lean` (Zhang-Shell filters, union semantics, output simulation,
`PFDMDec`).

Setting: every vertex has one colour (`F.c v = {col v}`), and `F` is
*string single output* (SSO): every reached set `V_F(s)` is monochromatic.

* `sso_pfdmDec_iff_cover` : `PFDMDec F.toSpec k` iff there is a family of at most `k`
  monochromatic vertex sets `W i`, one containing `V0`, closed under successors
  (`post (W i) y ⊆ W (h i y)`).
* `cover_no_conflict` : no member of a closed monochromatic cover contains two
  conflicting vertices.
* `cover_index_ne_of_conflict` : if `V_F(s)` and `V_F(t)` conflict, then in every closed
  cover the indices reached by `s` and `t` differ (the fooling-set argument used for the
  rigid clique `K` of the reduction).
-/

namespace Pfdm

open Filter

variable {V Y C : Type*}

/-- A closed monochromatic cover of `F` with index type `ι`. -/
structure ClosedCover (F : Filter V Y C) (col : V → C) (ι : Type*) where
  W : ι → Set V
  i0 : ι
  h : ι → Y → ι
  o : ι → C
  init : F.V0 ⊆ W i0
  mono : ∀ i, ∀ v ∈ W i, col v = o i
  closed : ∀ i y, F.post (W i) y ⊆ W (h i y)

namespace ClosedCover

variable {F : Filter V Y C} {col : V → C} {ι : Type*} (K : ClosedCover F col ι)

/-- The index reached by a string. -/
def idx : ι → List Y → ι
  | i, [] => i
  | i, y :: s => idx (K.h i y) s

theorem reaches_mem {s : List Y} : ∀ {i : ι} {v w : V}, v ∈ K.W i → F.Reaches v s w →
    w ∈ K.W (K.idx i s) := by
  induction s with
  | nil =>
    intro i v w hv hr
    rw [reaches_nil_iff] at hr
    subst hr
    exact hv
  | cons y s ih =>
    intro i v w hv hr
    obtain ⟨v', hy, hr'⟩ := reaches_cons_iff.mp hr
    have : v' ∈ K.W (K.h i y) := K.closed i y ⟨v, hv, hy⟩
    exact ih this hr'

theorem reach_subset (s : List Y) : F.reach s ⊆ K.W (K.idx K.i0 s) := by
  rintro w ⟨v, hv, hr⟩
  exact K.reaches_mem (K.init hv) hr

/-- The deterministic filter of a closed cover. -/
def toDet : DetFilter ι Y C where
  init := K.i0
  δ i y := some (K.h i y)
  c i := {K.o i}
  c_nonempty i := ⟨K.o i, rfl⟩

theorem toDet_run (i : ι) (s : List Y) : K.toDet.run i s = some (K.idx i s) := by
  induction s generalizing i with
  | nil => rfl
  | cons y s ih =>
    simp only [DetFilter.run_cons, idx]
    exact ih (K.h i y)

end ClosedCover

/-- Vertices `u, v` *conflict* if one string leads them to vertices of different colours. -/
def Conflict (F : Filter V Y C) (col : V → C) (u v : V) : Prop :=
  ∃ s u' v', F.Reaches u s u' ∧ F.Reaches v s v' ∧ col u' ≠ col v'

/-- **Lemma 2.2.** No member of a closed monochromatic cover contains two conflicting vertices. -/
theorem cover_no_conflict {F : Filter V Y C} {col : V → C} {ι : Type*}
    (K : ClosedCover F col ι) (i : ι) {u v : V} (hu : u ∈ K.W i) (hv : v ∈ K.W i) :
    ¬ Conflict F col u v := by
  rintro ⟨s, u', v', hu', hv', hne⟩
  have h1 := K.mono _ u' (K.reaches_mem hu hu')
  have h2 := K.mono _ v' (K.reaches_mem hv hv')
  exact hne (h1.trans h2.symm)

/-- **Fooling sets.** If some vertex of `V_F(s)` conflicts with some vertex of `V_F(t)`,
then `s` and `t` reach different members of every closed cover. -/
theorem cover_index_ne_of_conflict {F : Filter V Y C} {col : V → C} {ι : Type*}
    (K : ClosedCover F col ι) {s t : List Y} {u v : V} (hu : u ∈ F.reach s)
    (hv : v ∈ F.reach t) (hc : Conflict F col u v) :
    K.idx K.i0 s ≠ K.idx K.i0 t := by
  intro heq
  apply cover_no_conflict K (K.idx K.i0 s) (K.reach_subset s hu) _ hc
  rw [heq]
  exact K.reach_subset t hv

/-- `F` gives every vertex exactly the colour `col v`. -/
def SingleColour (F : Filter V Y C) (col : V → C) : Prop := ∀ v, F.c v = {col v}

/-- `F` is string single output (SSO): every reached set is monochromatic. -/
def SSO (F : Filter V Y C) (col : V → C) : Prop :=
  ∀ s, ∀ u ∈ F.reach s, ∀ v ∈ F.reach s, col u = col v

/-- **Lemma 2.3** (no SSO needed). A closed monochromatic cover with at most `k` members
gives a deterministic simulator with at most `k` states. -/
theorem pfdmDec_of_cover (F : Filter V Y C) (col : V → C) (hc : SingleColour F col) (k : ℕ) :
    (∃ (ι : Type) (_ : Fintype ι), Fintype.card ι ≤ k ∧ Nonempty (ClosedCover F col ι)) →
      PFDMDec F.toSpec k := by
  rintro ⟨ι, hfin, hcard, ⟨K⟩⟩
  refine ⟨ι, hfin, K.toDet.toFilter, K.toDet.toFilter_isDeterministic, hcard, ?_⟩
  rw [DetFilter.toFilter_simulates_iff]
  intro s hs
  refine ⟨K.idx K.i0 s, K.toDet_run K.i0 s, ?_⟩
  obtain ⟨v, hv⟩ := hs
  intro o ho
  have ho' : o = K.o (K.idx K.i0 s) := ho
  refine ⟨v, hv, ?_⟩
  rw [hc v, Set.mem_singleton_iff, ho']
  exact (K.mono _ v (K.reach_subset s hv)).symm


/-- **Lemmas 2.1 and 2.3.** For an SSO filter with single-coloured vertices, a deterministic
simulator with at most `k` states exists iff a closed monochromatic cover with at most `k`
members exists. -/
theorem sso_pfdmDec_iff_cover (F : Filter V Y C) (col : V → C) (hc : SingleColour F col)
    (hsso : SSO F col) (k : ℕ) :
    PFDMDec F.toSpec k ↔
      ∃ (ι : Type) (_ : Fintype ι), Fintype.card ι ≤ k ∧ Nonempty (ClosedCover F col ι) := by
  classical
  constructor
  · rintro ⟨V', hfin, F', hdet, hcard, hsim⟩
    obtain ⟨⟨q0, hq0⟩, hdet2⟩ := hdet
    have hdet : F'.IsDeterministic := ⟨⟨q0, hq0⟩, hdet2⟩
    -- the cover sets W q
    let W : V' → Set V := fun q => {v | ∃ s, v ∈ F.reach s ∧ q ∈ F'.reach s}
    let h : V' → Y → V' := fun q y =>
      if hq : ∃ q', y ∈ F'.τ q q' then hq.choose else q
    let o : V' → C := fun q => (F'.c_nonempty q).some
    refine ⟨V', hfin, hcard, ⟨⟨W, q0, h, o, ?_, ?_, ?_⟩⟩⟩
    · intro v hv
      refine ⟨[], ⟨v, hv, Reaches.nil v⟩, ⟨q0, by rw [hq0]; rfl, Reaches.nil q0⟩⟩
    · rintro q v ⟨s, hvs, hqs⟩
      have hsL : s ∈ F.L := ⟨v, hvs⟩
      have hoq : o q ∈ F'.out s := ⟨q, hqs, (F'.c_nonempty q).some_mem⟩
      obtain ⟨u, hu, hou⟩ := hsim.2 s hsL hoq
      rw [hc u, Set.mem_singleton_iff] at hou
      rw [hou]
      exact hsso s v hvs u hu
    · rintro q y w ⟨v, ⟨s, hvs, hqs⟩, hy⟩
      have hw : w ∈ F.reach (s ++ [y]) := by
        rw [reach_concat]; exact ⟨v, hvs, hy⟩
      obtain ⟨q'', hq''⟩ := hsim.1 ⟨w, hw⟩
      have hq''2 : q'' ∈ F'.post (F'.reach s) y := by
        rw [← reach_concat]; exact hq''
      obtain ⟨q1, hq1, hyq⟩ := hq''2
      have hq1q : q1 = q := hdet.reach_subsingleton s hq1 hqs
      subst hq1q
      have hex : ∃ q', y ∈ F'.τ q1 q' := ⟨q'', hyq⟩
      have hhq : h q1 y = hex.choose := dite_eq_left hex
      have hch : hex.choose = q'' := by
        by_contra hne
        have := hdet.2 q1 hex.choose q'' hne
        have hmem : y ∈ F'.τ q1 hex.choose ∩ F'.τ q1 q'' := ⟨hex.choose_spec, hyq⟩
        rw [this] at hmem
        exact hmem
      refine ⟨s ++ [y], hw, ?_⟩
      show h q1 y ∈ F'.reach (s ++ [y])
      rw [hhq, hch]; exact hq''
  · exact pfdmDec_of_cover F col hc k

end Pfdm

/-! ## SSO colour compression (Lemma 7.1) -/

namespace Pfdm

open Filter

variable {V Y C : Type*} [DecidableEq C]

/-- The two-colour filter `F²`. -/
def F2 (F : Filter V Y C) (col : V → C) : Filter (V ⊕ Bool) (Y ⊕ C) Bool where
  V0 := Sum.inl '' F.V0
  τ
    | .inl v, .inl w => Sum.inl '' F.τ v w
    | .inl v, .inr b => {y | ∃ κ, y = Sum.inr κ ∧ decide (col v = κ) = b}
    | .inr _, _ => ∅
  c
    | .inl _ => {false}
    | .inr b => {b}
  c_nonempty
    | .inl _ => ⟨false, rfl⟩
    | .inr b => ⟨b, rfl⟩

variable {F : Filter V Y C} {col : V → C}

theorem F2_reaches_inl {s : List Y} : ∀ {v w : V},
    (F2 F col).Reaches (.inl v) (s.map Sum.inl) (.inl w) ↔ F.Reaches v s w := by
  induction s with
  | nil =>
    intro v w
    simp only [List.map_nil, reaches_nil_iff, Sum.inl.injEq]
  | cons y s ih =>
    intro v w
    simp only [List.map_cons, reaches_cons_iff]
    constructor
    · rintro ⟨x, hx, hr⟩
      cases x with
      | inl x =>
        obtain ⟨y', hy', hyy⟩ := hx
        cases hyy
        exact ⟨x, hy', ih.mp hr⟩
      | inr b =>
        obtain ⟨κ, hκ, -⟩ := hx
        cases hκ
    · rintro ⟨x, hx, hr⟩
      exact ⟨.inl x, ⟨y, hx, rfl⟩, ih.mpr hr⟩

/-- From `inl` vertices, an all-`inl` string only reaches `inl` vertices. -/
theorem F2_reaches_inl_target {s : List Y} : ∀ {v : V} {w : V ⊕ Bool},
    (F2 F col).Reaches (.inl v) (s.map Sum.inl) w → ∃ w', w = .inl w' := by
  induction s with
  | nil =>
    intro v w h
    rw [List.map_nil, reaches_nil_iff] at h
    exact ⟨v, h⟩
  | cons y s ih =>
    intro v w h
    rw [List.map_cons, reaches_cons_iff] at h
    obtain ⟨x, hx, hr⟩ := h
    cases x with
    | inl x => exact ih hr
    | inr b =>
      obtain ⟨κ, hκ, -⟩ := hx
      cases hκ

theorem F2_reach_map (s : List Y) :
    (F2 F col).reach (s.map Sum.inl) = Sum.inl '' F.reach s := by
  ext w
  constructor
  · rintro ⟨v0, hv0, hr⟩
    obtain ⟨v, hv, rfl⟩ := hv0
    obtain ⟨w', rfl⟩ := F2_reaches_inl_target hr
    exact ⟨w', ⟨v, hv, F2_reaches_inl.mp hr⟩, rfl⟩
  · rintro ⟨w', ⟨v, hv, hr⟩, rfl⟩
    exact ⟨.inl v, ⟨v, hv, rfl⟩, F2_reaches_inl.mpr hr⟩

theorem F2_reach_probe (s : List Y) (κ : C) (w : V ⊕ Bool) :
    w ∈ (F2 F col).reach (s.map Sum.inl ++ [Sum.inr κ]) ↔
      ∃ v ∈ F.reach s, w = .inr (decide (col v = κ)) := by
  rw [reach_concat, F2_reach_map]
  constructor
  · rintro ⟨x, ⟨v, hv, rfl⟩, hx⟩
    cases w with
    | inl w =>
      obtain ⟨y', -, hy'⟩ := hx
      cases hy'
    | inr b =>
      obtain ⟨κ', hκ', hb⟩ := hx
      cases hκ'
      exact ⟨v, hv, by rw [hb]⟩
  · rintro ⟨v, hv, rfl⟩
    exact ⟨.inl v, ⟨v, hv, rfl⟩, ⟨κ, rfl, rfl⟩⟩

/-! ### Upper bound -/

theorem compress_upper (hc : SingleColour F col) (hsso : SSO F col) {k : ℕ}
    (h : PFDMDec F.toSpec k) : PFDMDec (F2 F col).toSpec (k + 1) := by
  classical
  obtain ⟨ι, hfin, hcard, ⟨K⟩⟩ := (sso_pfdmDec_iff_cover F col hc hsso k).mp h
  have hc2 : SingleColour (F2 F col) (fun x => match x with | .inl _ => false | .inr b => b) := by
    intro x; cases x <;> rfl
  refine (pfdmDec_of_cover (F2 F col) _ hc2 (k + 1)) ?_
  refine ⟨Option ι, inferInstance, by rw [Fintype.card_option]; omega, ⟨?_⟩⟩
  exact
    { W := fun j => match j with
        | some i => (Sum.inl '' K.W i) ∪ {Sum.inr false}
        | none => {Sum.inr true}
      i0 := some K.i0
      h := fun j y => match j, y with
        | some i, .inl y => some (K.h i y)
        | some i, .inr κ => if κ = K.o i then none else some i
        | none, _ => none
      o := fun j => match j with
        | some _ => false
        | none => true
      init := by
        rintro x ⟨v, hv, rfl⟩
        exact Or.inl ⟨v, K.init hv, rfl⟩
      mono := by
        rintro (_ | i) x hx
        · rw [Set.mem_singleton_iff] at hx; subst hx; rfl
        · rcases hx with ⟨v, -, rfl⟩ | hx
          · rfl
          · rw [Set.mem_singleton_iff] at hx; subst hx; rfl
      closed := by
        rintro (_ | i) y x ⟨u, hu, hy⟩
        · rw [Set.mem_singleton_iff] at hu; subst hu
          exact absurd hy (Set.notMem_empty _)
        · rcases hu with ⟨v, hv, rfl⟩ | hu
          · cases y with
            | inl y =>
              cases x with
              | inl w =>
                obtain ⟨y', hy', hyy⟩ := hy
                cases hyy
                exact Or.inl ⟨w, K.closed i y ⟨v, hv, hy'⟩, rfl⟩
              | inr b =>
                obtain ⟨κ, hκ, -⟩ := hy
                cases hκ
            | inr κ =>
              cases x with
              | inl w =>
                obtain ⟨y', -, hyy⟩ := hy
                cases hyy
              | inr b =>
                obtain ⟨κ', hκ', hb⟩ := hy
                cases hκ'
                have hcv : col v = K.o i := K.mono i v hv
                by_cases hk : κ = K.o i
                · simp only [hk, ite_true]
                  rw [← hb, hk, hcv]; simp
                · simp only [hk, ite_false]
                  right
                  rw [Set.mem_singleton_iff, ← hb, hcv]
                  simp [Ne.symm hk]
          · rw [Set.mem_singleton_iff] at hu; subst hu
            exact absurd hy (Set.notMem_empty _) }

/-! ### `F²` is SSO -/

/-- The colour function of `F²`. -/
def col2 : V ⊕ Bool → Bool
  | .inl _ => false
  | .inr b => b

theorem F2_singleColour : SingleColour (F2 F col) col2 := by
  intro x; cases x <;> rfl

theorem F2_reaches_from_inr {b : Bool} {s2 : List (Y ⊕ C)} {w : V ⊕ Bool}
    (h : (F2 F col).Reaches (.inr b) s2 w) : s2 = [] := by
  cases h with
  | nil => rfl
  | cons hy _ => exact absurd hy (Set.notMem_empty _)

theorem F2_shape_inl {s2 : List (Y ⊕ C)} : ∀ {v w : V},
    (F2 F col).Reaches (.inl v) s2 (.inl w) → ∃ s : List Y, s2 = s.map Sum.inl := by
  induction s2 with
  | nil => intro v w _; exact ⟨[], rfl⟩
  | cons y s2 ih =>
    intro v w h
    obtain ⟨x, hx, hr⟩ := reaches_cons_iff.mp h
    cases x with
    | inl x =>
      obtain ⟨y', -, rfl⟩ := hx
      obtain ⟨s, rfl⟩ := ih hr
      exact ⟨y' :: s, rfl⟩
    | inr b =>
      have := F2_reaches_from_inr hr
      subst this
      rw [reaches_nil_iff] at hr
      cases hr

theorem F2_shape_inr {s2 : List (Y ⊕ C)} : ∀ {v : V} {b : Bool},
    (F2 F col).Reaches (.inl v) s2 (.inr b) →
      ∃ (s : List Y) (κ : C), s2 = s.map Sum.inl ++ [Sum.inr κ] := by
  induction s2 with
  | nil =>
    intro v b h
    rw [reaches_nil_iff] at h
    cases h
  | cons y s2 ih =>
    intro v b h
    obtain ⟨x, hx, hr⟩ := reaches_cons_iff.mp h
    cases x with
    | inl x =>
      obtain ⟨y', -, rfl⟩ := hx
      obtain ⟨s, κ, rfl⟩ := ih hr
      exact ⟨y' :: s, κ, rfl⟩
    | inr b' =>
      obtain ⟨κ, rfl, -⟩ := hx
      have := F2_reaches_from_inr hr
      subst this
      exact ⟨[], κ, rfl⟩

omit [DecidableEq C] in
theorem map_inl_ne_probe (s s' : List Y) (κ : C) :
    s.map (Sum.inl : Y → Y ⊕ C) ≠ s'.map Sum.inl ++ [Sum.inr κ] := by
  intro h
  have : (Sum.inr κ : Y ⊕ C) ∈ s.map Sum.inl := by rw [h]; simp
  simp at this

omit [DecidableEq C] in
theorem probe_inj {s s' : List Y} {κ κ' : C}
    (h : s.map (Sum.inl : Y → Y ⊕ C) ++ [Sum.inr κ] = s'.map Sum.inl ++ [Sum.inr κ']) :
    s = s' ∧ κ = κ' := by
  obtain ⟨h1, h2⟩ := List.append_inj' h rfl
  refine ⟨List.map_injective_iff.mpr Sum.inl_injective h1, ?_⟩
  simpa using h2

theorem F2_sso (hsso : SSO F col) : SSO (F2 F col) col2 := by
  intro s2 x hx z hz
  obtain ⟨x0, ⟨v0, hv0, rfl⟩, hrx⟩ := hx
  obtain ⟨z0, ⟨u0, hu0, rfl⟩, hrz⟩ := hz
  have hx' : x ∈ (F2 F col).reach s2 := ⟨_, ⟨v0, hv0, rfl⟩, hrx⟩
  cases x with
  | inl x =>
    cases z with
    | inl z => rfl
    | inr b =>
      obtain ⟨s, rfl⟩ := F2_shape_inl hrx
      obtain ⟨s', κ, h⟩ := F2_shape_inr hrz
      exact absurd h (map_inl_ne_probe s s' κ)
  | inr b =>
    cases z with
    | inl z =>
      obtain ⟨s, rfl⟩ := F2_shape_inl hrz
      obtain ⟨s', κ, h⟩ := F2_shape_inr hrx
      exact absurd h (map_inl_ne_probe s s' κ)
    | inr b' =>
      obtain ⟨s, κ, rfl⟩ := F2_shape_inr hrx
      have hz' : (Sum.inr b' : V ⊕ Bool) ∈ (F2 F col).reach (s.map Sum.inl ++ [Sum.inr κ]) :=
        ⟨_, ⟨u0, hu0, rfl⟩, hrz⟩
      obtain ⟨v1, hv1, e1⟩ := (F2_reach_probe s κ _).mp hx'
      obtain ⟨v2, hv2, e2⟩ := (F2_reach_probe s κ _).mp hz'
      have hc : col v1 = col v2 := hsso s v1 hv1 v2 hv2
      simp only [col2, Sum.inr.injEq] at e1 e2 ⊢
      rw [e1, e2, hc]

/-! ### Lower bound -/

theorem compress_lower (hc : SingleColour F col) (hsso : SSO F col) (h0 : F.V0.Nonempty)
    {k : ℕ} (h : PFDMDec (F2 F col).toSpec (k + 1)) : PFDMDec F.toSpec k := by
  classical
  obtain ⟨ι2, hfin, hcard, ⟨K⟩⟩ :=
    (sso_pfdmDec_iff_cover (F2 F col) col2 F2_singleColour (F2_sso hsso) (k + 1)).mp h
  obtain ⟨v0, hv0⟩ := h0
  let jstar := K.idx K.i0 [Sum.inr (col v0)]
  have hone : (Sum.inr true : V ⊕ Bool) ∈ K.W jstar := by
    apply K.reach_subset
    have := (F2_reach_probe (F := F) (col := col) [] (col v0) (Sum.inr true)).mpr
      ⟨v0, ⟨v0, hv0, Reaches.nil v0⟩, by simp⟩
    simpa using this
  have hostar : K.o jstar = true := (K.mono jstar _ hone).symm
  -- no member containing an old vertex is `jstar`
  have hne : ∀ j v, (Sum.inl v : V ⊕ Bool) ∈ K.W j → j ≠ jstar := by
    rintro j v hv rfl
    have := K.mono jstar _ hv
    rw [hostar] at this
    exact absurd this (by simp [col2])
  have hi0 : K.i0 ≠ jstar := hne K.i0 v0 (K.init ⟨v0, hv0, rfl⟩)
  let ι := {j : ι2 // j ≠ jstar}
  let W : ι → Set V := fun j => {v | (Sum.inl v : V ⊕ Bool) ∈ K.W j.1}
  let hh : ι → Y → ι := fun j y =>
    if hy : K.h j.1 (Sum.inl y) ≠ jstar then ⟨_, hy⟩ else ⟨K.i0, hi0⟩
  let o : ι → C := fun j =>
    if hκ : ∃ κ, K.o (K.h j.1 (Sum.inr κ)) = true then hκ.choose else col v0
  -- the colour of a member is detected by probes
  have hprobe : ∀ (j : ι2) v κ, (Sum.inl v : V ⊕ Bool) ∈ K.W j →
      (K.o (K.h j (Sum.inr κ)) = true ↔ col v = κ) := by
    intro j v κ hv
    have hmem : (Sum.inr (decide (col v = κ)) : V ⊕ Bool) ∈ K.W (K.h j (Sum.inr κ)) :=
      K.closed j _ ⟨Sum.inl v, hv, ⟨κ, rfl, rfl⟩⟩
    have := K.mono _ _ hmem
    simp only [col2] at this
    rw [← this]
    simp
  refine pfdmDec_of_cover F col hc k ⟨ι, inferInstance, ?_, ⟨⟨W, ⟨K.i0, hi0⟩, hh, o, ?_, ?_, ?_⟩⟩⟩
  · have : Fintype.card ι < Fintype.card ι2 :=
      Fintype.card_subtype_lt (p := fun j => j ≠ jstar) (x := jstar) (by simp)
    omega
  · intro v hv
    exact K.init ⟨v, hv, rfl⟩
  · rintro ⟨j, hj⟩ v hv
    have hex : ∃ κ, K.o (K.h j (Sum.inr κ)) = true := ⟨col v, (hprobe j v _ hv).mpr rfl⟩
    show col v = (if hκ : ∃ κ, K.o (K.h j (Sum.inr κ)) = true then hκ.choose else col v0)
    rw [dif_pos hex]
    exact (hprobe j v _ hv).mp hex.choose_spec
  · rintro ⟨j, hj⟩ y w ⟨v, hv, hy⟩
    have hw : (Sum.inl w : V ⊕ Bool) ∈ K.W (K.h j (Sum.inl y)) :=
      K.closed j _ ⟨Sum.inl v, hv, ⟨y, hy, rfl⟩⟩
    have hne' := hne _ w hw
    show (Sum.inl w : V ⊕ Bool) ∈ K.W (hh ⟨j, hj⟩ y).1
    simp only [hh, dif_pos hne']
    exact hw

/-- **Lemma 7.1** (machine-checked): `min(F²) = min(F) + 1`, as two implications. -/
theorem compress_iff (hc : SingleColour F col) (hsso : SSO F col) (h0 : F.V0.Nonempty) (k : ℕ) :
    PFDMDec (F2 F col).toSpec (k + 1) ↔ PFDMDec F.toSpec k :=
  ⟨compress_lower hc hsso h0, compress_upper hc hsso⟩

end Pfdm

#print axioms Pfdm.sso_pfdmDec_iff_cover
#print axioms Pfdm.cover_no_conflict
#print axioms Pfdm.cover_index_ne_of_conflict
#print axioms Pfdm.F2_sso
#print axioms Pfdm.compress_iff


/-!
# The exact alphabet reduction `Bin(G)` (Theorem `thm:B` of `paper/pfdm.tex`)

Track `lean-bin`. Built on the definitions of `Pfdm/Filter.lean` (`Filter`, `reach`, `out`,
`Simulates`, `PFDMDec`), so it composes with the existing development.

Setting. `G : Filter V Y C`, an injective enumeration `e : Y → Fin n` of the observations
with `n ≥ 1` (in the paper `n = |Y|` and `e` is a bijection; we allow any injection), and two
colours `γ0 ≠ γ1`. Put `m := n + 1`. The filter `bin G e γ0 γ1` over the alphabet `{a, b}` has
vertices `[v, ι, j]` (`v ∈ V`, copy flag `ι : Bool`, phase `j : Fin (n+1)`) plus `X`, `X'`,
encoded as the type `(V × Bool × Fin (n+1)) ⊕ Bool` with `X = inr false`, `X' = inr true`.
Its transitions are literally (B1)-(B4) of Construction `con:bin`.

Main results:
* `Bin.bin_upper`  : `PFDMDec G k → PFDMDec (Bin G) ((n+1) k + 1)`           (Lemma `lem:bin-upper`)
* `Bin.bin_lower`  : `PFDMDec (Bin G) N → PFDMDec G ((N-1)/(n+1))`            (Lemmas `lem:bin-phases`,
                                                                               `lem:bin-extract`)
* `Bin.bin_iff`    : `PFDMDec (Bin G) ((n+1) k + 1) ↔ PFDMDec G k`
* `Bin.bin_pfdmDec_iff` : `PFDMDec (Bin G) N ↔ 1 ≤ N ∧ PFDMDec G ((N-1)/(n+1))` for every `N`
* `Bin.minStates_bin` : `minStates (Bin G) = (n+1) * minStates G + 1` whenever `G` has some
  deterministic simulator, and `Bin.minStates_binFin` : the literal identity
  `min(Bin(G)) = (|Y|+1) * min(G) + 1` for finite `V`, `Y` with `V₀ ≠ ∅`, `Y ≠ ∅`.
-/

namespace Pfdm

open Filter

namespace Bin

/-- The binary observation alphabet `{a, b}`. -/
inductive Bit
  | a
  | b
  deriving DecidableEq

open Bit

/-- Vertices of `Bin(G)`: `[v, ι, j]` is `inl (v, ι, j)`; `X = inr false`, `X' = inr true`. -/
abbrev BV (V : Type*) (n : ℕ) := (V × Bool × Fin (n + 1)) ⊕ Bool

variable {V : Type*} {Y C : Type*}
variable (G : Filter V Y C) {n : ℕ} (e : Y → Fin n) (γ0 γ1 : C)

/-- The transitions (B1)-(B4) of Construction `con:bin`, and no others. -/
def τB : BV V n → BV V n → Set Bit
  | .inl (v, ι, j), .inl (w, ι', j') =>
      {x | (x = a ∧ w = v ∧ ι' = ι ∧ j'.val = j.val + 1)                          -- (B1)
        ∨ (x = b ∧ ι' = false ∧ j'.val = 0 ∧ ∃ y, (e y).val = j.val ∧ y ∈ G.τ v w)  -- (B3)
        ∨ (x = b ∧ ι = false ∧ j.val = n ∧ w = v ∧ ι' = true ∧ j'.val = 0)}       -- (B4)
  | .inl (_, _, j), .inr false => {x | x = a ∧ j.val = n}                          -- (B2)
  | .inr false, .inr true => {a}                                                   -- (B2)
  | _, _ => ∅

/-- The colours: `c(v)` at phase `0`, `{γ0}` at phases `1..n`, `{γ1}` at `X, X'`. -/
def cB : BV V n → Set C
  | .inl (v, _, j) => if j.val = 0 then G.c v else {γ0}
  | .inr _ => {γ1}

/-- The phase set `{[v, ι, j] : v ∈ R}` (empty if `j > n`). -/
def S (R : Set V) (ι : Bool) (j : ℕ) : Set (BV V n) :=
  {u | ∃ v ∈ R, ∃ h : j < n + 1, u = .inl (v, ι, ⟨j, h⟩)}

/-- The filter `Bin(G)` of Construction `con:bin`. -/
def bin : Filter (BV V n) Bit C where
  V0 := S G.V0 false 0
  τ := τB G e
  c := cB G γ0 γ1
  c_nonempty u := by
    rcases u with ⟨v, ι, j⟩ | x
    · by_cases hj : j.val = 0
      · simp only [cB, hj, ite_true]; exact G.c_nonempty v
      · simp only [cB, hj, ite_false]; exact Set.singleton_nonempty _
    · exact Set.singleton_nonempty _

/-- `X`. -/
abbrev vX : BV V n := .inr false
/-- `X'`. -/
abbrev vX' : BV V n := .inr true

/-- The vertex count `|V^B| = 2 m |V| + 2`. -/
theorem card_BV [Fintype V] : Fintype.card (BV V n) = 2 * (n + 1) * Fintype.card V + 2 := by
  simp [Fintype.card_sum, Fintype.card_prod]
  ring

variable {G e γ0 γ1}

theorem S_empty (ι : Bool) (j : ℕ) : (S (n := n) (∅ : Set V) ι j) = ∅ := by
  ext u; simp [S]

theorem S_nonempty {R : Set V} (hR : R.Nonempty) (ι : Bool) {j : ℕ} (hj : j ≤ n) :
    (S (n := n) R ι j).Nonempty := by
  obtain ⟨v, hv⟩ := hR
  exact ⟨_, v, hv, by omega, rfl⟩

theorem mem_post_S {R : Set V} {ι : Bool} {j : ℕ} {x : Bit} {u : BV V n} :
    u ∈ (bin G e γ0 γ1).post (S R ι j) x ↔
      ∃ v ∈ R, ∃ h : j < n + 1, x ∈ τB G e (.inl (v, ι, ⟨j, h⟩)) u := by
  constructor
  · rintro ⟨_, ⟨v, hv, h, rfl⟩, hx⟩
    exact ⟨v, hv, h, hx⟩
  · rintro ⟨v, hv, h, hx⟩
    exact ⟨_, ⟨v, hv, h, rfl⟩, hx⟩

/-- (B1) -/
theorem post_S_a {R : Set V} {ι : Bool} {j : ℕ} (hj : j < n) :
    (bin G e γ0 γ1).post (S R ι j) a = S R ι (j + 1) := by
  ext u
  rw [mem_post_S]
  constructor
  · rintro ⟨v, hv, h, hx⟩
    rcases u with ⟨w, ι', j'⟩ | (_ | _)
    · simp only [τB, Set.mem_ofPred_eq, reduceCtorEq, false_and, or_false] at hx
      obtain ⟨-, rfl, rfl, hj'⟩ := hx
      refine ⟨w, hv, by omega, ?_⟩
      congr
      exact Fin.ext hj'
    · simp only [τB, Set.mem_ofPred_eq, true_and] at hx; omega
    · simp [τB] at hx
  · rintro ⟨v, hv, h, rfl⟩
    exact ⟨v, hv, by omega, by simp [τB]⟩

/-- (B2), first half -/
theorem post_S_a_last {R : Set V} {ι : Bool} (hR : R.Nonempty) :
    (bin G e γ0 γ1).post (S R ι n) a = {vX} := by
  ext u
  rw [mem_post_S, Set.mem_singleton_iff]
  constructor
  · rintro ⟨v, hv, h, hx⟩
    rcases u with ⟨w, ι', j'⟩ | (_ | _)
    · simp only [τB, Set.mem_ofPred_eq, reduceCtorEq, false_and, or_false] at hx
      obtain ⟨-, -, -, hj'⟩ := hx
      have := j'.isLt; omega
    · rfl
    · simp [τB] at hx
  · rintro rfl
    obtain ⟨v, hv⟩ := hR
    exact ⟨v, hv, by omega, by simp [τB]⟩

/-- (B2), second half -/
theorem post_X_a : (bin G e γ0 γ1).post {vX} a = {vX'} := by
  ext u
  simp only [Filter.post, Set.mem_singleton_iff, exists_eq_left, Set.mem_ofPred_eq]
  rcases u with ⟨w, ι', j'⟩ | (_ | _) <;> simp [bin, τB]

theorem post_X_b : (bin G e γ0 γ1).post {vX} b = ∅ := by
  ext u
  simp only [Filter.post, Set.mem_singleton_iff, exists_eq_left, Set.mem_ofPred_eq]
  rcases u with ⟨w, ι', j'⟩ | (_ | _) <;> simp [bin, τB]

theorem post_X' (x : Bit) : (bin G e γ0 γ1).post {vX'} x = ∅ := by
  ext u
  simp only [Filter.post, Set.mem_singleton_iff, exists_eq_left, Set.mem_ofPred_eq]
  rcases u with ⟨w, ι', j'⟩ | (_ | _) <;> simp [bin, τB]

/-- (B3): reading the `b` of the code word `a^{e y} b` of `y`. -/
theorem post_S_b_code (he : Function.Injective e) {R : Set V} {ι : Bool} (y : Y) :
    (bin G e γ0 γ1).post (S R ι (e y).val) b = S (G.post R y) false 0 := by
  ext u
  rw [mem_post_S]
  constructor
  · rintro ⟨v, hv, h, hx⟩
    rcases u with ⟨w, ι', j'⟩ | (_ | _)
    · simp only [τB, Set.mem_ofPred_eq, reduceCtorEq, false_and, true_and, false_or] at hx
      rcases hx with ⟨rfl, hj', y', hy', hτ⟩ | ⟨-, hn, -⟩
      · have : y' = y := he (Fin.ext hy')
        subst this
        exact ⟨w, ⟨v, hv, hτ⟩, by omega, by congr; exact Fin.ext hj'⟩
      · have := (e y).isLt; omega
    · simp [τB] at hx
    · simp [τB] at hx
  · rintro ⟨w, ⟨v, hv, hτ⟩, h, rfl⟩
    refine ⟨v, hv, by have := (e y).isLt; omega, ?_⟩
    simp only [τB, Set.mem_ofPred_eq]
    right; left
    exact ⟨trivial, trivial, trivial, y, rfl, hτ⟩

/-- At a phase `j < n` that codes no observation, `b` crashes. -/
theorem post_S_b_none {R : Set V} {ι : Bool} {j : ℕ} (hj : j < n) (hno : ∀ y, (e y).val ≠ j) :
    (bin G e γ0 γ1).post (S R ι j) b = ∅ := by
  refine Set.eq_empty_iff_forall_notMem.mpr fun u hu => ?_
  obtain ⟨v, _, h, hx⟩ := mem_post_S.mp hu
  rcases u with ⟨w, ι', j'⟩ | (_ | _)
  · simp only [τB, Set.mem_ofPred_eq, reduceCtorEq, false_and, true_and, false_or] at hx
    rcases hx with ⟨-, -, y', hy', -⟩ | ⟨-, hn, -⟩
    · exact hno y' hy'
    · omega
  · simp [τB] at hx
  · simp [τB] at hx

/-- (B4): the pause. -/
theorem post_S_b_pause {R : Set V} :
    (bin G e γ0 γ1).post (S R false n) b = S R true 0 := by
  ext u
  rw [mem_post_S]
  constructor
  · rintro ⟨v, hv, h, hx⟩
    rcases u with ⟨w, ι', j'⟩ | (_ | _)
    · simp only [τB, Set.mem_ofPred_eq, reduceCtorEq, false_and, true_and, false_or] at hx
      rcases hx with ⟨-, -, y', hy', -⟩ | ⟨rfl, rfl, hj'⟩
      · have := (e y').isLt; omega
      · exact ⟨w, hv, by omega, by congr; exact Fin.ext hj'⟩
    · simp [τB] at hx
    · simp [τB] at hx
  · rintro ⟨v, hv, h, rfl⟩
    exact ⟨v, hv, by omega, by simp [τB]⟩

/-- Two pauses in a row crash. -/
theorem post_S_b_pause_true {R : Set V} :
    (bin G e γ0 γ1).post (S R true n) b = ∅ := by
  refine Set.eq_empty_iff_forall_notMem.mpr fun u hu => ?_
  obtain ⟨v, _, h, hx⟩ := mem_post_S.mp hu
  rcases u with ⟨w, ι', j'⟩ | (_ | _)
  · simp only [τB, Set.mem_ofPred_eq, reduceCtorEq, false_and, true_and, false_or] at hx
    rcases hx with ⟨-, -, y', hy', -⟩ | hx
    · have := (e y').isLt; omega
    · exact hx
  · simp [τB] at hx
  · simp [τB] at hx

/-! ### Reached sets along code words (Lemma `lem:bin-reach`, the part that is used) -/

open List (replicate)

variable (e) in
/-- `h(ρ̂(s))`: the code of `ρ y₁ ρ y₂ ⋯ ρ y_r`, with `h(ρ) = a^n b` and `h(y) = a^{e y} b`. -/
def code (s : List Y) : List Bit :=
  s.flatMap fun y => replicate n a ++ [b] ++ replicate (e y).val a ++ [b]

@[simp] theorem code_nil : code e [] = [] := rfl

theorem code_concat (s : List Y) (y : Y) :
    code e (s ++ [y]) = code e s ++ (replicate n a ++ [b] ++ replicate (e y).val a ++ [b]) := by
  simp [code]

theorem reach_rep {w : List Bit} {R : Set V} {ι : Bool} {i : ℕ}
    (hw : (bin G e γ0 γ1).reach w = S R ι i) : ∀ {j : ℕ}, i + j ≤ n →
    (bin G e γ0 γ1).reach (w ++ replicate j a) = S R ι (i + j)
  | 0, _ => by simpa using hw
  | j + 1, hj => by
    rw [List.replicate_succ', ← List.append_assoc, reach_concat, reach_rep hw (by omega),
      post_S_a (by omega)]
    rfl

theorem reach_rep0 {w : List Bit} {R : Set V} {ι : Bool}
    (hw : (bin G e γ0 γ1).reach w = S R ι 0) {j : ℕ} (hj : j ≤ n) :
    (bin G e γ0 γ1).reach (w ++ replicate j a) = S R ι j := by
  have := reach_rep hw (j := j) (by omega)
  rwa [Nat.zero_add] at this

theorem reach_repX {w : List Bit} {R : Set V} {ι : Bool} (hR : R.Nonempty)
    (hw : (bin G e γ0 γ1).reach w = S R ι 0) :
    (bin G e γ0 γ1).reach (w ++ replicate (n + 1) a) = {vX} := by
  rw [List.replicate_succ', ← List.append_assoc, reach_concat, reach_rep0 hw le_rfl,
    post_S_a_last hR]

theorem reach_repX' {w : List Bit} {R : Set V} {ι : Bool} (hR : R.Nonempty)
    (hw : (bin G e γ0 γ1).reach w = S R ι 0) :
    (bin G e γ0 γ1).reach (w ++ replicate (n + 2) a) = {vX'} := by
  rw [List.replicate_succ', ← List.append_assoc, reach_concat, reach_repX hR hw, post_X_a]

theorem reach_pause {w : List Bit} {R : Set V} (hw : (bin G e γ0 γ1).reach w = S R false 0) :
    (bin G e γ0 γ1).reach (w ++ replicate n a ++ [b]) = S R true 0 := by
  rw [reach_concat, reach_rep0 hw le_rfl, post_S_b_pause]

theorem reach_obs (he : Function.Injective e) {w : List Bit} {R : Set V} {ι : Bool}
    (hw : (bin G e γ0 γ1).reach w = S R ι 0) (y : Y) :
    (bin G e γ0 γ1).reach (w ++ replicate (e y).val a ++ [b]) = S (G.post R y) false 0 := by
  rw [reach_concat, reach_rep0 hw (e y).isLt.le, post_S_b_code he]

/-- Lemma `lem:bin-reach`(a) on the strings `ρ̂(s)`: `V_B(h(ρ̂(s))) = {[v,0,0] : v ∈ V_G(s)}`. -/
theorem reach_code (he : Function.Injective e) (s : List Y) :
    (bin G e γ0 γ1).reach (code e s) = S (G.reach s) false 0 := by
  induction s using List.reverseRecOn with
  | nil => rw [code_nil, Filter.reach_nil, Filter.reach_nil]; rfl
  | append_singleton s y ih =>
    rw [code_concat]
    simp only [← List.append_assoc]
    rw [reach_obs he (reach_pause ih), Filter.reach_concat]

/-- `V_B(h(ρ̂(s)ρ)) = {[v,1,0] : v ∈ V_G(s)}`. -/
theorem reach_code_pause (he : Function.Injective e) (s : List Y) :
    (bin G e γ0 γ1).reach (code e s ++ replicate n a ++ [b]) = S (G.reach s) true 0 :=
  reach_pause (reach_code he s)

/-! ### Outputs (Lemma `lem:bin-reach`(c)) -/

theorem out_S0 {w : List Bit} {R : Set V} {ι : Bool} (hw : (bin G e γ0 γ1).reach w = S R ι 0) :
    (bin G e γ0 γ1).out w = {o | ∃ v ∈ R, o ∈ G.c v} := by
  ext o
  simp only [Filter.out, hw, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨u, ⟨v, hv, h, rfl⟩, ho⟩
    exact ⟨v, hv, by simpa [bin, cB] using ho⟩
  · rintro ⟨v, hv, ho⟩
    exact ⟨_, ⟨v, hv, by omega, rfl⟩, by simpa [bin, cB] using ho⟩

theorem out_Sj {w : List Bit} {R : Set V} {ι : Bool} {j : ℕ} (hR : R.Nonempty) (hj1 : 1 ≤ j)
    (hjn : j ≤ n) (hw : (bin G e γ0 γ1).reach w = S R ι j) :
    (bin G e γ0 γ1).out w = {γ0} := by
  ext o
  simp only [Filter.out, hw, Set.mem_ofPred_eq, Set.mem_singleton_iff]
  constructor
  · rintro ⟨u, ⟨v, hv, h, rfl⟩, ho⟩
    have hj0 : j ≠ 0 := by omega
    simpa [bin, cB, hj0] using ho
  · rintro rfl
    obtain ⟨v, hv⟩ := hR
    have hj0 : j ≠ 0 := by omega
    exact ⟨_, ⟨v, hv, by omega, rfl⟩, by simp [bin, cB, hj0]⟩

theorem out_inr {w : List Bit} {x : Bool} (hw : (bin G e γ0 γ1).reach w = {.inr x}) :
    (bin G e γ0 γ1).out w = {γ1} := by
  ext o
  simp only [Filter.out, hw, Set.mem_singleton_iff, exists_eq_left, Set.mem_ofPred_eq]
  simp [bin, cB]

theorem mem_L_of_reach {w : List Bit} {T : Set (BV V n)} (hw : (bin G e γ0 γ1).reach w = T)
    (hT : T.Nonempty) : w ∈ (bin G e γ0 γ1).L := by
  show ((bin G e γ0 γ1).reach w).Nonempty
  rw [hw]; exact hT

/-- All the reached sets of the strings `h(ρ̂(s)) a^j` that the lower bound uses. -/
theorem reach_code_rep (he : Function.Injective e) (s : List Y) {j : ℕ} (hj : j ≤ n) :
    (bin G e γ0 γ1).reach (code e s ++ replicate j a) = S (G.reach s) false j :=
  reach_rep0 (reach_code he s) hj

/-! ### The lower bound (Lemmas `lem:bin-phases` and `lem:bin-extract`) -/

section Lower

variable {V' : Type*} (H : Filter V' Bit C)

variable (G e) in
/-- `Q_t`: the states of `H` reached by `h(ρ̂(s)) a^t`, `s ∈ L_I(G)` (a subset of the paper's
`Q_t`, which ranges over all `s' ∈ L_ρ°`; the subset suffices). -/
def Q (t : ℕ) : Set V' := {p | ∃ s ∈ G.L, p ∈ H.reach (code e s ++ replicate t a)}

/-- `β_t = a^{n-t} b`, the word that completes phase `t` to a pause. -/
def β (n t : ℕ) : List Bit := replicate (n - t) a ++ [b]

theorem code_rep_beta {t : ℕ} (ht : t ≤ n) (s : List Y) :
    code e s ++ replicate t a ++ β n t = code e s ++ replicate n a ++ [b] := by
  simp only [β, List.append_assoc]
  rw [← List.append_assoc (replicate t a), List.replicate_append_replicate, Nat.add_sub_cancel' ht]

theorem code_rep_step {t : ℕ} (ht : t ≤ n) (s : List Y) (y : Y) :
    code e s ++ replicate t a ++ (β n t ++ (replicate (e y).val a ++ [b]) ++ replicate t a) =
      code e (s ++ [y]) ++ replicate t a := by
  rw [code_concat]
  simp only [β, List.append_assoc]
  rw [← List.append_assoc (replicate t a), List.replicate_append_replicate, Nat.add_sub_cancel' ht]

open Classical in
variable (G e γ0) in
/-- The filter `G^{(t)}` of Lemma `lem:bin-extract`, on the state set `Q_t`:
`p --y--> δ(p, β_t h(y) a^t)` and `c^{(t)}(p) = c_H(δ(p, β_t))`. (If `δ(p, β_t)` were
undefined the colour would be the dummy `{γ0}`; this never happens on reached states, see
`ext_simulates`.) -/
noncomputable def Ext (t : ℕ) : Filter (Q G e H t) Y C where
  V0 := {p | p.1 ∈ H.reach (replicate t a)}
  τ p p' := {y | H.Reaches p.1 (β n t ++ (replicate (e y).val a ++ [b]) ++ replicate t a) p'.1}
  c p := if ∃ u, H.Reaches p.1 (β n t) u then {o | ∃ u, H.Reaches p.1 (β n t) u ∧ o ∈ H.c u}
    else {γ0}
  c_nonempty p := by
    by_cases h : ∃ u, H.Reaches p.1 (β n t) u
    · rw [if_pos h]
      obtain ⟨u, hu⟩ := h
      obtain ⟨o, ho⟩ := H.c_nonempty u
      exact ⟨o, u, hu, ho⟩
    · rw [if_neg h]; exact Set.singleton_nonempty _

variable {H}

/-- Every run of `G^{(t)}` on `s` ends in a state of `V_H(h(ρ̂(s)) a^t)`. -/
theorem ext_reach_sub {t : ℕ} (ht : t ≤ n) (s : List Y) :
    ∀ p ∈ (Ext G e γ0 H t).reach s, p.1 ∈ H.reach (code e s ++ replicate t a) := by
  induction s using List.reverseRecOn with
  | nil =>
    intro p hp
    rw [Filter.reach_nil] at hp
    exact hp
  | append_singleton s y ih =>
    intro p hp
    rw [Filter.reach_concat] at hp
    obtain ⟨p0, hp0, hy⟩ := hp
    rw [← code_rep_step ht, Filter.reach_append]
    exact ⟨p0.1, ih p0 hp0, hy⟩

/-- Conversely every state of `V_H(h(ρ̂(s)) a^t)`, `s ∈ L_I(G)`, is reached by `s` in `G^{(t)}`. -/
theorem ext_reach_sup {t : ℕ} (ht : t ≤ n) (s : List Y) :
    ∀ (hs : s ∈ G.L) (q : V') (hq : q ∈ H.reach (code e s ++ replicate t a)),
      (⟨q, s, hs, hq⟩ : Q G e H t) ∈ (Ext G e γ0 H t).reach s := by
  induction s using List.reverseRecOn with
  | nil =>
    intro _ q hq
    rw [Filter.reach_nil]
    exact hq
  | append_singleton s y ih =>
    intro hs q hq
    have hs' : s ∈ G.L := G.L_prefix_closed s [y] hs
    have hq' := hq
    rw [← code_rep_step ht, Filter.reach_append] at hq'
    obtain ⟨w, hw, hwq⟩ := hq'
    rw [Filter.reach_concat]
    exact ⟨⟨w, s, hs', hw⟩, ih hs' w hw, hwq⟩

variable (hsim : H.Simulates (bin G e γ0 γ1).toSpec) (hdet : H.IsDeterministic)
variable (he : Function.Injective e)

include hsim he in
theorem mem_reach_code_rep {s : List Y} (hs : s ∈ G.L) {t : ℕ} (ht : t ≤ n) :
    (H.reach (code e s ++ replicate t a)).Nonempty :=
  hsim.1 (mem_L_of_reach (reach_code_rep he s ht) (S_nonempty hs _ ht))

include hsim hdet he in
theorem ext_isDeterministic (h0 : G.V0.Nonempty) {t : ℕ} (ht : t ≤ n) :
    (Ext G e γ0 H t).IsDeterministic := by
  have hnil : ([] : List Y) ∈ G.L := by
    show (G.reach []).Nonempty
    rw [Filter.reach_nil]; exact h0
  obtain ⟨x0, hx0⟩ := mem_reach_code_rep hsim he hnil ht
  refine ⟨⟨⟨x0, [], hnil, hx0⟩, ?_⟩, ?_⟩
  · ext p
    simp only [Ext, Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · intro hp
      apply Subtype.ext
      exact hdet.reach_subsingleton _ hp (by simpa using hx0)
    · rintro rfl
      simpa using hx0
  · intro p p2 p3 hne
    ext y
    simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
    intro h2 h3
    exact hne (Subtype.ext (hdet.reaches_unique h2 h3))

include hsim hdet he in
/-- Lemma `lem:bin-extract`: `G^{(t)}` output simulates `G`. -/
theorem ext_simulates {t : ℕ} (ht : t ≤ n) :
    (Ext G e γ0 H t).Simulates G.toSpec := by
  refine ⟨fun s hs => ?_, fun s hs o ho => ?_⟩
  · obtain ⟨q, hq⟩ := mem_reach_code_rep hsim he hs ht
    exact ⟨_, ext_reach_sup ht s hs q hq⟩
  · obtain ⟨p, hp, hop⟩ := ho
    have hp1 := ext_reach_sub ht s p hp
    -- the string `h(ρ̂(s) ρ)` is in `L_I(Bin G)`
    have hW := reach_code_pause (γ0 := γ0) (γ1 := γ1) (G := G) he s
    have hWL := mem_L_of_reach hW (S_nonempty hs true (Nat.zero_le _))
    have hex : ∃ u, H.Reaches p.1 (β n t) u := by
      obtain ⟨u, hu⟩ := hsim.1 hWL
      rw [← code_rep_beta ht, Filter.reach_append] at hu
      obtain ⟨w, hw, hwu⟩ := hu
      have : w = p.1 := hdet.reach_subsingleton _ hw hp1
      exact ⟨u, this ▸ hwu⟩
    have hc : (Ext G e γ0 H t).c p = {o | ∃ u, H.Reaches p.1 (β n t) u ∧ o ∈ H.c u} := by
      simp only [Ext]; rw [if_pos hex]
    rw [hc] at hop
    obtain ⟨u, hu, hou⟩ := hop
    have huW : u ∈ H.reach (code e s ++ replicate n a ++ [b]) := by
      rw [← code_rep_beta ht, Filter.reach_append]
      exact ⟨p.1, hp1, hu⟩
    have := hsim.2 _ hWL ⟨u, huW, hou⟩
    change o ∈ (bin G e γ0 γ1).out _ at this
    rw [out_S0 hW] at this
    exact this

include hsim hdet in
/-- Separation of two strings by a common suffix with outputs `{γ0}` and `{γ1}`. -/
theorem no_common_state (hγ : γ0 ≠ γ1) {w1 w2 u : List Bit} {p : V'}
    (hp1 : p ∈ H.reach w1) (hp2 : p ∈ H.reach w2)
    (h1 : w1 ++ u ∈ (bin G e γ0 γ1).L) (h2 : w2 ++ u ∈ (bin G e γ0 γ1).L)
    (o1 : (bin G e γ0 γ1).out (w1 ++ u) = {γ0}) (o2 : (bin G e γ0 γ1).out (w2 ++ u) = {γ1}) :
    False := by
  apply hsim.reach_ne (s := w1) (t := w2) ⟨u, h1, h2, ?_⟩
  · exact reach_eq_of_subsingleton (hdet.reach_subsingleton _) (hdet.reach_subsingleton _) hp1 hp2
  · change (bin G e γ0 γ1).out (w1 ++ u) ∩ (bin G e γ0 γ1).out (w2 ++ u) = ∅
    rw [o1, o2]
    exact Set.singleton_inter_eq_empty.mpr (by simpa using hγ)

include hsim hdet he in
/-- Lemma `lem:bin-phases`, part 1: `Q_t ∩ Q_{t'} = ∅` for `t < t' ≤ n`. -/
theorem Q_disjoint (hγ : γ0 ≠ γ1) {t t' : ℕ} (htt : t < t') (ht' : t' ≤ n) :
    Disjoint (Q G e H t) (Q G e H t') := by
  rw [Set.disjoint_left]
  rintro p ⟨s1, hs1, hp1⟩ ⟨s2, hs2, hp2⟩
  have e1 : code e s1 ++ replicate t a ++ replicate (n + 1 - t') a =
      code e s1 ++ replicate (t + (n + 1 - t')) a := by
    rw [List.append_assoc, List.replicate_append_replicate]
  have e2 : code e s2 ++ replicate t' a ++ replicate (n + 1 - t') a =
      code e s2 ++ replicate (n + 1) a := by
    rw [List.append_assoc, List.replicate_append_replicate, Nat.add_sub_cancel' (by omega)]
  have r1 := reach_code_rep (γ0 := γ0) (γ1 := γ1) (G := G) he s1 (j := t + (n + 1 - t'))
    (by omega)
  have r2 := reach_repX (γ0 := γ0) (γ1 := γ1) hs2 (reach_code he s2)
  rw [← e1] at r1
  rw [← e2] at r2
  exact no_common_state hsim hdet hγ hp1 hp2 (u := replicate (n + 1 - t') a)
    (mem_L_of_reach r1 (S_nonempty hs1 _ (by omega)))
    (mem_L_of_reach r2 (Set.singleton_nonempty _))
    (out_Sj hs1 (by omega) (by omega) r1) (out_inr r2)

include hsim hdet he in
/-- Lemma `lem:bin-phases`, part 2: `x̂ = δ(a^m) ∉ Q_t`. -/
theorem xhat_not_mem (hγ : γ0 ≠ γ1) (hn : 0 < n) (h0 : G.V0.Nonempty) {t : ℕ} (ht : t ≤ n)
    {p : V'} (hpx : p ∈ H.reach (replicate (n + 1) a)) : p ∉ Q G e H t := by
  have hnil : ([] : List Y) ∈ G.L := by
    show (G.reach []).Nonempty
    rw [Filter.reach_nil]; exact h0
  have hR0 : (G.reach ([] : List Y)).Nonempty := hnil
  rintro ⟨s, hs, hp⟩
  rcases Nat.eq_zero_or_pos t with rfl | htpos
  · -- suffix `a`: phase 1 against `X'`
    have r1 := reach_code_rep (γ0 := γ0) (γ1 := γ1) (G := G) he s (j := 1) (by omega)
    have r2 := reach_repX' (γ0 := γ0) (γ1 := γ1) hR0 (reach_code he [])
    have e1 : code e s ++ replicate 0 a ++ [a] = code e s ++ replicate 1 a := by simp
    have e2 : replicate (n + 1) a ++ [a] = code e [] ++ replicate (n + 2) a := by
      rw [code_nil, List.nil_append, ← List.replicate_succ']
    rw [← e1] at r1
    rw [← e2] at r2
    exact no_common_state hsim hdet hγ hp hpx (u := [a])
      (mem_L_of_reach r1 (S_nonempty hs _ (by omega)))
      (mem_L_of_reach r2 (Set.singleton_nonempty _))
      (out_Sj hs le_rfl (by omega) r1) (out_inr r2)
  · -- empty suffix: phase `t ≥ 1` against `X`
    have r1 := reach_code_rep (γ0 := γ0) (γ1 := γ1) (G := G) he s ht
    have r2 := reach_repX (γ0 := γ0) (γ1 := γ1) hR0 (reach_code he [])
    rw [code_nil, List.nil_append] at r2
    rw [← List.append_nil (code e s ++ replicate t a)] at r1
    rw [← List.append_nil (replicate (n + 1) a)] at r2
    exact no_common_state hsim hdet hγ hp hpx (u := [])
      (mem_L_of_reach r1 (S_nonempty hs _ ht))
      (mem_L_of_reach r2 (Set.singleton_nonempty _))
      (out_Sj hs htpos ht r1) (out_inr r2)

end Lower

/-! ### Counting: `|H| ≥ m |Q_t| + 1` -/

/-- **Lower bound** (Theorem `thm:B`, `≥`): from any deterministic simulator of `Bin(G)` with at
most `N` states one extracts a deterministic simulator of `G` with at most `(N-1)/(n+1)` states. -/
theorem bin_lower (he : Function.Injective e) (hn : 0 < n) (hγ : γ0 ≠ γ1) (h0 : G.V0.Nonempty)
    {N : ℕ} (h : PFDMDec (bin G e γ0 γ1).toSpec N) : PFDMDec G.toSpec ((N - 1) / (n + 1)) := by
  classical
  obtain ⟨V', hV', H, hdet, hcard, hsim⟩ := h
  have hR0 : (G.reach ([] : List Y)).Nonempty := by rw [Filter.reach_nil]; exact h0
  -- the state `x̂ = δ(a^m)`
  obtain ⟨xh, hxh⟩ : (H.reach (replicate (n + 1) a)).Nonempty := by
    have r := reach_repX (γ0 := γ0) (γ1 := γ1) hR0 (reach_code he [])
    rw [code_nil, List.nil_append] at r
    exact hsim.1 (mem_L_of_reach r (Set.singleton_nonempty _))
  let T : Fin (n + 1) → Finset V' := fun t => (Q G e H t.val).toFinset
  have hdisj : ((Finset.univ : Finset (Fin (n + 1))) : Set (Fin (n + 1))).PairwiseDisjoint T := by
    intro t _ t' _ htt
    simp only [T, Function.onFun]
    rw [Set.disjoint_toFinset]
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne htt) with hlt | hlt
    · exact Q_disjoint hsim hdet he hγ hlt (by omega)
    · exact (Q_disjoint hsim hdet he hγ hlt (by omega)).symm
  have hU := Finset.card_biUnion hdisj
  have hxU : xh ∉ Finset.univ.biUnion T := by
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, not_exists, T, Set.mem_toFinset]
    intro t
    exact xhat_not_mem hsim hdet he hγ hn h0 (by omega) hxh
  have hsum : (∑ t, (T t).card) + 1 ≤ Fintype.card V' := by
    rw [← hU, ← Finset.card_insert_of_notMem hxU]
    exact Finset.card_le_univ _
  obtain ⟨t0, -, ht0⟩ := Finset.exists_min_image Finset.univ (fun t => (T t).card)
    Finset.univ_nonempty
  have hmin : (n + 1) * (T t0).card ≤ ∑ t, (T t).card := by
    have := Finset.sum_le_sum (s := Finset.univ) (fun t ht => ht0 t ht)
    simpa [Finset.sum_const, Finset.card_univ, Fintype.card_fin] using this
  refine ⟨Q G e H t0.val, inferInstance, Ext G e γ0 H t0.val,
    ext_isDeterministic hsim hdet he h0 (by omega), ?_, ext_simulates hsim hdet he (by omega)⟩
  rw [Nat.le_div_iff_mul_le (by omega), ← Set.toFinset_card]
  change (T t0).card * (n + 1) ≤ N - 1
  rw [Nat.mul_comm] at hmin
  omega

/-! ### The upper bound (Lemma `lem:bin-upper`) -/

section Upper

variable {V' : Type*} {G' : Filter V' Y C}

open Classical in
/-- The (partial) transition function of a deterministic filter. -/
noncomputable def dstep (G' : Filter V' Y C) (q : V') (y : Y) : Option V' :=
  if h : ∃ w, y ∈ G'.τ q w then some h.choose else none

theorem dstep_spec (hdet : G'.IsDeterministic) {s : List Y} {q : V'} (hq : q ∈ G'.reach s)
    {y : Y} (hy : s ++ [y] ∈ G'.L) : ∃ q', dstep G' q y = some q' ∧ q' ∈ G'.reach (s ++ [y]) := by
  obtain ⟨w, hw⟩ := hy
  rw [Filter.reach_concat] at hw
  obtain ⟨q1, hq1, hyw⟩ := hw
  have : q1 = q := hdet.reach_subsingleton _ hq1 hq
  subst this
  have h : ∃ w, y ∈ G'.τ q1 w := ⟨w, hyw⟩
  refine ⟨h.choose, by simp [dstep, h], ?_⟩
  rw [Filter.reach_concat]
  exact ⟨q1, hq1, h.choose_spec⟩

open Classical in
variable (e γ0 γ1) in
/-- The simulator `H` of Lemma `lem:bin-upper`: states `(q, j)` and `x̂`. -/
noncomputable def upH (G' : Filter V' Y C) (q0 : V') :
    DetFilter ((V' × Fin (n + 1)) ⊕ Unit) Bit C where
  init := .inl (q0, 0)
  δ x z := match x, z with
    | .inl (q, j), a =>
        if h : j.val < n then some (.inl (q, ⟨j.val + 1, by omega⟩)) else some (.inr ())
    | .inl (q, j), b =>
        if j.val = n then some (.inl (q, 0))
        else if h : ∃ y, (e y).val = j.val then (dstep G' q h.choose).map (fun q' => .inl (q', 0))
        else none
    | .inr (), a => some (.inr ())
    | .inr (), b => none
  c x := match x with
    | .inl (q, j) => if j.val = 0 then G'.c q else {γ0}
    | .inr () => {γ1}
  c_nonempty x := by
    rcases x with ⟨q, j⟩ | ⟨⟩
    · by_cases hj : j.val = 0
      · simp only [hj, ite_true]; exact G'.c_nonempty q
      · simp only [hj, ite_false]; exact Set.singleton_nonempty _
    · exact Set.singleton_nonempty _

theorem run_concat {Q' : Type*} (D : DetFilter Q' Bit C) (q : Q') (w : List Bit) (x : Bit) :
    D.run q (w ++ [x]) = (D.run q w).bind fun q' => D.δ q' x := by
  rw [DetFilter.run_append]
  congr 1
  funext q'
  simp [DetFilter.run_cons]

theorem post_emptyset (x : Bit) : (bin G e γ0 γ1).post ∅ x = ∅ := by
  ext u; simp [Filter.post]

variable (hdet' : G'.IsDeterministic) (hsim' : G'.Simulates G.toSpec)
variable (he : Function.Injective e)

include hdet' hsim' he in
/-- The invariant of the upper bound: for every `w`, either `V_B(w) = ∅`, or
`V_B(w) = {[v,ι,j] : v ∈ V_G(s)}` for some `s ∈ L_I(G)` and `H` is in state `(δ'(s), j)`,
or `V_B(w) ∈ {{X}, {X'}}` and `H` is in state `x̂`. -/
theorem upH_inv (q0 : V') (hq0 : G'.V0 = {q0}) (w : List Bit) :
    (bin G e γ0 γ1).reach w = ∅ ∨
    (∃ s ∈ G.L, ∃ ι : Bool, ∃ q : V', ∃ j : Fin (n + 1), q ∈ G'.reach s ∧
      (bin G e γ0 γ1).reach w = S (G.reach s) ι j.val ∧
      (upH e γ0 γ1 G' q0).run (upH e γ0 γ1 G' q0).init w = some (.inl (q, j))) ∨
    (((bin G e γ0 γ1).reach w = {vX} ∨ (bin G e γ0 γ1).reach w = {vX'}) ∧
      (upH e γ0 γ1 G' q0).run (upH e γ0 γ1 G' q0).init w = some (.inr ())) := by
  induction w using List.reverseRecOn with
  | nil =>
    rcases Set.eq_empty_or_nonempty G.V0 with h0 | h0
    · left
      rw [Filter.reach_nil]
      show S G.V0 false 0 = ∅
      rw [h0, S_empty]
    · right; left
      have hnil : ([] : List Y) ∈ G.L := by
        show (G.reach []).Nonempty
        rw [Filter.reach_nil]; exact h0
      refine ⟨[], hnil, false, q0, 0, ?_, ?_, rfl⟩
      · rw [Filter.reach_nil, hq0]; rfl
      · rw [Filter.reach_nil, Filter.reach_nil]; rfl
  | append_singleton w x ih =>
    rw [Filter.reach_concat, run_concat]
    rcases ih with h | ⟨s, hs, ι, q, j, hq, hS, hrun⟩ | ⟨hX, hrun⟩
    · left; rw [h, post_emptyset]
    · rw [hS, hrun, Option.bind_some]
      cases x with
      | a =>
        by_cases hj : j.val < n
        · right; left
          refine ⟨s, hs, ι, q, ⟨j.val + 1, by omega⟩, hq, post_S_a hj, ?_⟩
          simp [upH, hj]
        · have hjn : j.val = n := by have := j.isLt; omega
          right; right
          rw [hjn, post_S_a_last hs]
          simp [upH, hj]
      | b =>
        by_cases hjn : j.val = n
        · rw [hjn]
          cases ι with
          | false =>
            right; left
            refine ⟨s, hs, true, q, 0, hq, post_S_b_pause, ?_⟩
            simp [upH, hjn]
          | true =>
            left; exact post_S_b_pause_true
        · have hjlt : j.val < n := by have := j.isLt; omega
          by_cases hy : ∃ y, (e y).val = j.val
          · obtain ⟨y, hyj⟩ := hy
            have hc : (⟨y, hyj⟩ : ∃ y, (e y).val = j.val).choose = y :=
              he (Fin.ext ((⟨y, hyj⟩ : ∃ y, (e y).val = j.val).choose_spec.trans hyj.symm))
            rw [← hyj, post_S_b_code he, ← Filter.reach_concat]
            by_cases hsy : s ++ [y] ∈ G.L
            · right; left
              obtain ⟨q', hq', hq'r⟩ := dstep_spec hdet' hq (hsim'.1 hsy)
              refine ⟨s ++ [y], hsy, false, q', 0, hq'r, rfl, ?_⟩
              simp only [upH, hjn, ite_false, dif_pos (⟨y, hyj⟩ : ∃ y, (e y).val = j.val), hc, hq',
                Option.map_some]
            · left
              have : G.reach (s ++ [y]) = ∅ := Set.not_nonempty_iff_eq_empty.mp hsy
              rw [this, S_empty]
          · left
            simp only [not_exists] at hy
            exact post_S_b_none hjlt hy
    · rw [hrun, Option.bind_some]
      rcases hX with hX | hX
      · rw [hX]
        cases x with
        | a => right; right; exact ⟨Or.inr post_X_a, rfl⟩
        | b => left; exact post_X_b
      · left; rw [hX]; exact post_X' x

include hdet' hsim' he in
theorem upH_simulates (q0 : V') (hq0 : G'.V0 = {q0}) :
    (upH e γ0 γ1 G' q0).toFilter.Simulates (bin G e γ0 γ1).toSpec := by
  rw [DetFilter.toFilter_simulates_iff]
  intro w hw
  rcases upH_inv hdet' hsim' he q0 hq0 w with h | ⟨s, hs, ι, q, j, hq, hS, hrun⟩ | ⟨hX, hrun⟩
  · exact absurd hw (by
      show ¬ ((bin G e γ0 γ1).reach w).Nonempty
      rw [h]; exact Set.not_nonempty_empty)
  · refine ⟨_, hrun, ?_⟩
    change _ ⊆ (bin G e γ0 γ1).out w
    by_cases hj : j.val = 0
    · rw [hj] at hS
      rw [out_S0 hS]
      simp only [upH, hj, ite_true]
      intro o ho
      exact hsim'.2 s hs ⟨q, hq, ho⟩
    · rw [out_Sj hs (by omega) (by have := j.isLt; omega) hS]
      have hj' : j ≠ 0 := by rintro rfl; exact hj rfl
      simp [upH, hj']
  · refine ⟨_, hrun, ?_⟩
    change _ ⊆ (bin G e γ0 γ1).out w
    rcases hX with hX | hX <;> rw [out_inr hX] <;> simp [upH]

end Upper

/-- **Upper bound** (Lemma `lem:bin-upper`): `min(Bin G) ≤ m min(G) + 1`. -/
theorem bin_upper (he : Function.Injective e) {k : ℕ} (h : PFDMDec G.toSpec k) :
    PFDMDec (bin G e γ0 γ1).toSpec ((n + 1) * k + 1) := by
  obtain ⟨V', hV', G', hdet, hcard, hsim⟩ := h
  obtain ⟨q0, hq0⟩ := hdet.1
  refine ⟨(V' × Fin (n + 1)) ⊕ Unit, inferInstance, (upH e γ0 γ1 G' q0).toFilter,
    DetFilter.toFilter_isDeterministic _, ?_, upH_simulates hdet hsim he q0 hq0⟩
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_unit]
  have := Nat.mul_le_mul_right (n + 1) hcard
  rw [Nat.mul_comm k] at this
  omega

/-! ### Main theorems -/

/-- **PFDM-DEC equivalence**: `(Bin G, m k + 1)` is a YES instance iff `(G, k)` is. -/
theorem bin_iff (he : Function.Injective e) (hn : 0 < n) (hγ : γ0 ≠ γ1) (h0 : G.V0.Nonempty)
    (k : ℕ) : PFDMDec (bin G e γ0 γ1).toSpec ((n + 1) * k + 1) ↔ PFDMDec G.toSpec k := by
  constructor
  · intro h
    have := bin_lower he hn hγ h0 h
    rwa [Nat.add_sub_cancel, Nat.mul_div_cancel_left _ (by omega)] at this
  · exact bin_upper he

theorem PFDMDec.one_le {Y' C' : Type*} {S' : Spec Y' C'} {N : ℕ} (h : PFDMDec S' N) : 1 ≤ N := by
  obtain ⟨V', hV', F', hdet, hcard, -⟩ := h
  obtain ⟨v0, -⟩ := hdet.1
  have : 0 < Fintype.card V' := Fintype.card_pos_iff.mpr ⟨v0⟩
  omega

/-- The full answer table: for **every** threshold `N`,
`PFDMDec (Bin G) N ↔ 1 ≤ N ∧ PFDMDec G ((N-1)/(n+1))`. -/
theorem bin_pfdmDec_iff (he : Function.Injective e) (hn : 0 < n) (hγ : γ0 ≠ γ1)
    (h0 : G.V0.Nonempty) (N : ℕ) :
    PFDMDec (bin G e γ0 γ1).toSpec N ↔ 1 ≤ N ∧ PFDMDec G.toSpec ((N - 1) / (n + 1)) := by
  constructor
  · intro h
    exact ⟨PFDMDec.one_le h, bin_lower he hn hγ h0 h⟩
  · rintro ⟨hN, h⟩
    refine (bin_upper he h).mono ?_
    have := Nat.div_mul_le_self (N - 1) (n + 1)
    rw [Nat.mul_comm] at this
    omega

/-- The minimum number of states of a deterministic output simulator (`0` if there is none). -/
noncomputable def minStates {Y' C' : Type*} (S' : Spec Y' C') : ℕ := sInf {k | PFDMDec S' k}

/-- **Theorem `thm:B`**: `min(Bin(G)) = (n+1) · min(G) + 1`, for every filter `G` with `V₀ ≠ ∅`
that has some finite deterministic simulator. -/
theorem minStates_bin (he : Function.Injective e) (hn : 0 < n) (hγ : γ0 ≠ γ1)
    (h0 : G.V0.Nonempty) (hex : ∃ k, PFDMDec G.toSpec k) :
    minStates (bin G e γ0 γ1).toSpec = (n + 1) * minStates G.toSpec + 1 := by
  have hG : PFDMDec G.toSpec (minStates G.toSpec) :=
    Nat.sInf_mem (s := {k | PFDMDec G.toSpec k}) hex
  apply le_antisymm
  · exact Nat.sInf_le (bin_upper he hG)
  · have hB : ∃ N, PFDMDec (bin G e γ0 γ1).toSpec N := ⟨_, bin_upper he hG⟩
    have hBm : PFDMDec (bin G e γ0 γ1).toSpec (minStates (bin G e γ0 γ1).toSpec) :=
      Nat.sInf_mem (s := {k | PFDMDec (bin G e γ0 γ1).toSpec k}) hB
    obtain ⟨h1, h2⟩ := (bin_pfdmDec_iff he hn hγ h0 _).mp hBm
    have hle : minStates G.toSpec ≤ (minStates (bin G e γ0 γ1).toSpec - 1) / (n + 1) :=
      Nat.sInf_le h2
    rw [Nat.le_div_iff_mul_le (by omega), Nat.mul_comm] at hle
    omega

/-- `Bin(G)` with the enumeration `Fintype.equivFin` of a finite, non-empty `Y`. -/
noncomputable def binFin [Fintype Y] (G : Filter V Y C) (γ0 γ1 : C) :
    Filter (BV V (Fintype.card Y)) Bit C :=
  bin G (Fintype.equivFin Y) γ0 γ1

/-- **Theorem `thm:B`, literal form.** For a finite filter `G` with `V₀ ≠ ∅`, `Y ≠ ∅` and two
distinct colours `γ0 ≠ γ1`:  `min(Bin(G)) = (|Y| + 1) · min(G) + 1`. -/
theorem minStates_binFin {V : Type} [Fintype V] [Fintype Y] [Nonempty Y] (G : Filter V Y C)
    {γ0 γ1 : C} (hγ : γ0 ≠ γ1) (h0 : G.V0.Nonempty) :
    minStates (binFin G γ0 γ1).toSpec = (Fintype.card Y + 1) * minStates G.toSpec + 1 :=
  minStates_bin (Fintype.equivFin Y).injective Fintype.card_pos hγ h0
    ⟨_, G.pfdmDec_det h0⟩

/-- The PFDM-DEC form of the literal statement. -/
theorem binFin_iff {V : Type*} [Fintype Y] [Nonempty Y] (G : Filter V Y C)
    {γ0 γ1 : C} (hγ : γ0 ≠ γ1) (h0 : G.V0.Nonempty) (k : ℕ) :
    PFDMDec (binFin G γ0 γ1).toSpec ((Fintype.card Y + 1) * k + 1) ↔ PFDMDec G.toSpec k :=
  bin_iff (Fintype.equivFin Y).injective Fintype.card_pos hγ h0 k

/-- `Bin` preserves vertex single-output (every vertex has one colour). -/
theorem bin_singleColour (hG : ∀ v, ∃ o, G.c v = {o}) :
    ∀ u, ∃ o, (bin G e γ0 γ1).c u = {o} := by
  rintro (⟨v, ι, j⟩ | x)
  · by_cases hj : j.val = 0
    · obtain ⟨o, ho⟩ := hG v
      exact ⟨o, by simp [bin, cB, hj, ho]⟩
    · exact ⟨γ0, by simp [bin, cB, hj]⟩
  · exact ⟨γ1, rfl⟩

/-- `Bin` keeps the number of initial vertices (`V₀^B` is the image of `V₀` under the
injective map `v ↦ [v,0,0]`). -/
theorem bin_V0 : (bin G e γ0 γ1).V0 = (fun v => (.inl (v, false, 0) : BV V n)) '' G.V0 := by
  ext u
  simp only [bin, S, Set.mem_ofPred_eq, Set.mem_image]
  constructor
  · rintro ⟨v, hv, -, rfl⟩; exact ⟨v, hv, rfl⟩
  · rintro ⟨v, hv, rfl⟩; exact ⟨v, hv, by omega, rfl⟩

end Bin

/-! ### Shape of all reached sets (Lemma `lem:bin-reach`(b), in the form used for SSO) -/

namespace Bin

open List (replicate)

/-- Every reached set of `Bin(G)` is empty, a phase set `{[v,ι,j] : v ∈ V_G(s)}` (`j ≤ n`),
`{X}` or `{X'}`. -/
theorem reach_shape {V Y C : Type*} {G : Filter V Y C} {n : ℕ} {e : Y → Fin n} {γ0 γ1 : C}
    (he : Function.Injective e) (w : List Bit) :
    (bin G e γ0 γ1).reach w = ∅ ∨
    (∃ s : List Y, ∃ ι : Bool, ∃ j : ℕ, j ≤ n ∧ (bin G e γ0 γ1).reach w = S (G.reach s) ι j) ∨
    (bin G e γ0 γ1).reach w = {vX} ∨ (bin G e γ0 γ1).reach w = {vX'} := by
  induction w using List.reverseRecOn with
  | nil =>
    right; left
    exact ⟨[], false, 0, Nat.zero_le _, by rw [Filter.reach_nil, Filter.reach_nil]; rfl⟩
  | append_singleton w x ih =>
    rw [Filter.reach_concat]
    rcases ih with h | ⟨s, ι, j, hj, hS⟩ | hX | hX
    · left; rw [h, post_emptyset]
    · rw [hS]
      cases x with
      | a =>
        by_cases hjn : j < n
        · right; left; exact ⟨s, ι, j + 1, hjn, post_S_a hjn⟩
        · have : j = n := by omega
          subst this
          rcases Set.eq_empty_or_nonempty (G.reach s) with hR | hR
          · left; rw [hR, S_empty, post_emptyset]
          · right; right; left; exact post_S_a_last hR
      | b =>
        by_cases hjn : j = n
        · subst hjn
          cases ι with
          | false => right; left; exact ⟨s, true, 0, Nat.zero_le _, post_S_b_pause⟩
          | true => left; exact post_S_b_pause_true
        · by_cases hy : ∃ y, (e y).val = j
          · obtain ⟨y, rfl⟩ := hy
            right; left
            exact ⟨s ++ [y], false, 0, Nat.zero_le _, by
              rw [post_S_b_code he, Filter.reach_concat]⟩
          · left
            simp only [not_exists] at hy
            exact post_S_b_none (by omega) hy
    · rw [hX]
      cases x with
      | a => right; right; right; exact post_X_a
      | b => left; exact post_X_b
    · left; rw [hX]; exact post_X' x

/-- The colouring of `Bin(G)` induced by a colouring `col` of `G`. -/
def colB {V : Type*} {n : ℕ} {C : Type*} (col : V → C) (γ0 γ1 : C) : BV V n → C
  | .inl (v, _, j) => if j.val = 0 then col v else γ0
  | .inr _ => γ1

/-- `Bin` preserves *string single output* (every reached set monochromatic), relative to
`colB`; stated with the predicate spelled out (it is `SSO` of `supplement/sso-nexp-hardness/lean/SSO.lean`). -/
theorem bin_sso {V Y C : Type*} {G : Filter V Y C} {n : ℕ} {e : Y → Fin n} {γ0 γ1 : C}
    (he : Function.Injective e) (col : V → C)
    (hsso : ∀ s, ∀ u ∈ G.reach s, ∀ v ∈ G.reach s, col u = col v) :
    ∀ w, ∀ u ∈ (bin G e γ0 γ1).reach w, ∀ v ∈ (bin G e γ0 γ1).reach w,
      colB (n := n) col γ0 γ1 u = colB col γ0 γ1 v := by
  intro w u hu v hv
  rcases reach_shape he w with h | ⟨s, ι, j, hj, hS⟩ | hX | hX
  · rw [h] at hu; exact absurd hu (Set.notMem_empty _)
  · rw [hS] at hu hv
    obtain ⟨u', hu', hju, rfl⟩ := hu
    obtain ⟨v', hv', hjv, rfl⟩ := hv
    by_cases hj0 : j = 0
    · simp [colB, hj0, hsso s u' hu' v' hv']
    · simp [colB, hj0]
  · rw [hX] at hu hv; rw [hu, hv]
  · rw [hX] at hu hv; rw [hu, hv]

/-- `Bin` preserves single colour: if `G.c v = {col v}` then `(Bin G).c u = {colB col u}`. -/
theorem bin_singleColour' {V Y C : Type*} {G : Filter V Y C} {n : ℕ} {e : Y → Fin n}
    {γ0 γ1 : C} (col : V → C) (hc : ∀ v, G.c v = {col v}) :
    ∀ u, (bin G e γ0 γ1).c u = {colB (n := n) col γ0 γ1 u} := by
  rintro (⟨v, ι, j⟩ | x)
  · by_cases hj : j.val = 0
    · simp [bin, cB, colB, hj, hc]
    · simp [bin, cB, colB, hj]
  · rfl

end Bin

/-! ### Non-vacuity: a concrete instance

`G1`: one vertex, one observation (a self-loop), one colour. `min(G1) = 1`, so Theorem `thm:B`
gives `min(Bin(G1)) = (1+1)·1 + 1 = 3`. -/

namespace Bin

/-- One vertex with a self-loop on the single observation, coloured `true`. -/
def G1 : Filter Unit Unit Bool where
  V0 := {()}
  τ _ _ := Set.univ
  c _ := {true}
  c_nonempty _ := Set.singleton_nonempty _

theorem G1_min : minStates G1.toSpec = 1 := by
  have hdet : G1.IsDeterministic := ⟨⟨(), rfl⟩, fun _ v w h => absurd (Subsingleton.elim v w) h⟩
  have h1 : PFDMDec G1.toSpec 1 :=
    ⟨Unit, inferInstance, G1, hdet, by simp, Filter.simulates_toSpec_self G1⟩
  apply le_antisymm (Nat.sInf_le h1)
  exact PFDMDec.one_le (Nat.sInf_mem (s := {k | PFDMDec G1.toSpec k}) ⟨1, h1⟩)

theorem binG1_min : minStates (binFin G1 false true).toSpec = 3 := by
  rw [minStates_binFin G1 (by decide) ⟨(), rfl⟩, G1_min]
  simp

end Bin

end Pfdm


/-! ## Composition: the correctness of one reduction step (SSO, C colours -> SSO over {a,b} with 2 colours) is machine-checked; the NEXP-hardness source reductions and running times are NOT

`compress_iff` (track sso-hard, Lemma 7.1) maps an SSO filter `F` with single-coloured vertices to
the two-colour SSO filter `F²` over `Y ⊕ C` with `min(F²) = min(F) + 1`. Composing with `Bin`
(this track) gives an instance over the alphabet `{a, b}` with the colours `{false, true}`, which is
again SSO and single-coloured, and
`PFDMDec(Bin(F²), (|Y|+|C|+1)(k+1)+1) ↔ PFDMDec(F, k)`. -/

namespace Pfdm

open Bin

variable {V Y C : Type*} [DecidableEq C]

theorem F2_V0_nonempty {F : Filter V Y C} {col : V → C} (h0 : F.V0.Nonempty) :
    (F2 F col).V0.Nonempty := by
  obtain ⟨v, hv⟩ := h0
  exact ⟨Sum.inl v, v, hv, rfl⟩

theorem bin_F2_iff [Fintype Y] [Fintype C] [Nonempty Y] {F : Filter V Y C} {col : V → C}
    (hc : SingleColour F col) (hsso : SSO F col) (h0 : F.V0.Nonempty) (k : ℕ) :
    PFDMDec (binFin (F2 F col) false true).toSpec
        ((Fintype.card (Y ⊕ C) + 1) * (k + 1) + 1) ↔ PFDMDec F.toSpec k :=
  (binFin_iff (F2 F col) (by decide) (F2_V0_nonempty h0) (k + 1)).trans
    (compress_iff hc hsso h0 k)

/-- The composed instance is still SSO and single-coloured (so SSO hardness transfers to two
letters and two colours). -/
theorem bin_F2_sso [Fintype Y] [Fintype C] {F : Filter V Y C} {col : V → C} (hsso : SSO F col) :
    SingleColour (binFin (F2 F col) false true) (colB (col2 (V := V)) false true) ∧
      SSO (binFin (F2 F col) false true) (colB (col2 (V := V)) false true) :=
  ⟨bin_singleColour' _ (F2_singleColour (F := F)),
   bin_sso (Fintype.equivFin _).injective _ (F2_sso hsso)⟩

end Pfdm

#print axioms Pfdm.bin_F2_iff
#print axioms Pfdm.bin_F2_sso
