import Mathlib.Data.Fintype.Option
import Pfdm.Filter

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
