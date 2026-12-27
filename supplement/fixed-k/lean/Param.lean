import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Card
import Mathlib.Logic.Function.Basic
import Pfdm.Filter

/-!
# Track `param`: machine-checked lemmas behind Theorems A and C of `README.md`

On top of the definitions of `Pfdm/Filter.lean` (Zhang-Shell filters, union semantics,
specifications, output simulation, `PFDMDec`).

* `pfdmDec_iff_completeSim` : `PFDMDec S k` iff there is a finite state type `Q` with at most
  `k` elements, a *complete* transition function `δ : Q → Y → Q`, an initial state and ONE colour
  per state such that every string of `S.L` ends in a state whose colour is allowed.
* `pfdmDec_iff_fin` : the same with `Q = Fin k` exactly. This is the finite search space
  `(Fin k → Y → Fin k) × Fin k × (Fin k → C)` enumerated by the algorithm of Theorem A.
* `pfdmDec_pad_iff` : the padding lemma with an EXISTING letter `y0` and a fresh colour `h`:
  `PFDMDec (padSpec S y0 h) (k+1) ↔ PFDMDec S k` (used in Theorem C to keep the alphabet binary).
* `claimA` : the combinatorial core (Claim A) of the Compression Theorem: in an `r`-cover-free
  code, for every set `D` of at most `r` codewords and every `v`, some bit of `κ v` is owned by
  exactly `{v}` (if `v ∈ D`) or by nobody (if `v ∉ D`).
-/

namespace Pfdm

open Filter

variable {Y C : Type*}

/-- The run of a complete transition function. -/
def runT {Q : Type*} (δ : Q → Y → Q) (q : Q) (s : List Y) : Q := s.foldl δ q

theorem runT_concat {Q : Type*} (δ : Q → Y → Q) (q : Q) (s : List Y) (y : Y) :
    runT δ q (s ++ [y]) = δ (runT δ q s) y := by
  simp [runT, List.foldl_append]

theorem runT_cons {Q : Type*} (δ : Q → Y → Q) (q : Q) (y : Y) (s : List Y) :
    runT δ q (y :: s) = runT δ (δ q y) s := rfl

/-- A complete, single-output simulator of `S` on the state type `Q`. -/
def CompleteSim (S : Spec Y C) (Q : Type*) : Prop :=
  ∃ (δ : Q → Y → Q) (q0 : Q) (col : Q → C), ∀ s ∈ S.L, col (runT δ q0 s) ∈ S.out s

/-- The deterministic filter of a complete simulator. -/
def completeDet {Q : Type*} (δ : Q → Y → Q) (q0 : Q) (col : Q → C) : DetFilter Q Y C where
  init := q0
  δ := fun q y => some (δ q y)
  c q := {col q}
  c_nonempty q := Set.singleton_nonempty _

theorem completeDet_run {Q : Type*} (δ : Q → Y → Q) (q0 : Q) (col : Q → C) (q : Q)
    (s : List Y) : (completeDet δ q0 col).run q s = some (runT δ q s) := by
  induction s generalizing q with
  | nil => rfl
  | cons y s ih => exact ih (δ q y)

/-- **Characterization behind Theorem A.** Deterministic simulators with at most `k` states
are the same as complete single-output transition structures with at most `k` states. -/
theorem pfdmDec_iff_completeSim (S : Spec Y C) (k : ℕ) :
    PFDMDec S k ↔ ∃ (Q : Type) (_ : Fintype Q), Fintype.card Q ≤ k ∧ CompleteSim S Q := by
  classical
  constructor
  · rintro ⟨V', hV', F', hdet, hcard, hsim⟩
    obtain ⟨⟨v0, hV0⟩, -⟩ := id hdet
    let δ : V' → Y → V' := fun v y => if h : ∃ w, y ∈ F'.τ v w then h.choose else v
    let col : V' → C := fun v => (F'.c_nonempty v).some
    have key : ∀ s, s ∈ S.L → F'.reach s = {runT δ v0 s} := by
      intro s
      induction s using List.reverseRecOn with
      | nil => intro _; rw [reach_nil, hV0]; rfl
      | append_singleton s y ih =>
        intro hs
        have hs' : s ∈ S.L := S.prefix_closed s [y] hs
        have hne : (F'.reach (s ++ [y])).Nonempty := hsim.1 hs
        have hsub := Filter.IsDeterministic.reach_subsingleton hdet (s ++ [y])
        rw [reach_concat, ih hs'] at hne hsub ⊢
        obtain ⟨w', hw'⟩ := hne
        obtain ⟨u, hu, hyu⟩ := hw'
        have hu' : u = runT δ v0 s := hu
        subst hu'
        have hex : ∃ w, y ∈ F'.τ (runT δ v0 s) w := ⟨w', hyu⟩
        have hδ : δ (runT δ v0 s) y = hex.choose := dif_pos hex
        have hmem : δ (runT δ v0 s) y ∈ F'.post {runT δ v0 s} y := by
          rw [hδ]; exact ⟨_, rfl, hex.choose_spec⟩
        rw [runT_concat]
        exact Set.eq_singleton_iff_unique_mem.mpr ⟨hmem, fun x hx => hsub hx hmem⟩
    refine ⟨V', hV', hcard, δ, v0, col, fun s hs => ?_⟩
    apply hsim.2 s hs
    exact ⟨runT δ v0 s, by rw [key s hs]; rfl, (F'.c_nonempty _).some_mem⟩
  · rintro ⟨Q, hQ, hcard, δ, q0, col, hgood⟩
    refine ⟨Q, hQ, (completeDet δ q0 col).toFilter, DetFilter.toFilter_isDeterministic _,
      hcard, ?_⟩
    rw [DetFilter.toFilter_simulates_iff]
    intro s hs
    refine ⟨runT δ q0 s, completeDet_run δ q0 col q0 s, ?_⟩
    intro o ho
    have : o = col (runT δ q0 s) := ho
    rw [this]; exact hgood s hs

/-- **Theorem A, search space.** `PFDMDec S k` iff some complete transition function on
exactly `Fin k`, with an initial state and one colour per state, simulates `S`. -/
theorem pfdmDec_iff_fin (S : Spec Y C) (k : ℕ) : PFDMDec S k ↔ CompleteSim S (Fin k) := by
  classical
  rw [pfdmDec_iff_completeSim]
  constructor
  · rintro ⟨Q, hQ, hcard, δ, q0, col, hgood⟩
    let e : Q ↪ Fin k := (Fintype.equivFin Q).toEmbedding.trans (Fin.castLEEmb hcard)
    have : Nonempty Q := ⟨q0⟩
    let g : Fin k → Q := Function.invFun e
    have hg : ∀ q, g (e q) = q := Function.leftInverse_invFun e.injective
    let δ' : Fin k → Y → Fin k := fun x y => e (δ (g x) y)
    have hrun : ∀ (q : Q) (s : List Y), runT δ' (e q) s = e (runT δ q s) := by
      intro q s
      induction s generalizing q with
      | nil => rfl
      | cons y s ih =>
        rw [runT_cons, runT_cons]
        have : δ' (e q) y = e (δ q y) := by simp only [δ', hg]
        rw [this, ih]
    refine ⟨δ', e q0, fun x => col (g x), fun s hs => ?_⟩
    simp only [hrun, hg]
    exact hgood s hs
  · intro h
    exact ⟨Fin k, inferInstance, by simp, h⟩

/-! ### Padding with an existing letter -/

/-- `{ε} ∪ y0·L(S)`, with output `{h}` at `ε` and `S.out t` at `y0 t`. -/
def padSpec (S : Spec Y C) (y0 : Y) (h : C) : Spec Y C where
  L := {s | s = [] ∨ ∃ t ∈ S.L, s = y0 :: t}
  prefix_closed := by
    intro s t hst
    rcases hst with hst | ⟨t', ht', hst⟩
    · left; exact (List.append_eq_nil_iff.mp hst).1
    · cases s with
      | nil => left; rfl
      | cons a s =>
        right
        simp only [List.cons_append, List.cons.injEq] at hst
        obtain ⟨rfl, rfl⟩ := hst
        exact ⟨s, S.prefix_closed s t ht', rfl⟩
  out s := {o | (s = [] ∧ o = h) ∨ ∃ t, s = y0 :: t ∧ o ∈ S.out t}

theorem padSpec_out_nil (S : Spec Y C) (y0 : Y) (h : C) (o : C) :
    o ∈ (padSpec S y0 h).out [] ↔ o = h := by
  simp [padSpec]

theorem padSpec_out_cons (S : Spec Y C) (y0 : Y) (h : C) (o : C) (t : List Y) :
    o ∈ (padSpec S y0 h).out (y0 :: t) ↔ o ∈ S.out t := by
  simp [padSpec]

/-- **Padding lemma** (Lemma P of `README.md`): a new initial state with a fresh colour, entered
on an existing letter `y0`, raises the minimum by exactly one. -/
theorem pfdmDec_pad_iff (S : Spec Y C) (y0 : Y) (h : C) (hnil : [] ∈ S.L)
    (hfresh : ∀ t ∈ S.L, h ∉ S.out t) (k : ℕ) :
    PFDMDec (padSpec S y0 h) (k + 1) ↔ PFDMDec S k := by
  classical
  rw [pfdmDec_iff_completeSim, pfdmDec_iff_completeSim]
  constructor
  · rintro ⟨Q', hQ', hcard, δ', q0', col', hgood⟩
    have hcol0 : col' q0' = h := (padSpec_out_nil S y0 h _).mp (hgood [] (Or.inl rfl))
    -- strings y0 t with t ∈ L(S) never return to q0'
    have hne : ∀ t ∈ S.L, runT δ' (δ' q0' y0) t ≠ q0' := by
      intro t ht heq
      have := hgood (y0 :: t) (Or.inr ⟨t, ht, rfl⟩)
      rw [runT_cons, heq, hcol0, padSpec_out_cons] at this
      exact hfresh t ht this
    let Q := {x : Q' // x ≠ q0'}
    let δ : Q → Y → Q := fun x y => if hx : δ' x.1 y ≠ q0' then ⟨δ' x.1 y, hx⟩ else x
    let q0 : Q := ⟨δ' q0' y0, by simpa [runT] using hne [] hnil⟩
    have hval : ∀ t, t ∈ S.L → (runT δ q0 t).1 = runT δ' (δ' q0' y0) t := by
      intro t
      induction t using List.reverseRecOn with
      | nil => intro _; rfl
      | append_singleton t y ih =>
        intro ht
        have ht' : t ∈ S.L := S.prefix_closed t [y] ht
        have h2 := hne (t ++ [y]) ht
        rw [runT_concat, ← ih ht'] at h2
        rw [runT_concat, runT_concat, ← ih ht']
        show (if hx : δ' (runT δ q0 t).1 y ≠ q0' then (⟨δ' (runT δ q0 t).1 y, hx⟩ : Q)
          else runT δ q0 t).1 = _
        rw [dif_pos h2]
    refine ⟨Q, inferInstance, ?_, δ, q0, fun x => col' x.1, fun t ht => ?_⟩
    · have h1 : Fintype.card Q = Fintype.card Q' - 1 := by
        rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq]
      omega
    · have := hgood (y0 :: t) (Or.inr ⟨t, ht, rfl⟩)
      rw [runT_cons, padSpec_out_cons, ← hval t ht] at this
      exact this
  · rintro ⟨Q, hQ, hcard, δ, q0, col, hgood⟩
    let δ' : Option Q → Y → Option Q := fun x y =>
      match x with
      | none => some q0
      | some q => some (δ q y)
    let col' : Option Q → C := fun x =>
      match x with
      | none => h
      | some q => col q
    have hrun : ∀ (q : Q) (t : List Y), runT δ' (some q) t = some (runT δ q t) := by
      intro q t
      induction t generalizing q with
      | nil => rfl
      | cons y t ih => rw [runT_cons, runT_cons]; exact ih (δ q y)
    refine ⟨Option Q, inferInstance, by rw [Fintype.card_option]; omega, δ', none, col', ?_⟩
    rintro s (rfl | ⟨t, ht, rfl⟩)
    · exact (padSpec_out_nil S y0 h _).mpr rfl
    · rw [runT_cons]
      show col' (runT δ' (some q0) t) ∈ _
      rw [hrun, padSpec_out_cons]
      exact hgood t ht

/-! ### Claim A of the Compression Theorem -/

/-- `κ` is `r`-cover-free: no codeword is covered by the union of at most `r` other codewords. -/
def CoverFree {ι α : Type*} [DecidableEq α] (κ : ι → Finset α) (r : ℕ) : Prop :=
  ∀ (v : ι) (D : Finset ι), v ∉ D → D.card ≤ r → ¬ κ v ⊆ D.biUnion κ

/-- **Claim A.** For `D` with `|D| ≤ r`: if `v ∈ D` some bit of `κ v` lies in no other codeword
of `D` (its owner set in `D` is exactly `{v}`); if `v ∉ D` some bit of `κ v` lies in no codeword
of `D` (its owner set is empty). -/
theorem claimA {ι α : Type*} [DecidableEq ι] [DecidableEq α] (κ : ι → Finset α) (r : ℕ)
    (hcf : CoverFree κ r) (D : Finset ι) (hD : D.card ≤ r) (v : ι) :
    (v ∈ D → ∃ i ∈ κ v, D.filter (fun u => i ∈ κ u) = {v}) ∧
    (v ∉ D → ∃ i ∈ κ v, D.filter (fun u => i ∈ κ u) = ∅) := by
  constructor
  · intro hv
    have hc : (D.erase v).card ≤ r := (Finset.card_erase_le).trans hD
    obtain ⟨i, hi, hni⟩ := Finset.not_subset.mp (hcf v (D.erase v) (Finset.notMem_erase v D) hc)
    refine ⟨i, hi, ?_⟩
    ext u
    simp only [Finset.mem_filter, Finset.mem_singleton]
    constructor
    · rintro ⟨huD, hiu⟩
      by_contra hne
      exact hni (Finset.mem_biUnion.mpr ⟨u, Finset.mem_erase.mpr ⟨hne, huD⟩, hiu⟩)
    · rintro rfl; exact ⟨hv, hi⟩
  · intro hv
    obtain ⟨i, hi, hni⟩ := Finset.not_subset.mp (hcf v D hv hD)
    refine ⟨i, hi, ?_⟩
    ext u
    simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
    intro huD hiu
    exact hni (Finset.mem_biUnion.mpr ⟨u, huD, hiu⟩)

end Pfdm

#print axioms Pfdm.pfdmDec_iff_completeSim
#print axioms Pfdm.pfdmDec_iff_fin
#print axioms Pfdm.pfdmDec_pad_iff
#print axioms Pfdm.claimA
