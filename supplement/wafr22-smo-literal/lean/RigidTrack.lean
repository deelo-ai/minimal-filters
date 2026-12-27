import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.EquivFin
import Pfdm.Filter

/-!
# The rigid-track lemma (track `semantics`, Theorem P of `README.md`)

Setting: a *deterministic* specification filter `F`, given by a partial transition function
`δ : Q → Y → Option Q`, an initial state `q0` and colour sets `col : Q → Set C`; and an arbitrary
(possibly nondeterministic) filter `F' : Pfdm.Filter V Y C` that output simulates `F` in the
*literal* sense of Zhang–Shell (WAFR 2022, Def. 3), reading (R2):

* `hlang`  : `L(F') ⊆ L(F)`  (this is what `C(F',s) ⊆ C(F,s)` for *all* `s` forces), and
* `hcol`   : for every `s ∈ L(F)` and every `v ∈ V_{F'}(s)`, `c'(v) ⊆ col (δ*(s))`.

A set of *rigid* states with pairwise disjoint colour sets, all in `L(F) ⊆ L(F')`, and
`|V| ≤ #rigid` (the budget `k` of the reduction).  Conclusions:

* `rigid_unique`   : a vertex is reached together with at most one rigid state;
* `rigid_exists`   : (pigeonhole) every vertex is reached together with some rigid state;
* `track`          : if rigid states only step to rigid states, then along every path
  `v --w--> v''` of `F'` the rigid state of `v` runs deterministically in `F` on `w`
  and ends in the rigid state of `v''`.

This is exactly the combinatorial heart of the PSPACE-hardness proof of `README.md` §3.
-/

namespace Pfdm
namespace RigidTrack

open Filter

variable {Q V Y C : Type*}

/-- The deterministic run `δ*(q, s)`. -/
def runFrom (δ : Q → Y → Option Q) (q : Q) (s : List Y) : Option Q :=
  s.foldl (fun o y => o.bind (fun p => δ p y)) (some q)

theorem foldl_none (δ : Q → Y → Option Q) (s : List Y) :
    s.foldl (fun o y => o.bind (fun p => δ p y)) none = none := by
  induction s with
  | nil => rfl
  | cons y s ih => simpa using ih

theorem runFrom_concat (δ : Q → Y → Option Q) (q : Q) (s : List Y) (y : Y) :
    runFrom δ q (s ++ [y]) = (runFrom δ q s).bind (fun p => δ p y) := by
  simp [runFrom, List.foldl_append]

theorem runFrom_append (δ : Q → Y → Option Q) (q : Q) (s t : List Y) :
    runFrom δ q (s ++ t) = (runFrom δ q s).bind (fun p => runFrom δ p t) := by
  unfold runFrom
  rw [List.foldl_append]
  cases h : s.foldl (fun o y => o.bind (fun p => δ p y)) (some q) with
  | none => simp [foldl_none]
  | some p => rfl

theorem runFrom_cons (δ : Q → Y → Option Q) (q : Q) (y : Y) (t : List Y) :
    runFrom δ q (y :: t) = (δ q y).bind (fun p => runFrom δ p t) := by
  have := runFrom_append δ q [y] t
  simpa [runFrom] using this

variable (δ : Q → Y → Option Q) (q0 : Q) (col : Q → Set C) (F' : Filter V Y C)

/-- `Qset v`: the states of `F` reached by the `F`-strings that reach `v` in `F'`. -/
def Qset (v : V) : Set Q := {q | ∃ s, runFrom δ q0 s = some q ∧ v ∈ F'.reach s}

variable {δ q0 col F'}

section
variable (rig : Q → Prop)
  (hlang : ∀ s, (F'.reach s).Nonempty → (runFrom δ q0 s).isSome)
  (hcol : ∀ s q, runFrom δ q0 s = some q → ∀ v ∈ F'.reach s, F'.c v ⊆ col q)
  (hdisj : ∀ r r', rig r → rig r' → r ≠ r' → Disjoint (col r) (col r'))
  (hreach : ∀ r, rig r → ∃ s, runFrom δ q0 s = some r ∧ (F'.reach s).Nonempty)

include hcol hdisj in
theorem rigid_unique {v : V} {r r' : Q} (hr : rig r) (hr' : rig r')
    (h : r ∈ Qset δ q0 F' v) (h' : r' ∈ Qset δ q0 F' v) : r = r' := by
  by_contra hne
  obtain ⟨s, hs, hv⟩ := h
  obtain ⟨s', hs', hv'⟩ := h'
  obtain ⟨o, ho⟩ := F'.c_nonempty v
  exact Set.disjoint_left.mp (hdisj r r' hr hr' hne) (hcol s r hs v hv ho)
    (hcol s' r' hs' v hv' ho)

include hcol hdisj hreach in
/-- Pigeonhole: with `|V| ≤ #rigid`, every vertex carries a rigid state. -/
theorem rigid_exists [Fintype V] [Fintype {r // rig r}]
    (hcard : Fintype.card V ≤ Fintype.card {r // rig r}) (v : V) :
    ∃ r, rig r ∧ r ∈ Qset δ q0 F' v := by
  classical
  have hex : ∀ r : {r // rig r}, ∃ u : V, r.1 ∈ Qset δ q0 F' u := by
    intro ⟨r, hr⟩
    obtain ⟨s, hs, u, hu⟩ := hreach r hr
    exact ⟨u, s, hs, hu⟩
  choose f hf using hex
  have hinj : Function.Injective f := by
    intro a b hab
    apply Subtype.ext
    have hb := hf b
    rw [← hab] at hb
    exact rigid_unique rig hcol hdisj a.2 b.2 (hf a) hb
  have hbij : Function.Bijective f :=
    (Fintype.bijective_iff_injective_and_card f).mpr
      ⟨hinj, le_antisymm (Fintype.card_le_of_injective f hinj) hcard⟩
  obtain ⟨r, rfl⟩ := hbij.2 v
  exact ⟨r.1, r.2, hf r⟩

include hlang in
/-- One step: if `v --y--> v'` in `F'` and `q ∈ Qset v`, then `δ q y` is defined and lies in
`Qset v'` (this uses `L(F') ⊆ L(F)` and nothing else). -/
theorem step {v v' : V} {y : Y} {q : Q} (he : y ∈ F'.τ v v') (hq : q ∈ Qset δ q0 F' v) :
    ∃ q', δ q y = some q' ∧ q' ∈ Qset δ q0 F' v' := by
  obtain ⟨s, hs, hv⟩ := hq
  have hv' : v' ∈ F'.reach (s ++ [y]) := by
    rw [reach_concat]; exact ⟨v, hv, he⟩
  have hsome := hlang (s ++ [y]) ⟨v', hv'⟩
  rw [runFrom_concat, hs] at hsome
  obtain ⟨q', hq'⟩ := Option.isSome_iff_exists.mp hsome
  refine ⟨q', by simpa using hq', s ++ [y], ?_, hv'⟩
  rw [runFrom_concat, hs]; simpa using hq'

include hlang in
/-- The track lemma: if rigid states only step to rigid states, then along every path
`v --w--> v''` of `F'`, starting from a rigid `r ∈ Qset v`, the deterministic run of `F`
on `w` from `r` is defined and ends in a rigid state of `Qset v''`. -/
theorem track (hclosed : ∀ r y q', rig r → δ r y = some q' → rig q')
    {v v'' : V} {w : List Y} (hp : F'.Reaches v w v'') {r : Q} (hr : rig r)
    (hrv : r ∈ Qset δ q0 F' v) :
    ∃ r'', runFrom δ r w = some r'' ∧ rig r'' ∧ r'' ∈ Qset δ q0 F' v'' := by
  induction hp generalizing r with
  | nil v => exact ⟨r, rfl, hr, hrv⟩
  | @cons v w' u y s he _ ih =>
    obtain ⟨q', hq', hq'Q⟩ := step hlang he hrv
    obtain ⟨r'', h1, h2, h3⟩ := ih (hclosed r y q' hr hq') hq'Q
    refine ⟨r'', ?_, h2, h3⟩
    rw [runFrom_cons, hq']; simpa using h1

end

end RigidTrack
end Pfdm

#print axioms Pfdm.RigidTrack.rigid_exists
#print axioms Pfdm.RigidTrack.track
