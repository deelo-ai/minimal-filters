import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.EquivFin
import Pfdm.Filter

/-!
# Generic lemmas for output simulation under the relaxed reading R1 (track semR1)

Specification: a deterministic partial filter `δ : Q → Y → Option Q`, initial `q0`, colour
sets `col`.  `F' : Pfdm.Filter V Y C` is an arbitrary (nondeterministic) filter that output
simulates it under **R1** (union semantics):

* `hinc` : `L(F) ⊆ L(F')`;
* `hcol` : for `s ∈ L(F)` and `v ∈ V_{F'}(s)`, `c'(v) ⊆ col (δ*(s))`.

No hypothesis `L(F') ⊆ L(F)` is made.  These are the generic steps used in the PSPACE-hardness
proof of `README.md` (Claims A, C, D are instances of `no_edge_of_conflict` and
`edge_of_confined`; the budget argument is `rigid_unique`, `rigid_exists`, `rigid_confined`).
-/

namespace Pfdm
namespace R1

open Filter

variable {Q V Y C : Type*}

def runFrom (δ : Q → Y → Option Q) (q : Q) (s : List Y) : Option Q :=
  s.foldl (fun o y => o.bind (fun p => δ p y)) (some q)

theorem runFrom_concat (δ : Q → Y → Option Q) (q : Q) (s : List Y) (y : Y) :
    runFrom δ q (s ++ [y]) = (runFrom δ q s).bind (fun p => δ p y) := by
  simp [runFrom, List.foldl_append]

variable (δ : Q → Y → Option Q) (q0 : Q) (col : Q → Set C) (F' : Filter V Y C)

/-- `Qset v` = { δ*(s) : s ∈ L(F), v ∈ V_{F'}(s) }. -/
def Qset (v : V) : Set Q := {q | ∃ s, runFrom δ q0 s = some q ∧ v ∈ F'.reach s}

variable {δ q0 col F'}

section
variable (hinc : ∀ s q, runFrom δ q0 s = some q → (F'.reach s).Nonempty)
  (hcol : ∀ s q, runFrom δ q0 s = some q → ∀ v ∈ F'.reach s, F'.c v ⊆ col q)

include hcol in
theorem colour_sub {v : V} {q : Q} (h : q ∈ Qset δ q0 F' v) : F'.c v ⊆ col q := by
  obtain ⟨s, hs, hv⟩ := h; exact hcol s q hs v hv

/-- Step lemma under R1: defined transitions are followed by every edge. -/
theorem step {v v' : V} {y : Y} {q q' : Q} (he : y ∈ F'.τ v v') (hq : q ∈ Qset δ q0 F' v)
    (hd : δ q y = some q') : q' ∈ Qset δ q0 F' v' := by
  obtain ⟨s, hs, hv⟩ := hq
  refine ⟨s ++ [y], ?_, ?_⟩
  · rw [runFrom_concat, hs]; simpa using hd
  · rw [reach_concat]; exact ⟨v, hv, he⟩

include hcol in
/-- Blocking: two residents whose `y`-images have disjoint colours kill every `y`-edge. -/
theorem no_edge_of_conflict {v : V} {y : Y} {q1 q2 p1 p2 : Q}
    (h1 : q1 ∈ Qset δ q0 F' v) (h2 : q2 ∈ Qset δ q0 F' v)
    (d1 : δ q1 y = some p1) (d2 : δ q2 y = some p2) (hdis : Disjoint (col p1) (col p2)) :
    ∀ v', y ∉ F'.τ v v' := by
  intro v' he
  obtain ⟨o, ho⟩ := F'.c_nonempty v'
  exact Set.disjoint_left.mp hdis (colour_sub hcol (step he h1 d1) ho)
    (colour_sub hcol (step he h2 d2) ho)

include hinc in
/-- Forced survival: if every `F`-string ending in `q` reaches only `v`, and `δ q y` is
defined, then `v` has a `y`-successor. -/
theorem edge_of_confined {v : V} {y : Y} {q q' : Q} (hex : ∃ s, runFrom δ q0 s = some q)
    (hconf : ∀ s, runFrom δ q0 s = some q → ∀ u ∈ F'.reach s, u = v) (hd : δ q y = some q') :
    ∃ v', y ∈ F'.τ v v' := by
  obtain ⟨s, hs⟩ := hex
  have h2 : runFrom δ q0 (s ++ [y]) = some q' := by rw [runFrom_concat, hs]; simpa using hd
  obtain ⟨w, hw⟩ := hinc _ _ h2
  rw [reach_concat] at hw
  obtain ⟨u, hu, he⟩ := hw
  exact ⟨w, by rwa [hconf s hs u hu] at he⟩

variable (rig : Q → Prop)
  (hdisj : ∀ r r', rig r → rig r' → r ≠ r' → Disjoint (col r) (col r'))
  (hreach : ∀ r, rig r → ∃ s, runFrom δ q0 s = some r)

include hcol hdisj in
theorem rigid_unique {v : V} {r r' : Q} (hr : rig r) (hr' : rig r')
    (h : r ∈ Qset δ q0 F' v) (h' : r' ∈ Qset δ q0 F' v) : r = r' := by
  by_contra hne
  obtain ⟨o, ho⟩ := F'.c_nonempty v
  exact Set.disjoint_left.mp (hdisj r r' hr hr' hne) (colour_sub hcol h ho)
    (colour_sub hcol h' ho)

include hinc hreach in
theorem rigid_somewhere {r : Q} (hr : rig r) : ∃ u, r ∈ Qset δ q0 F' u := by
  obtain ⟨s, hs⟩ := hreach r hr
  obtain ⟨u, hu⟩ := hinc s r hs
  exact ⟨u, s, hs, hu⟩

include hinc hcol hdisj hreach in
/-- Budget `|V| ≤ #rigid`: every rigid state lies in the `Qset` of exactly one vertex,
and every vertex carries a rigid state. -/
theorem rigid_confined [Fintype V] [Fintype {r // rig r}]
    (hcard : Fintype.card V ≤ Fintype.card {r // rig r}) :
    (∀ v, ∃ r, rig r ∧ r ∈ Qset δ q0 F' v) ∧
    (∀ r u u', rig r → r ∈ Qset δ q0 F' u → r ∈ Qset δ q0 F' u' → u = u') := by
  classical
  have hex : ∀ r : {r // rig r}, ∃ u : V, r.1 ∈ Qset δ q0 F' u :=
    fun r => rigid_somewhere hinc rig hreach r.2
  choose f hf using hex
  have hinj : Function.Injective f := by
    intro a b hab
    apply Subtype.ext
    have hb := hf b
    rw [← hab] at hb
    exact rigid_unique hcol rig hdisj a.2 b.2 (hf a) hb
  have hbij : Function.Bijective f :=
    (Fintype.bijective_iff_injective_and_card f).mpr
      ⟨hinj, le_antisymm (Fintype.card_le_of_injective f hinj) hcard⟩
  refine ⟨fun v => ?_, fun r u u' hr hu hu' => ?_⟩
  · obtain ⟨r, rfl⟩ := hbij.2 v
    exact ⟨r.1, r.2, hf r⟩
  · obtain ⟨a, ha⟩ := hbij.2 u
    obtain ⟨b, hb⟩ := hbij.2 u'
    have h1 : a.1 = r := rigid_unique hcol rig hdisj a.2 hr (ha ▸ hf a) hu
    have h2 : b.1 = r := rigid_unique hcol rig hdisj b.2 hr (hb ▸ hf b) hu'
    have : a = b := Subtype.ext (h1.trans h2.symm)
    rw [← ha, ← hb, this]

include hinc hcol hdisj in
/-- **Wildcard lemma** (the heart of the NO-direction).  Blockers `b i` (one per non-final
track `i`) have `t`-image the rigid `r i` (injective) and `$`-image `β`; a "z-state" has
`$`-image whose colours are disjoint from those of `β`; blocker `b i` can only be hosted at
`home i` or at the joker `uX`.  Then at most one track `i` has a home that is visited by a
z-state **and** still has a `$`-edge. -/
theorem wildcard {I : Type*} (b r : I → Q) (home : I → V) (uX : V) (t dol : Y) (β zd : Q)
    (Z : Q → Prop) (hrig : ∀ i, rig (r i)) (hrinj : Function.Injective r)
    (hbt : ∀ i, δ (b i) t = some (r i)) (hbd : ∀ i, δ (b i) dol = some β)
    (hzd : ∀ z, Z z → δ z dol = some zd) (hdis : Disjoint (col β) (col zd))
    (hhost : ∀ i u, b i ∈ Qset δ q0 F' u → u = home i ∨ u = uX)
    (hbreach : ∀ i, ∃ s, runFrom δ q0 s = some (b i)) :
    Set.Subsingleton {i | (∃ z, Z z ∧ z ∈ Qset δ q0 F' (home i)) ∧
                          ∃ v', dol ∈ F'.τ (home i) v'} := by
  -- a track in the set does not host its blocker at home, so the blocker lives only at uX
  have key : ∀ i, (∃ z, Z z ∧ z ∈ Qset δ q0 F' (home i)) → (∃ v', dol ∈ F'.τ (home i) v') →
      (b i ∈ Qset δ q0 F' uX ∧ ∀ s, runFrom δ q0 s = some (b i) → ∀ u ∈ F'.reach s, u = uX) := by
    intro i ⟨z, hz, hzQ⟩ ⟨v', he⟩
    have hnot : b i ∉ Qset δ q0 F' (home i) := by
      intro hb
      exact no_edge_of_conflict hcol hb hzQ (hbd i) (hzd z hz) hdis v' he
    have conf : ∀ s, runFrom δ q0 s = some (b i) → ∀ u ∈ F'.reach s, u = uX := by
      intro s hs u hu
      rcases hhost i u ⟨s, hs, hu⟩ with h | h
      · exact absurd (h ▸ (⟨s, hs, hu⟩ : b i ∈ Qset δ q0 F' u)) hnot
      · exact h
    obtain ⟨s, hs⟩ := hbreach i
    obtain ⟨u, hu⟩ := hinc s _ hs
    refine ⟨?_, conf⟩
    have := conf s hs u hu
    exact this ▸ ⟨s, hs, hu⟩
  intro i hi j hj
  obtain ⟨hbi, confi⟩ := key i hi.1 hi.2
  obtain ⟨hbj, _⟩ := key j hj.1 hj.2
  obtain ⟨v', he⟩ := edge_of_confined hinc (hbreach i) confi (hbt i)
  have h1 := step he hbi (hbt i)
  have h2 := step he hbj (hbt j)
  exact hrinj (rigid_unique hcol rig hdisj (hrig i) (hrig j) h1 h2)

end

end R1
end Pfdm

#print axioms Pfdm.R1.no_edge_of_conflict
#print axioms Pfdm.R1.edge_of_confined
#print axioms Pfdm.R1.rigid_confined
#print axioms Pfdm.R1.wildcard
