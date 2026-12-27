import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.EquivFin
import Pfdm.Filter

/-!
# Theorem C core (track sso-r1, deep3): residents propagate, dirty trackers kill the run,
and vertices of an optimal simulator are all occupied.

Specification: deterministic partial `δ`, start `q0`, colour sets `col` (reading R1).
`F'` arbitrary (nondeterministic) filter.  Self-contained (re-proves the two R1Core facts used).
-/

namespace Pfdm
namespace TrackerDeath

open Filter

variable {Q V Y C : Type*}

def runFrom (δ : Q → Y → Option Q) (q : Q) (s : List Y) : Option Q :=
  s.foldl (fun o y => o.bind (fun p => δ p y)) (some q)

theorem foldl_none (δ : Q → Y → Option Q) (t : List Y) :
    List.foldl (fun o y => o.bind (fun p => δ p y)) (none : Option Q) t = none := by
  induction t with
  | nil => rfl
  | cons y t ih => simpa [List.foldl_cons] using ih

theorem runFrom_append (δ : Q → Y → Option Q) (q : Q) (s t : List Y) :
    runFrom δ q (s ++ t) = (runFrom δ q s).bind (fun p => runFrom δ p t) := by
  unfold runFrom
  rw [List.foldl_append]
  cases List.foldl (fun o y => o.bind (fun p => δ p y)) (some q) s with
  | none => simp [foldl_none]
  | some p => rfl

variable (δ : Q → Y → Option Q) (q0 : Q) (col : Q → Set C) (F' : Filter V Y C)

def Qset (v : V) : Set Q := {q | ∃ s, runFrom δ q0 s = some q ∧ v ∈ F'.reach s}

variable {δ q0 col F'}

/-- residents propagate along any path -/
theorem qset_path {v u : V} {x : List Y} {q q' : Q} (hq : q ∈ Qset δ q0 F' v)
    (hp : F'.Reaches v x u) (hr : runFrom δ q x = some q') : q' ∈ Qset δ q0 F' u := by
  obtain ⟨s, hs, hv⟩ := hq
  refine ⟨s ++ x, ?_, ?_⟩
  · rw [runFrom_append, hs]; simpa using hr
  · rw [reach_append]; exact ⟨v, hv, hp⟩

section
variable (hcol : ∀ s q, runFrom δ q0 s = some q → ∀ v ∈ F'.reach s, F'.c v ⊆ col q)

include hcol in
/-- **Tracker death.**  Let `s0` be a string, `x` a continuation and `y` a letter.  Suppose
every vertex of `V'(s0)` hosts some resident `t` whose image `t'` after `x` has a `y`-image
whose colours are disjoint from those of `δ*(s0 x y) = b`.  Then `s0 x y ∉ L(F')`. -/
theorem tracker_death {s0 x : List Y} {y : Y} {b : Q}
    (hb : runFrom δ q0 (s0 ++ x ++ [y]) = some b)
    (hdirty : ∀ v ∈ F'.reach s0, ∃ t ∈ Qset δ q0 F' v, ∃ t' a, runFrom δ t x = some t' ∧
        δ t' y = some a ∧ Disjoint (col a) (col b)) :
    ¬ (s0 ++ x ++ [y]) ∈ F'.L := by
  rintro ⟨w, hw⟩
  rw [reach_append, reach_append] at hw
  obtain ⟨u, ⟨v, hv, hvu⟩, huw⟩ := hw
  obtain ⟨t, ht, t', a, hrx, hya, hdis⟩ := hdirty v hv
  have h1 : t' ∈ Qset δ q0 F' u := qset_path ht hvu hrx
  have h2 : a ∈ Qset δ q0 F' w := qset_path h1 huw (by simp [runFrom, hya])
  obtain ⟨o, ho⟩ := F'.c_nonempty w
  have hw' : w ∈ F'.reach (s0 ++ x ++ [y]) := by
    rw [reach_append, reach_append]; exact ⟨u, ⟨v, hv, hvu⟩, huw⟩
  exact Set.disjoint_left.mp hdis (by obtain ⟨s, hs, hws⟩ := h2; exact hcol s a hs w hws ho)
    (hcol _ b hb w hw' ho)
end

/-- **Occupation.**  If a vertex `u` is reached by no string of `L(F)`, deleting it preserves
R1 simulation (inclusion and colours); hence in a simulator of minimum size every vertex
hosts a resident.  Stated for the restriction to `{v // v ≠ u}`. -/
theorem restrict_reaches_sub {P : V → Prop} {v w : {v // P v}} {s : List Y}
    (h : (F'.restrict P).Reaches v s w) : F'.Reaches v.1 s w.1 := by
  induction h with
  | nil => exact Reaches.nil _
  | cons hy _ ih => exact Reaches.cons hy ih

/-- colours along the restriction are those of `F'` on a subset of the reached set -/
theorem restrict_reach_sub {P : V → Prop} {s : List Y} :
    ∀ w : {v // P v}, w ∈ (F'.restrict P).reach s → w.1 ∈ F'.reach s := by
  rintro w ⟨v, hv, hr⟩
  exact ⟨v.1, hv, restrict_reaches_sub hr⟩

theorem occupied_restrict_inc (u : V)
    (hinc : ∀ s q, runFrom δ q0 s = some q → (F'.reach s).Nonempty)
    (hfree : ∀ s q, runFrom δ q0 s = some q → u ∉ F'.reach s) :
    ∀ s q, runFrom δ q0 s = some q → ((F'.restrict (fun v => v ≠ u)).reach s).Nonempty := by
  intro s q hs
  obtain ⟨w, v, hv0, hvw⟩ := hinc s q hs
  -- every prefix of s is in L(F), so the path avoids u
  have key : ∀ (pre : List Y) (v' : V) (rest : List Y), pre ++ rest = s →
      v' ∈ F'.reach pre → ∀ w', F'.Reaches v' rest w' → (hv' : v' ≠ u) →
      ∃ w'' : {v // v ≠ u}, (F'.restrict (fun v => v ≠ u)).Reaches ⟨v', hv'⟩ rest w'' := by
    intro pre v' rest
    induction rest generalizing pre v' with
    | nil => intro _ _ w' _ hv'; exact ⟨⟨v', hv'⟩, Reaches.nil _⟩
    | cons y rest ih =>
      intro hpre hv'r w' hp hv'
      obtain ⟨m, hy, hm⟩ := reaches_cons_iff.mp hp
      have hpre' : (pre ++ [y]) ++ rest = s := by simpa using hpre
      -- pre ++ [y] is a prefix of s, hence in L(F)
      obtain ⟨q', hq'⟩ : ∃ q', runFrom δ q0 (pre ++ [y]) = some q' := by
        rw [← hpre'] at hs
        rw [runFrom_append] at hs
        cases h : runFrom δ q0 (pre ++ [y]) with
        | none => rw [h] at hs; simp at hs
        | some q' => exact ⟨q', rfl⟩
      have hmr : m ∈ F'.reach (pre ++ [y]) := by
        rw [reach_concat]; exact ⟨v', hv'r, hy⟩
      have hmu : m ≠ u := fun h => hfree _ _ hq' (h ▸ hmr)
      obtain ⟨w'', hw''⟩ := ih (pre ++ [y]) m hpre' hmr w' hm hmu
      exact ⟨w'', Reaches.cons (show y ∈ (F'.restrict (fun v => v ≠ u)).τ ⟨v', hv'⟩ ⟨m, hmu⟩ from hy) hw''⟩
  have hv0u : v ≠ u := by
    intro h; apply hfree [] q0 (by simp [runFrom]); rw [← h]; exact ⟨v, hv0, Reaches.nil _⟩
  obtain ⟨w'', hw''⟩ := key [] v s (by simp) ⟨v, hv0, Reaches.nil _⟩ w hvw hv0u
  exact ⟨w'', ⟨v, hv0u⟩, hv0, hw''⟩

theorem restrict_col {P : V → Prop} (col : Q → Set C)
    (hcol : ∀ s q, runFrom δ q0 s = some q → ∀ v ∈ F'.reach s, F'.c v ⊆ col q) :
    ∀ s q, runFrom δ q0 s = some q → ∀ w ∈ (F'.restrict P).reach s, (F'.restrict P).c w ⊆ col q :=
  fun s q hs w hw => hcol s q hs w.1 (restrict_reach_sub w hw)

/-- string single-outputness (on all strings, or on any set of strings) passes to the restriction -/
theorem restrict_sso {P : V → Prop} (A : Set (List Y))
    (hsso : ∀ s ∈ A, ∀ v ∈ F'.reach s, ∀ w ∈ F'.reach s, ∀ a ∈ F'.c v, ∀ b ∈ F'.c w, a = b) :
    ∀ s ∈ A, ∀ v ∈ (F'.restrict P).reach s, ∀ w ∈ (F'.restrict P).reach s,
      ∀ a ∈ (F'.restrict P).c v, ∀ b ∈ (F'.restrict P).c w, a = b :=
  fun s hs v hv w hw a ha b hb => hsso s hs v.1 (restrict_reach_sub v hv) w.1 (restrict_reach_sub w hw) a ha b hb

end TrackerDeath
end Pfdm

#print axioms Pfdm.TrackerDeath.tracker_death
#print axioms Pfdm.TrackerDeath.occupied_restrict_inc
#print axioms Pfdm.TrackerDeath.restrict_col
#print axioms Pfdm.TrackerDeath.restrict_sso
