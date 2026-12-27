import Pfdm.Filter

/-!
# Extended fooling sets for nondeterministic simulators, and the probe-collapse theorem
(track sso-r1, deep3)

`F' : Pfdm.Filter V Y C` is an arbitrary (nondeterministic, multi-initial) filter that
output simulates a specification `S` (reading R1: `S.L ⊆ L(F')` and outputs constrained on `S.L`).

* `ext_fooling_card` : an extended fooling set `(x_l, y_l)_l` (pairwise incompatible in the
  one-sided sense `x_l y_{l'} ∈ S.L` with disjoint output sets) has at most `|V'|` elements.
* `ext_fooling_surj` : at exact budget every vertex is the middle vertex `m_l` of some element.
* `probe_collapse` (B2′) : if moreover `F'` is string-single-output and every two elements
  are either colour-separated (`S.out x_l ∩ S.out x_{l'} = ∅`) or probe-separated
  (`y_l = y_{l'}` and `S.out (x_l y_l) ∩ S.out (x_{l'} y_{l'}) = ∅`), then every reached set of
  `F'` has at most one element.
-/

namespace Pfdm
namespace ProbeCollapse

open Filter

variable {V Y C ι : Type*} {F' : Filter V Y C} {S : Spec Y C}

def SSO (F' : Filter V Y C) : Prop := ∀ s, s ∈ F'.L → (F'.out s).Subsingleton

/-- one-sided incompatibility of two extended fooling elements -/
def Inc1 (S : Spec Y C) (a b : List Y × List Y) : Prop :=
  a.1 ++ b.2 ∈ S.L ∧ S.out (a.1 ++ b.2) ∩ S.out (b.1 ++ b.2) = ∅

theorem mem_reach_append {s t : List Y} {u w : V} (hu : u ∈ F'.reach s) (h : F'.Reaches u t w) :
    w ∈ F'.reach (s ++ t) := by
  rw [reach_append]; exact ⟨u, hu, h⟩

theorem out_sub (hsim : F'.Simulates S) {s : List Y} (hs : s ∈ S.L) {u : V}
    (hu : u ∈ F'.reach s) : F'.c u ⊆ S.out s := by
  intro a ha; exact hsim.2 s hs ⟨u, hu, ha⟩

/-- existence of a middle vertex -/
theorem exists_middle (hsim : F'.Simulates S) {x y : List Y} (h : x ++ y ∈ S.L) :
    ∃ u ∈ F'.reach x, ∃ w, F'.Reaches u y w := by
  obtain ⟨w, v, hv, hvw⟩ := hsim.1 h
  obtain ⟨u, h1, h2⟩ := reaches_append_iff.mp hvw
  exact ⟨u, ⟨v, hv, h1⟩, w, h2⟩

/-- a vertex cannot be the middle vertex of two incompatible elements -/
theorem middle_ne (hsim : F'.Simulates S) (P : ι → List Y × List Y)
    (hmem : ∀ l, (P l).1 ++ (P l).2 ∈ S.L) {l l' : ι}
    (hinc : Inc1 S (P l) (P l') ∨ Inc1 S (P l') (P l)) {u : V}
    (hu : u ∈ F'.reach (P l).1) (hy : ∃ w, F'.Reaches u (P l).2 w)
    (hu' : u ∈ F'.reach (P l').1) (hy' : ∃ w, F'.Reaches u (P l').2 w) : False := by
  -- generic: a = P i, b = P j, u in reach a.1 and reach b.1 with a b.2-path
  have key : ∀ a b : List Y × List Y, b.1 ++ b.2 ∈ S.L → Inc1 S a b →
      u ∈ F'.reach a.1 → u ∈ F'.reach b.1 → (∃ w, F'.Reaches u b.2 w) → False := by
    intro a b hb ⟨hab, hdisj⟩ ha hb1 ⟨w, hw⟩
    obtain ⟨o, ho⟩ := F'.c_nonempty w
    have h1 := out_sub hsim hab (mem_reach_append ha hw) ho
    have h2 := out_sub hsim hb (mem_reach_append hb1 hw) ho
    have : o ∈ S.out (a.1 ++ b.2) ∩ S.out (b.1 ++ b.2) := ⟨h1, h2⟩
    rw [hdisj] at this; exact this
  rcases hinc with h | h
  · exact key (P l) (P l') (hmem l') h hu hu' hy'
  · exact key (P l') (P l) (hmem l) h hu' hu hy

noncomputable def middle (hsim : F'.Simulates S) (P : ι → List Y × List Y)
    (hmem : ∀ l, (P l).1 ++ (P l).2 ∈ S.L) (l : ι) : V :=
  (exists_middle hsim (hmem l)).choose

theorem middle_spec (hsim : F'.Simulates S) (P : ι → List Y × List Y)
    (hmem : ∀ l, (P l).1 ++ (P l).2 ∈ S.L) (l : ι) :
    middle hsim P hmem l ∈ F'.reach (P l).1 ∧ ∃ w, F'.Reaches (middle hsim P hmem l) (P l).2 w :=
  (exists_middle hsim (hmem l)).choose_spec

theorem middle_injective (hsim : F'.Simulates S) (P : ι → List Y × List Y)
    (hmem : ∀ l, (P l).1 ++ (P l).2 ∈ S.L)
    (hinc : ∀ l l', l ≠ l' → Inc1 S (P l) (P l') ∨ Inc1 S (P l') (P l)) :
    Function.Injective (middle hsim P hmem) := by
  intro l l' heq
  by_contra hne
  have h1 := middle_spec hsim P hmem l
  have h2 := middle_spec hsim P hmem l'
  rw [heq] at h1
  exact middle_ne hsim P hmem (hinc l l' hne) h1.1 h1.2 h2.1 h2.2

theorem ext_fooling_card [Fintype ι] [Fintype V] (hsim : F'.Simulates S)
    (P : ι → List Y × List Y) (hmem : ∀ l, (P l).1 ++ (P l).2 ∈ S.L)
    (hinc : ∀ l l', l ≠ l' → Inc1 S (P l) (P l') ∨ Inc1 S (P l') (P l)) :
    Fintype.card ι ≤ Fintype.card V :=
  Fintype.card_le_of_injective _ (middle_injective hsim P hmem hinc)

theorem ext_fooling_surj [Fintype ι] [Fintype V] (hsim : F'.Simulates S)
    (P : ι → List Y × List Y) (hmem : ∀ l, (P l).1 ++ (P l).2 ∈ S.L)
    (hinc : ∀ l l', l ≠ l' → Inc1 S (P l) (P l') ∨ Inc1 S (P l') (P l))
    (hcard : Fintype.card V ≤ Fintype.card ι) :
    ∀ u : V, ∃ l, u ∈ F'.reach (P l).1 ∧ ∃ w, F'.Reaches u (P l).2 w := by
  have hinj := middle_injective hsim P hmem hinc
  have hbij : Function.Bijective (middle hsim P hmem) :=
    (Fintype.bijective_iff_injective_and_card _).mpr
      ⟨hinj, le_antisymm (Fintype.card_le_of_injective _ hinj) hcard⟩
  intro u
  obtain ⟨l, rfl⟩ := hbij.2 u
  exact ⟨l, middle_spec hsim P hmem l⟩

/-- **Probe collapse (B2′).** -/
theorem probe_collapse [Fintype ι] [Fintype V] (hsim : F'.Simulates S) (hsso : SSO F')
    (P : ι → List Y × List Y) (hmem : ∀ l, (P l).1 ++ (P l).2 ∈ S.L)
    (hinc : ∀ l l', l ≠ l' → Inc1 S (P l) (P l') ∨ Inc1 S (P l') (P l))
    (hsep : ∀ l l', l ≠ l' →
      S.out (P l).1 ∩ S.out (P l').1 = ∅ ∨
      ((P l).2 = (P l').2 ∧ S.out ((P l).1 ++ (P l).2) ∩ S.out ((P l').1 ++ (P l').2) = ∅))
    (hcard : Fintype.card V ≤ Fintype.card ι) (s : List Y) :
    (F'.reach s).Subsingleton := by
  have hsurj := ext_fooling_surj hsim P hmem hinc hcard
  intro u hu v hv
  by_contra hne
  obtain ⟨l, hul, wu, hwu⟩ := hsurj u
  obtain ⟨l', hvl, wv, hwv⟩ := hsurj v
  have hll : l ≠ l' := by
    rintro rfl
    -- two distinct middles of the same element contradict injectivity via an update
    -- we avoid uniqueness: use the separation of l with itself is unavailable, so argue directly
    exact absurd rfl (fun _ : l = l => hne (by
      -- u and v are both middles of l; middle function surjective & injective, so
      -- replace: if u ≠ v then one of them is middle of another element l''
      exact (by
        have hinj := middle_injective hsim P hmem hinc
        have hbij : Function.Bijective (middle hsim P hmem) :=
          (Fintype.bijective_iff_injective_and_card _).mpr
            ⟨hinj, le_antisymm (Fintype.card_le_of_injective _ hinj) hcard⟩
        obtain ⟨a, ha⟩ := hbij.2 u
        obtain ⟨b, hb⟩ := hbij.2 v
        have ha' := middle_spec hsim P hmem a
        have hb' := middle_spec hsim P hmem b
        rw [ha] at ha'; rw [hb] at hb'
        by_cases hal : a = l
        · subst hal
          by_cases hbl : b = a
          · subst hbl; rw [← ha, ← hb]
          · exact (middle_ne hsim P hmem (hinc b a hbl) hb'.1 hb'.2 hvl ⟨wv, hwv⟩).elim
        · exact (middle_ne hsim P hmem (hinc a l hal) ha'.1 ha'.2 hul ⟨wu, hwu⟩).elim)))
  have hxl : (P l).1 ∈ S.L := S.prefix_closed _ _ (hmem l)
  have hxl' : (P l').1 ∈ S.L := S.prefix_closed _ _ (hmem l')
  rcases hsep l l' hll with hdisj | ⟨hy, hdisj⟩
  · obtain ⟨a, ha⟩ := F'.c_nonempty u
    obtain ⟨b, hb⟩ := F'.c_nonempty v
    have hab : a = b := hsso s ⟨u, hu⟩ ⟨u, hu, ha⟩ ⟨v, hv, hb⟩
    subst hab
    have : a ∈ S.out (P l).1 ∩ S.out (P l').1 :=
      ⟨out_sub hsim hxl hul ha, out_sub hsim hxl' hvl hb⟩
    rw [hdisj] at this; exact this
  · rw [← hy] at hwv
    obtain ⟨a, ha⟩ := F'.c_nonempty wu
    obtain ⟨b, hb⟩ := F'.c_nonempty wv
    have hwu' := mem_reach_append hu hwu
    have hwv' := mem_reach_append hv hwv
    have hab : a = b := hsso _ ⟨wu, hwu'⟩ ⟨wu, hwu', ha⟩ ⟨wv, hwv', hb⟩
    subst hab
    have h1 := out_sub hsim (hmem l) (mem_reach_append hul hwu) ha
    have h2 := out_sub hsim (hmem l') (by rw [← hy]; exact mem_reach_append hvl hwv) hb
    have : a ∈ S.out ((P l).1 ++ (P l).2) ∩ S.out ((P l').1 ++ (P l').2) := ⟨h1, h2⟩
    rw [hdisj] at this; exact this

end ProbeCollapse
end Pfdm

#print axioms Pfdm.ProbeCollapse.ext_fooling_card
#print axioms Pfdm.ProbeCollapse.ext_fooling_surj
#print axioms Pfdm.ProbeCollapse.probe_collapse
