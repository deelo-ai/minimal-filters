import Tiling
import Machine
import EdgeIdx

/-!
# Lemma N.2: an explicit polynomial-size NFA whose length-`m` language is `𝓕(I)`

For a tiling instance `I` the coordinates of `𝓕(I)` are `ι = AB ⊕ (J × Fin 3)`. The NFA
`N2 I e` (for any reading order `e : ι ≃ Fin m`) is the generic machine of `Machine.lean` with
the following **branches** (`Br I`), each a position-wise description plus parity checks:

* `p1 (πx, πy, k, g)` : the P1 gadget patterns with `x mod 2 = πx`, `y mod 2 = πy`, bit index `k`
  and gadget pattern `g ∈ Fin 7`: X, Y bits arbitrary (but parity of X is `πx` and of Y is `πy`,
  G1), K bits = binary code of `k`, data fixed;
* `p2 k` : the origin clause for bit `k`: X = Y = `0…0`, K = binary `k`, data fixed;
* `p3 (πx, πy, w)` : the valid-code clause for the non-codeword `w`: X, Y arbitrary with the given
  parities, K = `*…*`, data fixed;
* `p4 (s, πy, (t,u))` : the horizontal clause for a forbidden pair `(t,u)`: X has the edge shape
  `u * 1 0…0` with the `*` at position `s` (G3), so `x mod 2 = [s+1 < n]` (G4); Y arbitrary with
  parity `πy`; K = `*…*`; data fixed;
* `p5 (πx, s, (t,u))` : the vertical analogue.

Main theorems:
* `N2_lang` : `Acc (N2 I e) m p ↔ p ∘ e ∈ family I` for every `p : Fin m → Option Bool`;
* `N2_card` : the number of states is at most
  `(29·2^β + 4·2^(2^β) + 4·n·d²) · (m+1) · 4`.
-/

namespace LemmaN2

open SubcubeHit TilingN1 Gray Machine

set_option linter.unusedSectionVars false
set_option linter.deprecated false

variable (I : Inst)

abbrev ι := Coord (AB I) (Jb I)

abbrev NC := {w : KIdx I → Bool // w ∉ Set.range I.code}
abbrev NRh := {tu : Fin I.d × Fin I.d // ¬ I.Rh tu.1 tu.2}
abbrev NRv := {tu : Fin I.d × Fin I.d // ¬ I.Rv tu.1 tu.2}

noncomputable instance : Fintype (NC I) := Fintype.ofFinite _
noncomputable instance : Fintype (NRh I) := Fintype.ofFinite _
noncomputable instance : Fintype (NRv I) := Fintype.ofFinite _

/-- The branches. -/
abbrev Br := (Bool × Bool × KIdx I × Fin 7) ⊕ KIdx I ⊕ (Bool × Bool × NC I) ⊕
  (Fin I.n × Bool × NRh I) ⊕ (Bool × Fin I.n × NRv I)

/-- the seven gadget patterns -/
def gad7 (g : Fin 7) : BPat := gadget[g.val]'(by simpa [gadget] using g.2)

lemma gad7_mem (g : Fin 7) : gad7 g ∈ gadget := List.getElem_mem _

lemma mem_gad7 {γ : BPat} (h : γ ∈ gadget) : ∃ g, gad7 g = γ := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 h
  exact ⟨⟨i, by simpa [gadget] using hi⟩, rfl⟩

/-- admissible letters on the shape coordinate `i` (edge pattern with `*` at `s`) -/
def allowShape (s : ℕ) (i : ℕ) (x : Option Bool) : Prop :=
  if i < s then x ≠ none else x = shapeLetter s i

variable {I}

def allowX : Br I → Fin I.n → Option Bool → Prop
  | Sum.inl _, _, x => x ≠ none
  | Sum.inr (Sum.inl _), _, x => x = some false
  | Sum.inr (Sum.inr (Sum.inl _)), _, x => x ≠ none
  | Sum.inr (Sum.inr (Sum.inr (Sum.inl (s, _, _)))), i, x => allowShape s.val i.val x
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr _))), _, x => x ≠ none

def allowY : Br I → Fin I.n → Option Bool → Prop
  | Sum.inl _, _, x => x ≠ none
  | Sum.inr (Sum.inl _), _, x => x = some false
  | Sum.inr (Sum.inr (Sum.inl _)), _, x => x ≠ none
  | Sum.inr (Sum.inr (Sum.inr (Sum.inl _))), _, x => x ≠ none
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (_, s, _)))), i, x => allowShape s.val i.val x

def allowK : Br I → Fin I.β → Option Bool → Prop
  | Sum.inl (_, _, k, _), i, x => x = some (binF I.β k i)
  | Sum.inr (Sum.inl k), i, x => x = some (binF I.β k i)
  | Sum.inr (Sum.inr _), _, x => x = none

/-- the fixed data letter of a branch at block `j`, row `r` -/
def dataL : Br I → Jb I → Fin 3 → Option Bool
  | Sum.inl (πx, πy, k, g), j, r => if j = (πx, πy, k) then gad7 g r else some true
  | Sum.inr (Sum.inl k), j, r => if j = (false, false, k) then T (I.code I.t0 k) r else none
  | Sum.inr (Sum.inr (Sum.inl (πx, πy, w))), j, r =>
      if j.1 = πx ∧ j.2.1 = πy then T (!w.1 j.2.2) r else none
  | Sum.inr (Sum.inr (Sum.inr (Sum.inl (s, πy, tu)))), j, r =>
      if j.2.1 = πy then
        (if j.1 = decide (s.val + 1 < I.n) then T (!I.code tu.1.1 j.2.2) r
         else T (!I.code tu.1.2 j.2.2) r)
      else none
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (πx, s, tu)))), j, r =>
      if j.1 = πx then
        (if j.2.1 = decide (s.val + 1 < I.n) then T (!I.code tu.1.1 j.2.2) r
         else T (!I.code tu.1.2 j.2.2) r)
      else none

def allowI : Br I → ι I → Option Bool → Prop
  | b, Sum.inl (Sum.inl i), x => allowX b i x
  | b, Sum.inl (Sum.inr (Sum.inl i)), x => allowY b i x
  | b, Sum.inl (Sum.inr (Sum.inr i)), x => allowK b i x
  | b, Sum.inr (j, r), x => x = dataL b j r

def isX : ι I → Bool
  | Sum.inl (Sum.inl _) => true
  | _ => false

def isY : ι I → Bool
  | Sum.inl (Sum.inr (Sum.inl _)) => true
  | _ => false

def tx : Br I → Option Bool
  | Sum.inl (πx, _, _, _) => some πx
  | Sum.inr (Sum.inr (Sum.inl (πx, _, _))) => some πx
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (πx, _, _)))) => some πx
  | _ => none

def ty : Br I → Option Bool
  | Sum.inl (_, πy, _, _) => some πy
  | Sum.inr (Sum.inr (Sum.inl (_, πy, _))) => some πy
  | Sum.inr (Sum.inr (Sum.inr (Sum.inl (_, πy, _)))) => some πy
  | _ => none

variable (I)

/-- **The automaton of Lemma N.2.** -/
def N2 {m : ℕ} (e : ι I ≃ Fin m) : ThmB.NFA (St (Br I) m) :=
  M e (allowI (I := I)) isX isY tx ty

/-! ### Parities -/

variable {I}

lemma card_isX (q : ι I → Option Bool) :
    (Finset.univ.filter (fun j => isX j = true ∧ q j = some true)).card =
      (Finset.univ.filter (fun i : Fin I.n => q (Sum.inl (Sum.inl i)) = some true)).card := by
  symm
  apply Finset.card_bij (fun i _ => (Sum.inl (Sum.inl i) : ι I))
  · intro i hi; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    exact ⟨rfl, hi⟩
  · intro a _ b _ h; simpa using h
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    rcases j with (i | i | i) | ⟨jj, r⟩ <;> simp [isX] at hj
    exact ⟨i, by simpa using hj, rfl⟩

lemma card_isY (q : ι I → Option Bool) :
    (Finset.univ.filter (fun j => isY j = true ∧ q j = some true)).card =
      (Finset.univ.filter (fun i : Fin I.n => q (Sum.inl (Sum.inr (Sum.inl i))) = some true)).card := by
  symm
  apply Finset.card_bij (fun i _ => (Sum.inl (Sum.inr (Sum.inl i)) : ι I))
  · intro i hi; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    exact ⟨rfl, hi⟩
  · intro a _ b _ h; simpa using h
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    rcases j with (i | i | i) | ⟨jj, r⟩ <;> simp [isY] at hj
    exact ⟨i, by simpa using hj, rfl⟩

lemma card_gray (x : Pos I) (f : Fin I.n → Option Bool) (h : ∀ i, f i = some (grayF I.n x i)) :
    (Finset.univ.filter (fun i => f i = some true)).card % 2 = x.val % 2 := by
  have := gray_parity I.n x.val x.2
  rw [List.count_ofFn] at this
  rw [← this]
  congr 2
  ext i; simp [h, grayF]

lemma parX_gray (q : ι I → Option Bool) (x : Pos I)
    (h : ∀ i, q (Sum.inl (Sum.inl i)) = some (grayF I.n x i)) : par isX q = TilingN1.par I x := by
  unfold Machine.par TilingN1.par
  rw [card_isX, card_gray x _ h]

lemma parY_gray (q : ι I → Option Bool) (y : Pos I)
    (h : ∀ i, q (Sum.inl (Sum.inr (Sum.inl i))) = some (grayF I.n y i)) :
    par isY q = TilingN1.par I y := by
  unfold Machine.par TilingN1.par
  rw [card_isY, card_gray y _ h]

/-! ### Small facts -/

lemma bits_of_ne_none (f : Fin I.n → Option Bool) (h : ∀ i, f i ≠ none) :
    ∃ x : Pos I, ∀ i, f i = some (grayF I.n x i) := by
  obtain ⟨x, hx⟩ := (grayF_bijective I.n).2 (fun i => (f i).getD false)
  refine ⟨x, fun i => ?_⟩
  rw [hx]
  obtain ⟨b, hb⟩ := Option.ne_none_iff_exists'.1 (h i)
  simp [hb]

lemma act_enc (x y : Pos I) (k : KIdx I) : act I (enc I x y k) = (TilingN1.par I x, TilingN1.par I y, k) := by
  simp [act, dec_enc]

lemma grayF_zero (i : Fin I.n) : grayF I.n (zero I) i = false := by
  simp [grayF, zero, gray_zero]

lemma par_zero : TilingN1.par I (zero I) = false := by simp [TilingN1.par, zero]

lemma par_eq_decide (x : Pos I) : TilingN1.par I x = decide (x.val % 2 = 1) := rfl

lemma bool_eq_or_not (a b : Bool) : a = b ∨ a = !b := by cases a <;> cases b <;> simp

lemma par_nxt' (x : Pos I) (h : x.val + 1 < 2 ^ I.n) : TilingN1.par I (nxt I x h) = !TilingN1.par I x := by
  have := par_nxt x h
  revert this; cases TilingN1.par I (nxt I x h) <;> cases TilingN1.par I x <;> simp

/-- evaluating a clause pattern on a data coordinate -/
lemma cp_some {c : Clause (AB I)} (hwf : WF (act I) c) {a : Addr (AB I)} (ha : Hits a c.α)
    {j : Jb I} (hj : act I a = j) (r : Fin 3) :
    clausePat (act I) c (Sum.inr (j, r)) = T (c.lit a) r := by
  have hex : ∃ a, Hits a c.α ∧ act I a = j := ⟨a, ha, hj⟩
  simp only [clausePat, dif_pos hex]
  have hs := hex.choose_spec
  rw [hwf _ _ hs.1 ha (hs.2.trans hj.symm)]

lemma cp_none {c : Clause (AB I)} {j : Jb I} (hno : ∀ a, Hits a c.α → act I a ≠ j) (r : Fin 3) :
    clausePat (act I) c (Sum.inr (j, r)) = none := by
  have hex : ¬ ∃ a, Hits a c.α ∧ act I a = j := fun ⟨a, ha, hj⟩ => hno a ha hj
  simp only [clausePat, dif_neg hex]

lemma edge_eq (x : Pos I) (h : x.val + 1 < 2 ^ I.n) (i : Fin I.n) :
    (if grayF I.n x i = grayF I.n (nxt I x h) i then some (grayF I.n x i) else none) =
      edge I.n x.val i := by
  unfold edge grayF nxt; rfl

lemma allowShape_shp (s : ℕ) (bits : ℕ → Bool) (i : ℕ) : allowShape s i (shp s bits i) := by
  unfold allowShape shp
  by_cases h : i < s <;> simp [h]

lemma shp_of_allowShape (s : ℕ) (f : Fin I.n → Option Bool) (h : ∀ i : Fin I.n, allowShape s i (f i)) :
    ∀ i : Fin I.n, f i = shp s (fun j => if hj : j < I.n then (f ⟨j, hj⟩).getD false else false) i := by
  intro i
  have := h i
  unfold allowShape at this
  unfold shp
  by_cases hi : i.val < s
  · rw [if_pos hi] at this; rw [if_pos hi]
    obtain ⟨b, hb⟩ := Option.ne_none_iff_exists'.1 this
    simp [i.2, hb]
  · rw [if_neg hi] at this; rw [if_neg hi]; exact this

/-! ### The language: family members ↔ branches -/

/-- `q` is accepted by branch `b` -/
def Good (b : Br I) (q : ι I → Option Bool) : Prop :=
  (∀ j, allowI b j (q j)) ∧ (∀ π, tx b = some π → par isX q = π) ∧
    (∀ π, ty b = some π → par isY q = π)

lemma good_iff (b : Br I) (q : ι I → Option Bool) : Good b q ↔
    ((∀ i, allowX b i (q (Sum.inl (Sum.inl i)))) ∧ (∀ i, allowY b i (q (Sum.inl (Sum.inr (Sum.inl i))))) ∧
     (∀ i, allowK b i (q (Sum.inl (Sum.inr (Sum.inr i))))) ∧
     (∀ j r, q (Sum.inr (j, r)) = dataL b j r)) ∧
    (∀ π, tx b = some π → par isX q = π) ∧ (∀ π, ty b = some π → par isY q = π) := by
  unfold Good
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨⟨fun i => h1 (Sum.inl (Sum.inl i)), fun i => h1 (Sum.inl (Sum.inr (Sum.inl i))),
      fun i => h1 (Sum.inl (Sum.inr (Sum.inr i))), fun j r => h1 (Sum.inr (j, r))⟩, h2, h3⟩
  · rintro ⟨⟨h1, h2, h3, h4⟩, h5, h6⟩
    refine ⟨?_, h5, h6⟩
    rintro ((i | i | i) | ⟨j, r⟩)
    · exact h1 i
    · exact h2 i
    · exact h3 i
    · exact h4 j r

/-- family member ⇒ some branch -/
theorem good_of_mem (q : ι I → Option Bool) (hq : q ∈ family I) : ∃ b, Good b q := by
  rcases hq with ⟨a, γ, hγ, rfl⟩ | ⟨c, hc, rfl⟩
  · -- P1
    obtain ⟨x, y, k, rfl⟩ := enc_surj a
    obtain ⟨g, rfl⟩ := mem_gad7 hγ
    refine ⟨Sum.inl (TilingN1.par I x, TilingN1.par I y, k, g), (good_iff _ _).2 ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_⟩⟩
    · intro i; simp [allowX, gadPat]
    · intro i; simp [allowY, gadPat]
    · intro i; simp [allowK, gadPat, enc]
    · intro j r; simp only [gadPat, dataL, act_enc]
    · intro π h; simp only [tx, Option.some.injEq] at h; subst h
      exact parX_gray _ x (fun i => by simp [gadPat, enc])
    · intro π h; simp only [ty, Option.some.injEq] at h; subst h
      exact parY_gray _ y (fun i => by simp [gadPat, enc])
  · have hwf := clauses_wf c hc
    simp only [clauses, Set.mem_setOf_eq] at hc
    rcases hc with (⟨k, rfl⟩ | ⟨x, y, w, hw, rfl⟩ | ⟨x, y, h, t, u, hr, rfl⟩ | ⟨x, y, h, t, u, hr, rfl⟩)
    · -- P2
      refine ⟨Sum.inr (Sum.inl k), (good_iff _ _).2 ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_⟩⟩
      · intro i; simp [allowX, clausePat, fixA, enc, grayF_zero]
      · intro i; simp [allowY, clausePat, fixA, enc, grayF_zero]
      · intro i; simp [allowK, clausePat, fixA, enc]
      · intro j r
        simp only [dataL]
        by_cases hj : j = (false, false, k)
        · rw [if_pos hj]
          refine cp_some hwf ((hits_fixA _ _).2 rfl) ?_ r
          rw [act_enc, par_zero, hj]
        · rw [if_neg hj]
          refine cp_none (fun a ha hact => hj ?_) r
          rw [(hits_fixA _ _).1 ha, act_enc, par_zero] at hact; exact hact.symm
      · intro π h; simp [tx] at h
      · intro π h; simp [ty] at h
    · -- P3
      refine ⟨Sum.inr (Sum.inr (Sum.inl (TilingN1.par I x, TilingN1.par I y, ⟨w, hw⟩))),
        (good_iff _ _).2 ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_⟩⟩
      · intro i; simp [allowX, clausePat, α3]
      · intro i; simp [allowY, clausePat, α3]
      · intro i; simp [allowK, clausePat, α3]
      · rintro ⟨a', b', k'⟩ r
        simp only [dataL]
        by_cases hj : a' = TilingN1.par I x ∧ b' = TilingN1.par I y
        · rw [if_pos hj]
          rw [cp_some hwf ((hits_α3 x y _).2 ⟨k', rfl⟩) (by rw [act_enc, hj.1, hj.2]) r]
          simp
        · rw [if_neg hj]
          refine cp_none (fun a ha hact => hj ?_) r
          obtain ⟨k, rfl⟩ := (hits_α3 x y a).1 ha
          rw [act_enc] at hact
          simp only [Prod.mk.injEq] at hact
          exact ⟨hact.1.symm, hact.2.1.symm⟩
      · intro π hπ; simp only [tx, Option.some.injEq] at hπ; subst hπ
        exact parX_gray _ x (fun i => by simp [clausePat, α3])
      · intro π hπ; simp only [ty, Option.some.injEq] at hπ; subst hπ
        exact parY_gray _ y (fun i => by simp [clausePat, α3])
    · -- P4
      obtain ⟨s, hs, bits, hsh, hpar⟩ := edge_shp I.n x.val h
      have hπx : decide (s + 1 < I.n) = TilingN1.par I x := by
        rw [par_eq_decide]; exact decide_eq_decide.2 hpar.symm
      refine ⟨Sum.inr (Sum.inr (Sum.inr (Sum.inl (⟨s, hs⟩, TilingN1.par I y, ⟨(t, u), hr⟩)))),
        (good_iff _ _).2 ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_⟩⟩
      · intro i
        simp only [allowX, clausePat, α4]
        rw [edge_eq, hsh]; exact allowShape_shp _ _ _
      · intro i; simp [allowY, clausePat, α4]
      · intro i; simp [allowK, clausePat, α4]
      · rintro ⟨a', b', k'⟩ r
        simp only [dataL, hπx]
        by_cases hb : b' = TilingN1.par I y
        · rw [if_pos hb]
          by_cases ha : a' = TilingN1.par I x
          · rw [if_pos ha]
            rw [cp_some hwf ((hits_α4 x h y _).2 ⟨k', Or.inl rfl⟩) (by rw [act_enc, ha, hb]) r]
            simp
          · rw [if_neg ha]
            have ha' : a' = TilingN1.par I (nxt I x h) := by
              rw [par_nxt']; rcases bool_eq_or_not a' (TilingN1.par I x) with h' | h'
              · exact absurd h' ha
              · exact h'
            rw [cp_some hwf ((hits_α4 x h y _).2 ⟨k', Or.inr rfl⟩) (by rw [act_enc, ha', hb]) r]
            simp [nxt_ne x h]
        · rw [if_neg hb]
          refine cp_none (fun a ha hact => hb ?_) r
          obtain ⟨k, hk | hk⟩ := (hits_α4 x h y a).1 ha <;> subst hk <;>
            rw [act_enc] at hact <;> simp only [Prod.mk.injEq] at hact <;> exact hact.2.1.symm
      · intro π hπ; simp [tx] at hπ
      · intro π hπ; simp only [ty, Option.some.injEq] at hπ; subst hπ
        exact parY_gray _ y (fun i => by simp [clausePat, α4])
    · -- P5
      obtain ⟨s, hs, bits, hsh, hpar⟩ := edge_shp I.n y.val h
      have hπy : decide (s + 1 < I.n) = TilingN1.par I y := by
        rw [par_eq_decide]; exact decide_eq_decide.2 hpar.symm
      refine ⟨Sum.inr (Sum.inr (Sum.inr (Sum.inr (TilingN1.par I x, ⟨s, hs⟩, ⟨(t, u), hr⟩)))),
        (good_iff _ _).2 ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_⟩⟩
      · intro i; simp [allowX, clausePat, α5]
      · intro i
        simp only [allowY, clausePat, α5]
        rw [edge_eq, hsh]; exact allowShape_shp _ _ _
      · intro i; simp [allowK, clausePat, α5]
      · rintro ⟨a', b', k'⟩ r
        simp only [dataL, hπy]
        by_cases ha : a' = TilingN1.par I x
        · rw [if_pos ha]
          by_cases hb : b' = TilingN1.par I y
          · rw [if_pos hb]
            rw [cp_some hwf ((hits_α5 x y h _).2 ⟨k', Or.inl rfl⟩) (by rw [act_enc, ha, hb]) r]
            simp
          · rw [if_neg hb]
            have hb' : b' = TilingN1.par I (nxt I y h) := by
              rw [par_nxt']; rcases bool_eq_or_not b' (TilingN1.par I y) with h' | h'
              · exact absurd h' hb
              · exact h'
            rw [cp_some hwf ((hits_α5 x y h _).2 ⟨k', Or.inr rfl⟩) (by rw [act_enc, ha, hb']) r]
            simp [nxt_ne y h]
        · rw [if_neg ha]
          refine cp_none (fun a hA hact => ha ?_) r
          obtain ⟨k, hk | hk⟩ := (hits_α5 x y h a).1 hA <;> subst hk <;>
            rw [act_enc] at hact <;> simp only [Prod.mk.injEq] at hact <;> exact hact.1.symm
      · intro π hπ; simp only [tx, Option.some.injEq] at hπ; subst hπ
        exact parX_gray _ x (fun i => by simp [clausePat, α5])
      · intro π hπ; simp [ty] at hπ

/-- some branch ⇒ family member -/
theorem mem_of_good (b : Br I) (q : ι I → Option Bool) (hg : Good b q) : q ∈ family I := by
  obtain ⟨⟨hX, hY, hK, hD⟩, htx, hty⟩ := (good_iff b q).1 hg
  rcases b with ⟨πx, πy, k, g⟩ | k | ⟨πx, πy, ⟨w, hw⟩⟩ | ⟨⟨s, hs⟩, πy, ⟨⟨t, u⟩, hr⟩⟩ |
      ⟨πx, ⟨s, hs⟩, ⟨⟨t, u⟩, hr⟩⟩
  · -- P1
    obtain ⟨x, hx⟩ := bits_of_ne_none _ hX
    obtain ⟨y, hy⟩ := bits_of_ne_none _ hY
    have hpx : TilingN1.par I x = πx := (parX_gray q x hx).symm.trans (htx πx rfl)
    have hpy : TilingN1.par I y = πy := (parY_gray q y hy).symm.trans (hty πy rfl)
    refine Or.inl ⟨enc I x y k, gad7 g, gad7_mem g, funext fun j => ?_⟩
    rcases j with (i | i | i) | ⟨j, r⟩
    · simp [gadPat, enc, hx]
    · simp [gadPat, enc, hy]
    · have := hK i; simp only [allowK] at this; simp [gadPat, enc, this]
    · rw [hD]; simp only [gadPat, dataL, act_enc, hpx, hpy]
  · -- P2
    have hx : ∀ i, q (Sum.inl (Sum.inl i)) = some false := fun i => hX i
    have hy : ∀ i, q (Sum.inl (Sum.inr (Sum.inl i))) = some false := fun i => hY i
    have hwf := clauses_wf _ (mem2 (I := I) k)
    refine Or.inr ⟨_, mem2 k, funext fun j => ?_⟩
    rcases j with (i | i | i) | ⟨j, r⟩
    · simp [clausePat, fixA, enc, hx, grayF_zero]
    · simp [clausePat, fixA, enc, hy, grayF_zero]
    · have := hK i; simp only [allowK] at this; simp [clausePat, fixA, enc, this]
    · rw [hD]; simp only [dataL]
      by_cases hj : j = (false, false, k)
      · rw [if_pos hj]
        refine (cp_some hwf ((hits_fixA _ _).2 rfl) ?_ r).symm
        rw [act_enc, par_zero, hj]
      · rw [if_neg hj]
        refine (cp_none (fun a ha hact => hj ?_) r).symm
        rw [(hits_fixA _ _).1 ha, act_enc, par_zero] at hact; exact hact.symm
  · -- P3
    obtain ⟨x, hx⟩ := bits_of_ne_none _ hX
    obtain ⟨y, hy⟩ := bits_of_ne_none _ hY
    have hpx : TilingN1.par I x = πx := (parX_gray q x hx).symm.trans (htx πx rfl)
    have hpy : TilingN1.par I y = πy := (parY_gray q y hy).symm.trans (hty πy rfl)
    have hwf := clauses_wf _ (mem3 x y w hw)
    refine Or.inr ⟨_, mem3 x y w hw, funext fun j => ?_⟩
    rcases j with (i | i | i) | ⟨⟨a', b', k'⟩, r⟩
    · simp [clausePat, α3, hx]
    · simp [clausePat, α3, hy]
    · have := hK i; simp only [allowK] at this; simp [clausePat, α3, this]
    · rw [hD]; simp only [dataL]
      by_cases hj : a' = πx ∧ b' = πy
      · rw [if_pos hj]
        rw [cp_some hwf ((hits_α3 x y _).2 ⟨k', rfl⟩) (by rw [act_enc, hj.1, hj.2, hpx, hpy]) r]
        simp
      · rw [if_neg hj]
        refine (cp_none (fun a ha hact => hj ?_) r).symm
        obtain ⟨k, rfl⟩ := (hits_α3 x y a).1 ha
        rw [act_enc] at hact
        simp only [Prod.mk.injEq] at hact
        exact ⟨hact.1.symm.trans hpx, hact.2.1.symm.trans hpy⟩
  · -- P4
    have hX' := shp_of_allowShape s _ hX
    obtain ⟨x0, hx0, hedge⟩ := edge_shp_complete I.n s hs
      (fun j => if hj : j < I.n then (q (Sum.inl (Sum.inl ⟨j, hj⟩))).getD false else false)
    let x : Pos I := ⟨x0, by omega⟩
    have h : x.val + 1 < 2 ^ I.n := hx0
    obtain ⟨s', hs', bits', hsh', hpar'⟩ := edge_shp I.n x0 hx0
    have hss : s = s' := shp_unique I.n hs (fun i => (hedge i).symm.trans (hsh' i))
    subst hss
    have hpx : TilingN1.par I x = decide (s + 1 < I.n) := by
      rw [par_eq_decide]; exact decide_eq_decide.2 hpar'
    obtain ⟨y, hy⟩ := bits_of_ne_none _ hY
    have hpy : TilingN1.par I y = πy := (parY_gray q y hy).symm.trans (hty πy rfl)
    have hwf := clauses_wf _ (mem4 x y h t u hr)
    refine Or.inr ⟨_, mem4 x y h t u hr, funext fun j => ?_⟩
    rcases j with (i | i | i) | ⟨⟨a', b', k'⟩, r⟩
    · simp only [clausePat, α4]; rw [edge_eq x h, hX' i, hedge i]
    · simp [clausePat, α4, hy]
    · have := hK i; simp only [allowK] at this; simp [clausePat, α4, this]
    · rw [hD]; simp only [dataL, ← hpx, ← hpy]
      by_cases hb : b' = TilingN1.par I y
      · rw [if_pos hb]
        by_cases ha : a' = TilingN1.par I x
        · rw [if_pos ha]
          rw [cp_some hwf ((hits_α4 x h y _).2 ⟨k', Or.inl rfl⟩) (by rw [act_enc, ha, hb]) r]
          simp
        · rw [if_neg ha]
          have ha' : a' = TilingN1.par I (nxt I x h) := by
            rw [par_nxt']; rcases bool_eq_or_not a' (TilingN1.par I x) with h' | h'
            · exact absurd h' ha
            · exact h'
          rw [cp_some hwf ((hits_α4 x h y _).2 ⟨k', Or.inr rfl⟩) (by rw [act_enc, ha', hb]) r]
          simp [nxt_ne x h]
      · rw [if_neg hb]
        refine (cp_none (fun a ha hact => hb ?_) r).symm
        obtain ⟨k, hk | hk⟩ := (hits_α4 x h y a).1 ha <;> subst hk <;>
          rw [act_enc] at hact <;> simp only [Prod.mk.injEq] at hact <;> exact hact.2.1.symm
  · -- P5
    have hY' := shp_of_allowShape s _ hY
    obtain ⟨y0, hy0, hedge⟩ := edge_shp_complete I.n s hs
      (fun j => if hj : j < I.n then (q (Sum.inl (Sum.inr (Sum.inl ⟨j, hj⟩)))).getD false else false)
    let y : Pos I := ⟨y0, by omega⟩
    have h : y.val + 1 < 2 ^ I.n := hy0
    obtain ⟨s', hs', bits', hsh', hpar'⟩ := edge_shp I.n y0 hy0
    have hss : s = s' := shp_unique I.n hs (fun i => (hedge i).symm.trans (hsh' i))
    subst hss
    have hpy : TilingN1.par I y = decide (s + 1 < I.n) := by
      rw [par_eq_decide]; exact decide_eq_decide.2 hpar'
    obtain ⟨x, hx⟩ := bits_of_ne_none _ hX
    have hpx : TilingN1.par I x = πx := (parX_gray q x hx).symm.trans (htx πx rfl)
    have hwf := clauses_wf _ (mem5 x y h t u hr)
    refine Or.inr ⟨_, mem5 x y h t u hr, funext fun j => ?_⟩
    rcases j with (i | i | i) | ⟨⟨a', b', k'⟩, r⟩
    · simp [clausePat, α5, hx]
    · simp only [clausePat, α5]; rw [edge_eq y h, hY' i, hedge i]
    · have := hK i; simp only [allowK] at this; simp [clausePat, α5, this]
    · rw [hD]; simp only [dataL, ← hpx, ← hpy]
      by_cases ha : a' = TilingN1.par I x
      · rw [if_pos ha]
        by_cases hb : b' = TilingN1.par I y
        · rw [if_pos hb]
          rw [cp_some hwf ((hits_α5 x y h _).2 ⟨k', Or.inl rfl⟩) (by rw [act_enc, ha, hb]) r]
          simp
        · rw [if_neg hb]
          have hb' : b' = TilingN1.par I (nxt I y h) := by
            rw [par_nxt']; rcases bool_eq_or_not b' (TilingN1.par I y) with h' | h'
            · exact absurd h' hb
            · exact h'
          rw [cp_some hwf ((hits_α5 x y h _).2 ⟨k', Or.inr rfl⟩) (by rw [act_enc, ha, hb']) r]
          simp [nxt_ne y h]
      · rw [if_neg ha]
        refine (cp_none (fun a hA hact => ha ?_) r).symm
        obtain ⟨k, hk | hk⟩ := (hits_α5 x y h a).1 hA <;> subst hk <;>
          rw [act_enc] at hact <;> simp only [Prod.mk.injEq] at hact <;> exact hact.1.symm

variable (I)

/-- **Lemma N.2 (language).** For every reading order `e`, the explicit automaton `N2 I e`
accepts exactly the patterns of `𝓕(I)` (as words of length `m`). -/
theorem N2_lang {m : ℕ} (e : ι I ≃ Fin m) (p : Fin m → Option Bool) :
    ThmB.Acc (N2 I e) m p ↔ p ∘ e ∈ family I := by
  rw [N2, acc_M]
  constructor
  · rintro ⟨b, hb⟩; exact mem_of_good b _ hb
  · intro h; exact good_of_mem _ h

lemma card_Br : Fintype.card (Br I) ≤ 29 * 2 ^ I.β + 4 * 2 ^ (2 ^ I.β) + 4 * I.n * I.d ^ 2 := by
  have h1 : Fintype.card (NC I) ≤ 2 ^ (2 ^ I.β) := by
    have := Fintype.card_le_of_injective (Subtype.val : NC I → (KIdx I → Bool)) Subtype.val_injective
    simpa using this
  have h2 : Fintype.card (NRh I) ≤ I.d ^ 2 := by
    have := Fintype.card_le_of_injective (Subtype.val : NRh I → Fin I.d × Fin I.d) Subtype.val_injective
    simpa [sq] using this
  have h3 : Fintype.card (NRv I) ≤ I.d ^ 2 := by
    have := Fintype.card_le_of_injective (Subtype.val : NRv I → Fin I.d × Fin I.d) Subtype.val_injective
    simpa [sq] using this
  simp only [Br, Fintype.card_sum, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin]
  nlinarith

/-- **Lemma N.2 (size).** The automaton has at most
`(29·2^β + 4·2^(2^β) + 4·n·d²)·(m+1)·4` states, where `m = |ι| = 2n + β + 12·2^β`. -/
theorem N2_card (m : ℕ) : Fintype.card (St (Br I) m) ≤
    (29 * 2 ^ I.β + 4 * 2 ^ (2 ^ I.β) + 4 * I.n * I.d ^ 2) * (m + 1) * 4 := by
  rw [card_St]
  have := card_Br I
  have h : Fintype.card (Br I) * (m + 1) ≤ (29 * 2 ^ I.β + 4 * 2 ^ (2 ^ I.β) + 4 * I.n * I.d ^ 2) * (m + 1) :=
    Nat.mul_le_mul_right _ this
  omega

end LemmaN2

#print axioms LemmaN2.N2_lang
#print axioms LemmaN2.N2_card
