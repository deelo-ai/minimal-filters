import LemmaN2
import ThmBFin
import ThmBSSO
import NonVacuity
import BinMod
import TheoremC

/-!
# The headline, as one theorem

For every Exp-Tiling instance `R = (n, d, R_h, R_v, t₀)` (`Raw`; the bit width `β` and the
binary tile code are chosen canonically, `Raw.toInst`) we build **explicitly**

* the coordinate order `eX` (from `finSumFinEquiv`, `finProdFinEquiv`, `finTwoEquiv`),
* the Lemma N.2 automaton `N2` (`LemmaN2.lean`),
* the finite filter `F_N` restricted to its valid vertices (`FBfin`, Theorem B),
* its two-colour compression `F2` (sso-hard Lemma 7.1),
* the two-letter encoding `binFin` (pfdm.tex `thm:B`),

and prove

* `headline` : `R` has a tiling ⟺ the final filter (2 observations `{a,b}`, 2 colours `Bool`)
  has a deterministic output simulator with at most `finalK R` states;
* `final_sso` : the final filter is single-coloured and string-single-output (SSO);
* `final_card_poly` (in `Size.lean`) : its number of vertices is at most `10^12·(n+d+1)^13`;
* `headline_sep` : the same tiling question is equivalent to DISJOINT-SEP for an explicit NFA
  with two disjoint final sets (Theorem C(i)).

What is **not** formalised: the running time of the maps, and NEXP-hardness of Exp-Tiling.
-/

namespace Headline

open SubcubeHit TilingN1 ThmB Pfdm EndToEnd LemmaN2 Machine

set_option linter.unusedSectionVars false

/-! ### Finiteness of the observation alphabet and of the valid vertices -/

def obsEquiv (m D : ℕ) : Obs m D ≃ Option Bool ⊕ Unit ⊕ Unit ⊕ Fin m ⊕ Fin D ⊕ Fin (D + 1) where
  toFun
    | .s x => .inl x
    | .hash => .inr (.inl ())
    | .K => .inr (.inr (.inl ()))
    | .q i => .inr (.inr (.inr (.inl i)))
    | .rho j => .inr (.inr (.inr (.inr (.inl j))))
    | .kap e => .inr (.inr (.inr (.inr (.inr e))))
  invFun
    | .inl x => .s x
    | .inr (.inl ()) => .hash
    | .inr (.inr (.inl ())) => .K
    | .inr (.inr (.inr (.inl i))) => .q i
    | .inr (.inr (.inr (.inr (.inl j)))) => .rho j
    | .inr (.inr (.inr (.inr (.inr e)))) => .kap e
  left_inv o := by cases o <;> rfl
  right_inv x := by rcases x with x | ⟨⟩ | ⟨⟩ | i | j | e <;> rfl

instance (m D : ℕ) : Fintype (Obs m D) := Fintype.ofEquiv _ (obsEquiv m D).symm

instance (m D : ℕ) : Nonempty (Obs m D) := ⟨Obs.hash⟩

lemma card_Obs (m D : ℕ) : Fintype.card (Obs m D) = m + 2 * D + 6 := by
  rw [Fintype.card_congr (obsEquiv m D)]
  simp [Fintype.card_sum]; ring

noncomputable instance {Q : Type} [Finite Q] (m D : ℕ) : Fintype {v : Vx Q m D // Valid m D v} :=
  Fintype.ofFinite _

lemma card_valid {Q : Type} [Fintype Q] (m D : ℕ) :
    Fintype.card {v : Vx Q m D // Valid m D v} ≤
      7 * (m + D + 1) * (Fintype.card Q + 1) * (m + 1) * (D + 1) * 2 := by
  have := Fintype.card_le_of_injective _ (vcode_inj (Q := Q) (m := m) (D := D))
  simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_option, Fintype.card_bool] at this
  calc _ ≤ _ := this
    _ = _ := by ring

/-! ### `FBfin` is SSO -/

/-- colour of a valid vertex -/
def colF {Q : Type} (m D : ℕ) : {v : Vx Q m D // Valid m D v} → Option Bool := fun v => col m D v.1

variable {Q : Type} {m D : ℕ}

lemma FBfin_reach {N : NFA Q} {s : List (Obs m D)} {u : {v : Vx Q m D // Valid m D v}}
    (h : u ∈ (FBfin N m D).reach s) : u.1 ∈ (FB N m D).reach s := by
  obtain ⟨v, hv, hr⟩ := h
  exact ⟨v.1, hv, (Filter.restrict_reaches_iff (fun _ _ _ h hv => step_valid h hv)).1 hr⟩

lemma FBfin_single (N : NFA Q) : SingleColour (FBfin N m D) (colF m D) := fun _ => rfl

lemma FBfin_sso (N : NFA Q) : SSO (FBfin N m D) (colF m D) :=
  fun s _ hu _ hv => FB_sso s _ (FBfin_reach hu) _ (FBfin_reach hv)

lemma FBfin_V0 (N : NFA Q) : (FBfin N m D).V0.Nonempty :=
  ⟨⟨Vx.clk 0, by simp [Valid]⟩, Or.inl rfl⟩

/-! ### Composition (generic `N`) -/

/-- `compress_iff` (sso-hard) composed with `Bin` (lean-bin). -/
theorem bin_F2_iff' {V Y C : Type*} [DecidableEq C] [Fintype Y] [Fintype C] [Nonempty Y]
    {F : Filter V Y C} {col : V → C}
    (hc : SingleColour F col) (hsso : SSO F col) (h0 : F.V0.Nonempty) (k : ℕ) :
    PFDMDec (Bin.binFin (F2 F col) false true).toSpec
        ((Fintype.card (Y ⊕ C) + 1) * (k + 1) + 1) ↔ PFDMDec F.toSpec k :=
  (Bin.binFin_iff (F2 F col) (by decide) (by obtain ⟨v, hv⟩ := h0; exact ⟨Sum.inl v, v, hv, rfl⟩)
    (k + 1)).trans (compress_iff hc hsso h0 k)

/-- The three-step chain for any NFA presenting `𝓕(I)`. -/
theorem tiling_iff_final (I : Inst) {Q : Type} [Finite Q] (N : NFA Q)
    (e : Coord (AB I) (Jb I) ≃ Fin m)
    (hN : ∀ p : Fin m → Option Bool, Acc N m p ↔ p ∘ e ∈ family I)
    (D : ℕ) (hT : Fintype.card (PIdx m) + 1 < Fintype.card (WIdx D)) :
    Tiling I ↔ PFDMDec (Bin.binFin (F2 (FBfin N m D) (colF m D)) false true).toSpec
      ((Fintype.card (Obs m D ⊕ Option Bool) + 1) *
        (budget I * Fintype.card (WIdx D) + Fintype.card (PIdx m) + 2 + 1) + 1) :=
  (tiling_iff_pfdm_fin I N e hN D hT).trans
    (bin_F2_iff' (FBfin_single N) (FBfin_sso N) (FBfin_V0 N) _).symm

/-! ### The explicit instance -/

/-- An Exp-Tiling instance as given: grid `2^n × 2^n`, tiles `Fin d`, relations, origin tile. -/
structure Raw where
  n : ℕ
  d : ℕ
  Rh : Fin d → Fin d → Prop
  Rv : Fin d → Fin d → Prop
  t0 : Fin d

lemma exists_beta (d : ℕ) : ∃ β, d ≤ 2 ^ (2 ^ β) :=
  ⟨d, (Nat.lt_two_pow_self).le.trans (Nat.pow_le_pow_right (by norm_num) (Nat.lt_two_pow_self).le)⟩

/-- the least `β` with `d ≤ 2^(2^β)`, so the code length is `b = 2^β` -/
def betaOf (d : ℕ) : ℕ := Nat.find (exists_beta d)

/-- binary code of a tile, `b = 2^β` bits -/
def codeOf (d : ℕ) (t : Fin d) : Fin (2 ^ betaOf d) → Bool := fun k => t.val.testBit k.val

lemma codeOf_inj (d : ℕ) : Function.Injective (codeOf d) := by
  intro t t' h
  have hd : d ≤ 2 ^ (2 ^ betaOf d) := Nat.find_spec (exists_beta d)
  apply Fin.ext
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < 2 ^ betaOf d
  · exact congrFun h ⟨i, hi⟩
  · have h1 : t.val < 2 ^ i :=
      lt_of_lt_of_le t.2 (hd.trans (Nat.pow_le_pow_right (by norm_num) (by omega)))
    have h2 : t'.val < 2 ^ i :=
      lt_of_lt_of_le t'.2 (hd.trans (Nat.pow_le_pow_right (by norm_num) (by omega)))
    rw [Nat.testBit_eq_false_of_lt h1, Nat.testBit_eq_false_of_lt h2]

def Raw.toInst (R : Raw) : Inst :=
  ⟨R.n, R.d, betaOf R.d, R.Rh, R.Rv, R.t0, codeOf R.d, codeOf_inj R.d⟩

/-- The tiling predicate of the raw instance (definitionally `Tiling R.toInst`). -/
def Raw.Tileable (R : Raw) : Prop :=
  ∃ τ : Fin (2 ^ R.n) → Fin (2 ^ R.n) → Fin R.d, τ ⟨0, by positivity⟩ ⟨0, by positivity⟩ = R.t0 ∧
    (∀ x y (h : x.val + 1 < 2 ^ R.n), R.Rh (τ x y) (τ ⟨x.val + 1, h⟩ y)) ∧
    (∀ x y (h : y.val + 1 < 2 ^ R.n), R.Rv (τ x y) (τ x ⟨y.val + 1, h⟩))

lemma tileable_iff (R : Raw) : R.Tileable ↔ Tiling R.toInst := Iff.rfl

/-- the number of coordinates `m = n + (n + β) + 2·(2·2^β)·3` -/
def mX (I : Inst) : ℕ := I.n + (I.n + I.β) + 2 * (2 * 2 ^ I.β) * 3

/-- an explicit reading order of the coordinates -/
def eX (I : Inst) : Coord (AB I) (Jb I) ≃ Fin (mX I) :=
  Equiv.sumCongr
      ((Equiv.sumCongr (Equiv.refl _) finSumFinEquiv).trans finSumFinEquiv)
      ((Equiv.prodCongr
          ((Equiv.prodCongr finTwoEquiv.symm
              ((Equiv.prodCongr finTwoEquiv.symm (Equiv.refl _)).trans finProdFinEquiv)).trans
            finProdFinEquiv)
          (Equiv.refl _)).trans finProdFinEquiv)
    |>.trans finSumFinEquiv

/-- trie depth `D = 2m + 2` -/
def DX (I : Inst) : ℕ := 2 * mX I + 2

/-- the Lemma N.2 automaton in the explicit order -/
def NX (I : Inst) : NFA (St (Br I) (mX I)) := N2 I (eX I)

/-- the SSO filter `F_N` on its valid vertices -/
def FX (I : Inst) := FBfin (NX I) (mX I) (DX I)

/-- vertex type of the final filter -/
abbrev VFinal (I : Inst) :=
  Bin.BV ({v : Vx (St (Br I) (mX I)) (mX I) (DX I) // Valid (mX I) (DX I) v} ⊕ Bool)
    (Fintype.card (Obs (mX I) (DX I) ⊕ Option Bool))

/-- **The final filter: two observations `{a, b}`, two colours `{false, true}`.** -/
noncomputable def finalFilter (I : Inst) : Filter (VFinal I) Bin.Bit Bool :=
  Bin.binFin (F2 (FX I) (colF (mX I) (DX I))) false true

/-- the threshold `k` -/
def finalK (I : Inst) : ℕ :=
  (Fintype.card (Obs (mX I) (DX I) ⊕ Option Bool) + 1) *
    (budget I * Fintype.card (WIdx (DX I)) + Fintype.card (PIdx (mX I)) + 2 + 1) + 1

/-- **Headline, generic form**: for every tiling instance with any injective tile code. -/
theorem headline_inst (I : Inst) : Tiling I ↔ PFDMDec (finalFilter I).toSpec (finalK I) :=
  tiling_iff_final I (NX I) (eX I) (fun p => N2_lang I (eX I) p) (DX I)
    (NonVacuity.hT_ok (mX I))

/-- **HEADLINE.** An Exp-Tiling instance is tileable iff the explicit 2-observation 2-colour
SSO filter `finalFilter` has a deterministic output simulator with at most `finalK` states. -/
theorem headline (R : Raw) :
    R.Tileable ↔ PFDMDec (finalFilter R.toInst).toSpec (finalK R.toInst) :=
  headline_inst R.toInst

/-- The final filter is single-coloured and SSO. -/
theorem final_sso (I : Inst) :
    SingleColour (finalFilter I) (Bin.colB (col2 (V := {v : Vx (St (Br I) (mX I)) (mX I) (DX I) //
        Valid (mX I) (DX I) v})) false true) ∧
    SSO (finalFilter I) (Bin.colB (col2 (V := {v : Vx (St (Br I) (mX I)) (mX I) (DX I) //
        Valid (mX I) (DX I) v})) false true) :=
  ⟨Bin.bin_singleColour' _ (F2_singleColour (F := FX I)),
   Bin.bin_sso (Fintype.equivFin _).injective _ (F2_sso (FBfin_sso (NX I)))⟩

/-- The threshold in closed form. -/
theorem finalK_eq (I : Inst) : finalK I =
    (mX I + 2 * DX I + 10) *
      (2 * 2 ^ (2 * I.n + I.β) * (∑ e ∈ Finset.range (DX I + 1), 2 ^ e) +
        (∑ t ∈ Finset.range (mX I + 1), 3 ^ t) + 3) + 1 := by
  simp only [finalK, Fintype.card_sum, card_Obs, card_WIdx, card_PIdx, budget_eq,
    Fintype.card_option, Fintype.card_bool]

/-! ### DISJOINT-SEP (Theorem C(i)) -/

/-- the separation instance: an explicit NFA with two final sets -/
noncomputable def sepX (I : Inst) := sepOf (FX I) (colF (mX I) (DX I))

theorem sepX_disjoint (I : Inst) : (sepX I).L1 ∩ (sepX I).L0 = ∅ :=
  sep_disjoint _ _ (FBfin_sso (NX I))

/-- **Headline for DISJOINT-SEP**: tileable iff the two disjoint NFA languages of `sepX` are
separated by a complete DFA with at most `K·T + P_max + 2` states. -/
theorem headline_sep (R : Raw) :
    R.Tileable ↔ SepDec (sepX R.toInst)
      (budget R.toInst * Fintype.card (WIdx (DX R.toInst)) + Fintype.card (PIdx (mX R.toInst)) + 2) := by
  rw [tileable_iff, tiling_iff_pfdm_fin R.toInst (NX R.toInst) (eX R.toInst)
    (fun p => N2_lang _ _ p) (DX R.toInst) (NonVacuity.hT_ok _)]
  exact pfdm_iff_sep _ _ (FBfin_single _) (FBfin_sso _) (by omega)

end Headline

#print axioms Headline.headline
#print axioms Headline.final_sso
#print axioms Headline.finalK_eq
#print axioms Headline.headline_sep
#print axioms Headline.sepX_disjoint
