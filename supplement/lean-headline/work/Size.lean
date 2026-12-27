import Headline

/-!
# Explicit size bounds: the whole construction is polynomial in `n + d`

For a raw Exp-Tiling instance `R` (grid `2^n × 2^n`, `d` tiles), with `X = n + d + 1`:

* `pow_beta_le` : the code length `b = 2^β` satisfies `2^b ≤ max 2 d² ≤ X²` (canonical `β`);
* `NX_card_poly` : the Lemma N.2 automaton has at most `2368·X^5` states;
* `coords_poly` : the pattern length `m` is at most `15·X²`;
* `final_card_poly` : the final 2-observation 2-colour filter has at most `10^12·X^13` vertices;
* `sep_card_poly` : the DISJOINT-SEP NFA has at most `10^9·X^11` states and its alphabet has
  at most `90·X²` letters;
* `finalK_bits` : the threshold `k` has at most `200·X²` binary digits (`k < 2^(200·X²)`).
-/

namespace Headline

open SubcubeHit TilingN1 ThmB Pfdm EndToEnd LemmaN2 Machine

variable (R : Raw)

lemma d_pos : 1 ≤ R.d := Nat.one_le_iff_ne_zero.2 (fun h => by have := R.t0.2; omega)

lemma pow_beta_le_max : 2 ^ (2 ^ betaOf R.d) ≤ max 2 (R.d ^ 2) := by
  rcases hb : betaOf R.d with _ | b'
  · simp
  · have hmin : ¬ R.d ≤ 2 ^ (2 ^ b') := Nat.find_min (exists_beta R.d) (by
      unfold betaOf at hb; omega)
    have h1 : 2 ^ (2 ^ (b' + 1)) = (2 ^ (2 ^ b')) ^ 2 := by
      rw [pow_succ, pow_mul]
    rw [h1]
    have : (2 ^ (2 ^ b')) ^ 2 ≤ R.d ^ 2 := Nat.pow_le_pow_left (by omega) 2
    exact this.trans (le_max_right _ _)

/-- `X = n + d + 1` -/
def X : ℕ := R.n + R.d + 1

lemma X_ge_two : 2 ≤ X R := by have := d_pos R; unfold X; omega

lemma pow_beta_le : 2 ^ (2 ^ R.toInst.β) ≤ X R ^ 2 := by
  have h := pow_beta_le_max R
  have hX := X_ge_two R
  have hd : R.d ≤ X R := by unfold X; omega
  have h2 : 2 ≤ X R ^ 2 := le_trans hX (by nlinarith)
  have h3 : R.d ^ 2 ≤ X R ^ 2 := Nat.pow_le_pow_left hd 2
  exact h.trans (max_le h2 h3)

lemma two_pow_beta_le : 2 ^ R.toInst.β ≤ X R ^ 2 :=
  (Nat.pow_le_pow_right (by norm_num) (Nat.lt_two_pow_self).le).trans (pow_beta_le R)

lemma beta_le : R.toInst.β ≤ X R ^ 2 := (Nat.lt_two_pow_self).le.trans (two_pow_beta_le R)

lemma coords_poly : mX R.toInst ≤ 15 * X R ^ 2 := by
  have h1 := two_pow_beta_le R
  have h2 := beta_le R
  have hX := X_ge_two R
  have hn : R.toInst.n ≤ X R := by show R.n ≤ X R; unfold X; omega
  have hXX : X R ≤ X R ^ 2 := by nlinarith
  unfold mX; nlinarith

lemma card_Br_poly : Fintype.card (Br R.toInst) ≤ 37 * X R ^ 3 := by
  have h := card_Br R.toInst
  have h1 := two_pow_beta_le R
  have h2 := pow_beta_le R
  have hX := X_ge_two R
  have hn : R.toInst.n ≤ X R := by show R.n ≤ X R; unfold X; omega
  have hd : R.toInst.d ≤ X R := by show R.d ≤ X R; unfold X; omega
  have hX23 : X R ^ 2 ≤ X R ^ 3 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have hnd : R.toInst.n * R.toInst.d ^ 2 ≤ X R ^ 3 := by
    calc R.toInst.n * R.toInst.d ^ 2 ≤ X R * X R ^ 2 := by gcongr
      _ = X R ^ 3 := by ring
  have : 4 * R.toInst.n * R.toInst.d ^ 2 ≤ 4 * X R ^ 3 := by nlinarith
  omega

/-- **Lemma N.2 size, polynomial form.** -/
theorem NX_card_poly : Fintype.card (St (Br R.toInst) (mX R.toInst)) ≤ 2368 * X R ^ 5 := by
  rw [card_St]
  have h1 := card_Br_poly R
  have h2 := coords_poly R
  have hX := X_ge_two R
  have h3 : mX R.toInst + 1 ≤ 16 * X R ^ 2 := by nlinarith
  calc Fintype.card (Br R.toInst) * (mX R.toInst + 1) * 4 ≤ (37 * X R ^ 3) * (16 * X R ^ 2) * 4 := by
        gcongr
    _ = 2368 * X R ^ 5 := by ring

lemma valid_poly :
    Fintype.card {v : Vx (St (Br R.toInst) (mX R.toInst)) (mX R.toInst) (DX R.toInst) //
      Valid (mX R.toInst) (DX R.toInst) v} ≤ 840559104 * X R ^ 11 := by
  have hv := card_valid (Q := St (Br R.toInst) (mX R.toInst)) (mX R.toInst) (DX R.toInst)
  have hq := NX_card_poly R
  have hm := coords_poly R
  have hX := X_ge_two R
  have hX2 : 1 ≤ X R ^ 2 := by nlinarith
  have hX5 : 1 ≤ X R ^ 5 := Nat.one_le_pow _ _ (by omega)
  have a1 : mX R.toInst + DX R.toInst + 1 ≤ 48 * X R ^ 2 := by unfold DX; nlinarith
  have a2 : Fintype.card (St (Br R.toInst) (mX R.toInst)) + 1 ≤ 2369 * X R ^ 5 := by nlinarith
  have a3 : mX R.toInst + 1 ≤ 16 * X R ^ 2 := by nlinarith
  have a4 : DX R.toInst + 1 ≤ 33 * X R ^ 2 := by unfold DX; nlinarith
  calc _ ≤ _ := hv
    _ ≤ 7 * (48 * X R ^ 2) * (2369 * X R ^ 5) * (16 * X R ^ 2) * (33 * X R ^ 2) * 2 := by gcongr
    _ = 840559104 * X R ^ 11 := by ring

lemma obs_card_poly : Fintype.card (Obs (mX R.toInst) (DX R.toInst) ⊕ Option Bool) ≤ 88 * X R ^ 2 := by
  rw [Fintype.card_sum, card_Obs, Fintype.card_option, Fintype.card_bool]
  have hm := coords_poly R
  have hX := X_ge_two R
  have hX2 : 4 ≤ X R ^ 2 := by nlinarith
  unfold DX; nlinarith

/-- **Size of the final filter**: at most `10^12 · (n+d+1)^13` vertices. -/
theorem final_card_poly : Fintype.card (VFinal R.toInst) ≤ 10 ^ 12 * X R ^ 13 := by
  rw [Bin.card_BV]
  have hV2 : Fintype.card ({v : Vx (St (Br R.toInst) (mX R.toInst)) (mX R.toInst) (DX R.toInst) //
      Valid (mX R.toInst) (DX R.toInst) v} ⊕ Bool) = Fintype.card {v : Vx (St (Br R.toInst) (mX R.toInst)) (mX R.toInst) (DX R.toInst) //
      Valid (mX R.toInst) (DX R.toInst) v} + 2 := by rw [Fintype.card_sum, Fintype.card_bool]
  rw [hV2]
  have h1 := valid_poly R
  have h2 := obs_card_poly R
  have hX := X_ge_two R
  have hX2 : 1 ≤ X R ^ 2 := by nlinarith
  have hX11 : 1 ≤ X R ^ 11 := Nat.one_le_pow _ _ (by omega)
  have hX13 : 1 ≤ X R ^ 13 := Nat.one_le_pow _ _ (by omega)
  have b1 : Fintype.card (Obs (mX R.toInst) (DX R.toInst) ⊕ Option Bool) + 1 ≤ 89 * X R ^ 2 := by
    omega
  have b2 : Fintype.card {v : Vx (St (Br R.toInst) (mX R.toInst)) (mX R.toInst) (DX R.toInst) //
      Valid (mX R.toInst) (DX R.toInst) v} + 2 ≤ 840559106 * X R ^ 11 := by omega
  calc _ ≤ 2 * (89 * X R ^ 2) * (840559106 * X R ^ 11) + 2 := by gcongr
    _ = 149619520868 * X R ^ 13 + 2 := by ring
    _ ≤ 10 ^ 12 * X R ^ 13 := by omega

/-- the DISJOINT-SEP instance: states `V ⊕ Bool`, letters `Obs ⊕ Option Bool` -/
theorem sep_card_poly :
    Fintype.card ({v : Vx (St (Br R.toInst) (mX R.toInst)) (mX R.toInst) (DX R.toInst) //
      Valid (mX R.toInst) (DX R.toInst) v} ⊕ Bool) ≤ 10 ^ 9 * X R ^ 11 ∧
    Fintype.card (Obs (mX R.toInst) (DX R.toInst) ⊕ Option Bool) ≤ 90 * X R ^ 2 := by
  have h1 := valid_poly R
  have h2 := obs_card_poly R
  have hX11 : 1 ≤ X R ^ 11 := Nat.one_le_pow _ _ (by have := X_ge_two R; omega)
  rw [Fintype.card_sum, Fintype.card_bool]
  omega

/-- **The threshold has polynomially many bits.** -/
theorem finalK_bits : finalK R.toInst < 2 ^ (200 * X R ^ 2) := by
  rw [finalK_eq]
  set m := mX R.toInst
  set D := DX R.toInst
  have hm := coords_poly R
  have hb := beta_le R
  have hX := X_ge_two R
  have hn : R.toInst.n ≤ X R := by show R.n ≤ X R; unfold X; omega
  have hX2 : 4 ≤ X R ^ 2 := by nlinarith
  have hXX : X R ≤ X R ^ 2 := by nlinarith
  -- geometric sums
  have g2 : ∑ e ∈ Finset.range (D + 1), 2 ^ e < 2 ^ (D + 1) := by
    clear_value m D
    induction D with
    | zero => simp
    | succ D ih => rw [Finset.sum_range_succ, pow_succ 2 (D + 1)]; omega
  have g3 : ∑ t ∈ Finset.range (m + 1), 3 ^ t < 3 ^ (m + 1) := NonVacuity.geom3_lt (m + 1)
  have g3' : 3 ^ (m + 1) ≤ 2 ^ (2 * (m + 1)) := by
    rw [pow_mul]; exact Nat.pow_le_pow_left (by norm_num) _
  have hD : D = 2 * m + 2 := rfl
  -- crude bound: every factor is ≤ 2^(something linear in m, n, β)
  have f1 : m + 2 * D + 10 ≤ 2 ^ (m + 2 * D + 10) := (Nat.lt_two_pow_self).le
  have f2 : 2 * 2 ^ (2 * R.toInst.n + R.toInst.β) * (∑ e ∈ Finset.range (D + 1), 2 ^ e) ≤
      2 ^ (2 * R.toInst.n + R.toInst.β + D + 2) := by
    calc _ ≤ 2 * 2 ^ (2 * R.toInst.n + R.toInst.β) * 2 ^ (D + 1) := by gcongr
      _ = 2 ^ (2 * R.toInst.n + R.toInst.β + D + 2) := by ring
  set E := 2 * R.toInst.n + R.toInst.β + D + 2 + 2 * (m + 1) + 2 with hE
  have f3 : 2 * 2 ^ (2 * R.toInst.n + R.toInst.β) * (∑ e ∈ Finset.range (D + 1), 2 ^ e) +
      (∑ t ∈ Finset.range (m + 1), 3 ^ t) + 3 ≤ 2 ^ E := by
    have e1 : 2 ^ (2 * R.toInst.n + R.toInst.β + D + 2) ≤ 2 ^ (E - 2) :=
      Nat.pow_le_pow_right (by norm_num) (by omega)
    have e2 : 2 ^ (2 * (m + 1)) ≤ 2 ^ (E - 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have e3 : 3 ≤ 2 ^ (E - 2) := by
      have : 2 ^ 2 ≤ 2 ^ (E - 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    have e4 : 2 ^ E = 4 * 2 ^ (E - 2) := by
      have hE2 : E = (E - 2) + 2 := by omega
      calc 2 ^ E = 2 ^ ((E - 2) + 2) := congrArg _ hE2
        _ = 4 * 2 ^ (E - 2) := by rw [pow_add]; ring
    omega
  calc (m + 2 * D + 10) * (2 * 2 ^ (2 * R.toInst.n + R.toInst.β) *
          (∑ e ∈ Finset.range (D + 1), 2 ^ e) + (∑ t ∈ Finset.range (m + 1), 3 ^ t) + 3) + 1
      ≤ 2 ^ (m + 2 * D + 10) * 2 ^ E + 1 := by gcongr
    _ < 2 ^ (m + 2 * D + 10) * 2 ^ E * 2 := by
        have h1 : 2 ≤ 2 ^ (m + 2 * D + 10) :=
          (show 2 = 2 ^ 1 by norm_num).le.trans (Nat.pow_le_pow_right (by norm_num) (by omega))
        have h2 : 1 ≤ 2 ^ E := Nat.one_le_two_pow
        nlinarith
    _ = 2 ^ (m + 2 * D + 10 + E + 1) := by ring
    _ ≤ 2 ^ (200 * X R ^ 2) := Nat.pow_le_pow_right (by norm_num) (by rw [hE, hD]; omega)

end Headline

#print axioms Headline.final_card_poly
#print axioms Headline.NX_card_poly
#print axioms Headline.sep_card_poly
#print axioms Headline.finalK_bits
