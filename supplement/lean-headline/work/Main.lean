import Size
import Acyclic

/-!
# MAIN: the SSO headline as one machine-checked theorem

For every Exp-Tiling instance `R` (grid `2^n × 2^n`, tiles `Fin d`, relations `R_h`, `R_v`,
origin tile `t₀`), with `X = n + d + 1`:

1. `R` is tileable ⟺ the explicit filter `finalFilter R` (observations `{a, b}`, colours
   `{false, true}`) has a deterministic output simulator with at most `finalK R` states;
2. `finalFilter R` is single-coloured, string-single-output (SSO) and acyclic;
3. it has at most `10^12 · X^13` vertices, and `finalK R < 2^(200·X²)` (polynomially many bits);
4. `R` is tileable ⟺ the explicit NFA `sepX R` (two final sets with disjoint languages,
   at most `10^9·X^11` states, at most `90·X²` letters) has a separating complete DFA with at most
   `K·T + P_max + 2` states (DISJOINT-SEP).

All constructions are explicit Lean definitions. Not formalised: running time, and the
NEXP-hardness of Exp-Tiling (Fürer 1984; van Emde Boas 1997).
-/

namespace Headline

open SubcubeHit TilingN1 ThmB Pfdm EndToEnd LemmaN2 Machine Bin

theorem MAIN (R : Raw) :
    (R.Tileable ↔ PFDMDec (finalFilter R.toInst).toSpec (finalK R.toInst)) ∧
    SingleColour (finalFilter R.toInst) (colB (col2 (V := {v : Vx (St (Br R.toInst) (mX R.toInst))
        (mX R.toInst) (DX R.toInst) // Valid (mX R.toInst) (DX R.toInst) v})) false true) ∧
    SSO (finalFilter R.toInst) (colB (col2 (V := {v : Vx (St (Br R.toInst) (mX R.toInst))
        (mX R.toInst) (DX R.toInst) // Valid (mX R.toInst) (DX R.toInst) v})) false true) ∧
    Acyclic (finalFilter R.toInst) ∧
    Fintype.card (VFinal R.toInst) ≤ 10 ^ 12 * (R.n + R.d + 1) ^ 13 ∧
    finalK R.toInst < 2 ^ (200 * (R.n + R.d + 1) ^ 2) ∧
    (R.Tileable ↔ SepDec (sepX R.toInst)
      (budget R.toInst * Fintype.card (WIdx (DX R.toInst)) + Fintype.card (PIdx (mX R.toInst)) + 2)) ∧
    (sepX R.toInst).L1 ∩ (sepX R.toInst).L0 = ∅ ∧
    Fintype.card ({v : Vx (St (Br R.toInst) (mX R.toInst)) (mX R.toInst) (DX R.toInst) //
      Valid (mX R.toInst) (DX R.toInst) v} ⊕ Bool) ≤ 10 ^ 9 * (R.n + R.d + 1) ^ 11 ∧
    Fintype.card (Obs (mX R.toInst) (DX R.toInst) ⊕ Option Bool) ≤ 90 * (R.n + R.d + 1) ^ 2 :=
  ⟨headline R, (final_sso _).1, (final_sso _).2, final_acyclic _, final_card_poly R,
   finalK_bits R, headline_sep R, sepX_disjoint _, (sep_card_poly R).1, (sep_card_poly R).2⟩

/-- **Lemma N.2 as one statement**: the explicit automaton `NX` has at most `2368·X^5` states and
accepts, among words of length `m`, exactly the SUBCUBE-HIT family `𝓕(R)` (read in the explicit
order `eX`). -/
theorem LEMMA_N2 (R : Raw) :
    Fintype.card (St (Br R.toInst) (mX R.toInst)) ≤ 2368 * (R.n + R.d + 1) ^ 5 ∧
    mX R.toInst ≤ 15 * (R.n + R.d + 1) ^ 2 ∧
    ∀ p : Fin (mX R.toInst) → Option Bool,
      Acc (NX R.toInst) (mX R.toInst) p ↔ p ∘ eX R.toInst ∈ family R.toInst :=
  ⟨NX_card_poly R, coords_poly R, fun p => N2_lang _ _ p⟩

end Headline

#print axioms Headline.MAIN
#print axioms Headline.LEMMA_N2
