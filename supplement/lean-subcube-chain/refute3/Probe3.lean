import NonVacuity
import GrayFacts
open SubcubeHit TilingN1 ThmB Pfdm EndToEnd NonVacuity
#check @EndToEnd.tiling_iff_pfdm
#check @ThmB.FB_sso
#check @EndToEnd.tiling_iff_pfdm2
#check @Gray.edge_form
#check @Gray.gray_parity
-- consequence: untileable instance gives a NO-instance of PFDM
example : ¬ (let m := Fintype.card (Coord (AB bad) (Jb bad))
    let e := Fintype.equivFin (Coord (AB bad) (Jb bad))
    PFDMDec (FB (trieNFA m (fun p => p ∘ e ∈ family bad)) m (2*m+2)).toSpec
      (budget bad * Fintype.card (WIdx (2*m+2)) + Fintype.card (PIdx m) + 2)) := by
  intro h; exact bad_not_tiling ((tiling_iff_pfdm_trie bad).2 h)
example : (let m := Fintype.card (Coord (AB tiny) (Jb tiny))
    let e := Fintype.equivFin (Coord (AB tiny) (Jb tiny))
    PFDMDec (FB (trieNFA m (fun p => p ∘ e ∈ family tiny)) m (2*m+2)).toSpec
      (budget tiny * Fintype.card (WIdx (2*m+2)) + Fintype.card (PIdx m) + 2)) :=
  (tiling_iff_pfdm_trie tiny).1 tiny_tiling
-- lower-bound sanity: budget-1 is impossible even for tileable instance
example (I : Inst) (H : Finset (Coord (AB I) (Jb I) → Bool)) (hH : HitsAll H (family I)) :
  ¬ H.card < budget I := by have := (N1 I).1 H hH; omega
