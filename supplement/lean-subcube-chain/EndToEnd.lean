import Tiling
import ThmBLower

/-!
# End to end: Exp-Tiling → SUBCUBE-HIT (Theorem N1) → SSO filter minimisation (Theorem B)

For a tiling instance `I`, the coordinates of the SUBCUBE-HIT family `𝓕(I)` are
`ι = AB ⊕ (J × Fin 3)`, `|ι| = 2n + β + 12·2^β`. Fix any ordering `e : ι ≃ Fin m` of the
coordinates and **any** NFA `N` over `{0,1,*}` whose accepted words of length `m` are exactly
the patterns of `𝓕(I)` read in that order (this is Lemma N.2's job; see the README for what is
*not* checked: that such an `N` exists with polynomially many states and is computable in
polynomial time). Then for every trie depth `D` with `T = 2^{D+1}-1 > P_max + 1`:

  `I` has a tiling  ↔  `F_N` has a deterministic output simulator with at most
                        `K·T + P_max + 2` states,  `K = 2·4^n·2^β`.
-/

namespace EndToEnd

open SubcubeHit TilingN1 ThmB Pfdm

set_option linter.unusedSectionVars false

variable {ι : Type} {m : ℕ}

lemma hits_comp (e : ι ≃ Fin m) (σ : ι → Bool) (p : Fin m → Option Bool) :
    Hits (σ ∘ e.symm) p ↔ Hits σ (p ∘ e) := by
  constructor
  · intro h i; simpa using h (e i)
  · intro h j; simpa using h (e.symm j)

/-- Hitting sets transfer along a reordering of coordinates, preserving size bounds. -/
lemma transfer [DecidableEq ι] (e : ι ≃ Fin m) (Fam : Set (ι → Option Bool)) (P : (Fin m → Option Bool) → Prop)
    (hP : ∀ p, P p ↔ p ∘ e ∈ Fam) (K : ℕ) :
    (∃ H : Finset (ι → Bool), HitsAll H Fam ∧ H.card ≤ K) ↔
      (∃ H : Finset (Fin m → Bool), (∀ p, P p → ∃ σ ∈ H, Hits σ p) ∧ H.card ≤ K) := by
  classical
  constructor
  · rintro ⟨H, hH, hK⟩
    refine ⟨H.image (fun σ => σ ∘ e.symm), ?_, (Finset.card_image_le).trans hK⟩
    intro p hp
    obtain ⟨σ, hσ, hhit⟩ := hH _ ((hP p).1 hp)
    exact ⟨σ ∘ e.symm, Finset.mem_image.2 ⟨σ, hσ, rfl⟩, (hits_comp e σ p).2 hhit⟩
  · rintro ⟨H, hH, hK⟩
    refine ⟨H.image (fun τ => τ ∘ e), ?_, (Finset.card_image_le).trans hK⟩
    intro p hp
    have hp' : P (p ∘ e.symm) := (hP _).2 (by simpa [Function.comp_def] using hp)
    obtain ⟨τ, hτ, hhit⟩ := hH _ hp'
    refine ⟨τ ∘ e, Finset.mem_image.2 ⟨τ, hτ, rfl⟩, ?_⟩
    have := (hits_comp e (τ ∘ e) (p ∘ e.symm)).1 (by simpa [Function.comp_def] using hhit)
    simpa [Function.comp_def] using this

lemma card_coords (I : Inst) :
    Fintype.card (Coord (AB I) (Jb I)) = 2 * I.n + I.β + 12 * 2 ^ I.β := by
  simp [Coord, AB, Jb, Fintype.card_sum, Fintype.card_prod]; ring

/-- **End-to-end reduction (machine-checked modulo the automaton presentation).** -/
theorem tiling_iff_pfdm (I : Inst) {Q : Type} (N : NFA Q)
    (e : Coord (AB I) (Jb I) ≃ Fin m)
    (hN : ∀ p : Fin m → Option Bool, Acc N m p ↔ p ∘ e ∈ family I)
    (D : ℕ) (hT : Fintype.card (PIdx m) + 1 < Fintype.card (WIdx D)) :
    Tiling I ↔
      PFDMDec (FB N m D).toSpec
        (budget I * Fintype.card (WIdx D) + Fintype.card (PIdx m) + 2) := by
  classical
  have hF : ∃ p, Acc N m p := by
    let a0 : Addr (AB I) := fun _ => false
    refine ⟨gadPat (act I) a0 (gadget.head (by simp [gadget])) ∘ e.symm, (hN _).2 ?_⟩
    simp only [Function.comp_def, Equiv.symm_apply_apply]
    exact Or.inl ⟨a0, _, List.head_mem _, rfl⟩
  rw [← (N1 I).2, transfer e (family I) (Acc N m) hN]
  exact thmB hF hT (budget I)

end EndToEnd

#print axioms EndToEnd.tiling_iff_pfdm
#print axioms EndToEnd.card_coords
