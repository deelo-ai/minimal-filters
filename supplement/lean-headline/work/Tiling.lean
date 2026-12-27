import SubcubeCore
import Gray

/-!
# Theorem N1, semantic layer: Exp-Tiling ↦ a SUBCUBE-HIT family with h = K iff a tiling exists

An Exp-Tiling instance has a `2^n × 2^n` grid, tiles `Fin d`, relations `Rh, Rv`, an origin
tile `t0`, and an injective binary code `code : Fin d → {0,1}^b` with `b = 2^β`.

Addresses are bit vectors over `AB = Fin n ⊕ Fin n ⊕ Fin β`: the Gray codes of `x`, `y`
and the plain binary code of the bit index `k` (bit `i` of `k`, as in README.md §4.2 of
sso-upper; the order of the `β` bits is a coordinate permutation, absorbed by `e` in EndToEnd). The active block of address `(x,y,k)` is `(x mod 2, y mod 2, k)`.

The clause families are P2 (origin), P3 (valid codes), P4 (horizontal), P5 (vertical) of
README.md §4.2, written with *address subcubes*: P3 uses `g(x) g(y) *^β`, P4 uses
`sub(g(x), g(x+1)) g(y) *^β`, P5 the vertical analogue. P1 (the gadget) is added by
`SubcubeHit.Fam`.

Main theorem `N1`: for the family `𝓕(𝒯) = Fam act (clauses 𝒯)`:
* every hitting set has at least `K = 2 · 4^n · 2^β` points; and
* a hitting set with at most `K` points exists iff `𝒯` has a tiling.
-/

namespace TilingN1

open SubcubeHit Gray

set_option linter.unusedSectionVars false
set_option linter.deprecated false

structure Inst where
  n : ℕ
  d : ℕ
  β : ℕ
  Rh : Fin d → Fin d → Prop
  Rv : Fin d → Fin d → Prop
  t0 : Fin d
  code : Fin d → (Fin (2 ^ β) → Bool)
  code_inj : Function.Injective code

variable (I : Inst)

abbrev Pos := Fin (2 ^ I.n)
abbrev KIdx := Fin (2 ^ I.β)
abbrev AB := Fin I.n ⊕ Fin I.n ⊕ Fin I.β
abbrev Jb := Bool × Bool × KIdx I

def zero : Pos I := ⟨0, by positivity⟩
def nxt (x : Pos I) (h : x.val + 1 < 2 ^ I.n) : Pos I := ⟨x.val + 1, h⟩

/-- A tiling of the `2^n × 2^n` grid. -/
def Tiling : Prop :=
  ∃ τ : Pos I → Pos I → Fin I.d, τ (zero I) (zero I) = I.t0 ∧
    (∀ x y (h : x.val + 1 < 2 ^ I.n), I.Rh (τ x y) (τ (nxt I x h) y)) ∧
    (∀ x y (h : y.val + 1 < 2 ^ I.n), I.Rv (τ x y) (τ x (nxt I y h)))

/-- The address (bit vector) of `(x, y, k)`. -/
def enc (x y : Pos I) (k : KIdx I) : Addr (AB I)
  | Sum.inl i => grayF I.n x i
  | Sum.inr (Sum.inl i) => grayF I.n y i
  | Sum.inr (Sum.inr i) => binF I.β k i

variable {I}

lemma enc_inj {x y x' y' : Pos I} {k k' : KIdx I} (h : enc I x y k = enc I x' y' k') :
    x = x' ∧ y = y' ∧ k = k' := by
  refine ⟨(grayF_bijective _).1 (funext fun i => congrFun h (Sum.inl i)),
    (grayF_bijective _).1 (funext fun i => congrFun h (Sum.inr (Sum.inl i))),
    (binF_bijective _).1 (funext fun i => congrFun h (Sum.inr (Sum.inr i)))⟩

lemma enc_surj (a : Addr (AB I)) : ∃ x y k, a = enc I x y k := by
  obtain ⟨x, hx⟩ := (grayF_bijective I.n).2 (fun i => a (Sum.inl i))
  obtain ⟨y, hy⟩ := (grayF_bijective I.n).2 (fun i => a (Sum.inr (Sum.inl i)))
  obtain ⟨k, hk⟩ := (binF_bijective I.β).2 (fun i => a (Sum.inr (Sum.inr i)))
  refine ⟨x, y, k, funext fun b => ?_⟩
  rcases b with i | i | i
  · exact (congrFun hx i).symm
  · exact (congrFun hy i).symm
  · exact (congrFun hk i).symm

variable (I)

lemma encP_bij : Function.Bijective (fun p : Pos I × Pos I × KIdx I => enc I p.1 p.2.1 p.2.2) :=
  ⟨fun p q h => by
    obtain ⟨h1, h2, h3⟩ := enc_inj h
    exact Prod.ext h1 (Prod.ext h2 h3),
   fun a => by obtain ⟨x, y, k, rfl⟩ := enc_surj a; exact ⟨(x, y, k), rfl⟩⟩

noncomputable def E : Pos I × Pos I × KIdx I ≃ Addr (AB I) := Equiv.ofBijective _ (encP_bij I)

noncomputable def dec (a : Addr (AB I)) : Pos I × Pos I × KIdx I := (E I).symm a

variable {I}

@[simp] lemma dec_enc (x y : Pos I) (k : KIdx I) : dec I (enc I x y k) = (x, y, k) :=
  (E I).symm_apply_apply (x, y, k)

variable (I)

/-- Parity bit of a coordinate. -/
def par (x : Pos I) : Bool := decide (x.val % 2 = 1)

/-- The active block `(x mod 2, y mod 2, k)` of an address. -/
noncomputable def act (a : Addr (AB I)) : Jb I :=
  (par I (dec I a).1, par I (dec I a).2.1, (dec I a).2.2)

/-! ### Address subcubes -/

def fixA (a0 : Addr (AB I)) : AB I → Option Bool := fun b => some (a0 b)

def α3 (x y : Pos I) : AB I → Option Bool
  | Sum.inl i => some (grayF I.n x i)
  | Sum.inr (Sum.inl i) => some (grayF I.n y i)
  | Sum.inr (Sum.inr _) => none

/-- `sub(g(x), g(x+1)) g(y) *^β`. -/
def α4 (x : Pos I) (h : x.val + 1 < 2 ^ I.n) (y : Pos I) : AB I → Option Bool
  | Sum.inl i =>
      if grayF I.n x i = grayF I.n (nxt I x h) i then some (grayF I.n x i) else none
  | Sum.inr (Sum.inl i) => some (grayF I.n y i)
  | Sum.inr (Sum.inr _) => none

/-- `g(x) sub(g(y), g(y+1)) *^β`. -/
def α5 (x y : Pos I) (h : y.val + 1 < 2 ^ I.n) : AB I → Option Bool
  | Sum.inl i => some (grayF I.n x i)
  | Sum.inr (Sum.inl i) =>
      if grayF I.n y i = grayF I.n (nxt I y h) i then some (grayF I.n y i) else none
  | Sum.inr (Sum.inr _) => none

variable {I}

lemma hits_fixA (a0 a : Addr (AB I)) : Hits a (fixA I a0) ↔ a = a0 := by
  constructor
  · intro h; funext b
    rcases h b with h1 | h1 <;> simp [fixA] at h1; exact h1.symm
  · rintro rfl b; right; rfl

lemma hits_α3 (x y : Pos I) (a : Addr (AB I)) : Hits a (α3 I x y) ↔ ∃ k, a = enc I x y k := by
  constructor
  · intro h
    obtain ⟨x', y', k, rfl⟩ := enc_surj a
    have hx : x' = x := (grayF_bijective _).1 (funext fun i => by
      rcases h (Sum.inl i) with h1 | h1 <;> simp [α3, enc] at h1; exact h1.symm)
    have hy : y' = y := (grayF_bijective _).1 (funext fun i => by
      rcases h (Sum.inr (Sum.inl i)) with h1 | h1 <;> simp [α3, enc] at h1; exact h1.symm)
    exact ⟨k, by rw [hx, hy]⟩
  · rintro ⟨k, rfl⟩ b
    rcases b with i | i | i <;> simp [α3, enc]

/-- The one-coordinate-free subcube spanned by two adjacent Gray words contains exactly them. -/
lemma gray_sub_iff (x : Pos I) (h : x.val + 1 < 2 ^ I.n) (x' : Pos I) :
    (∀ i, grayF I.n x i = grayF I.n (nxt I x h) i → grayF I.n x' i = grayF I.n x i) ↔
      (x' = x ∨ x' = nxt I x h) := by
  obtain ⟨i0, hi0, hj⟩ := gray_adj I.n x.val h
  constructor
  · intro hs
    by_cases hc : grayF I.n x' i0 = grayF I.n x i0
    · left
      apply (grayF_bijective _).1
      funext i
      by_cases hi : i = i0
      · rw [hi]; exact hc
      · exact hs i (hj i hi)
    · right
      apply (grayF_bijective _).1
      funext i
      by_cases hi : i = i0
      · rw [hi]
        have h1 : grayF I.n x' i0 ≠ grayF I.n x i0 := hc
        have h2 : grayF I.n x i0 ≠ grayF I.n (nxt I x h) i0 := hi0
        revert h1 h2
        cases grayF I.n x' i0 <;> cases grayF I.n x i0 <;>
          cases grayF I.n (nxt I x h) i0 <;> simp
      · rw [hs i (hj i hi)]; exact hj i hi
  · rintro (rfl | rfl) i hi
    · rfl
    · exact hi.symm

lemma hits_α4 (x : Pos I) (h : x.val + 1 < 2 ^ I.n) (y : Pos I) (a : Addr (AB I)) :
    Hits a (α4 I x h y) ↔ ∃ k, a = enc I x y k ∨ a = enc I (nxt I x h) y k := by
  constructor
  · intro hh
    obtain ⟨x', y', k, rfl⟩ := enc_surj a
    have hy : y' = y := (grayF_bijective _).1 (funext fun i => by
      rcases hh (Sum.inr (Sum.inl i)) with h1 | h1 <;> simp [α4, enc] at h1; exact h1.symm)
    have hx : x' = x ∨ x' = nxt I x h := by
      rw [← gray_sub_iff x h x']
      intro i hi
      rcases hh (Sum.inl i) with h1 | h1 <;> simp [α4, enc, hi] at h1; exact h1.symm.trans hi.symm
    subst hy
    rcases hx with rfl | rfl
    · exact ⟨k, Or.inl rfl⟩
    · exact ⟨k, Or.inr rfl⟩
  · rintro ⟨k, hk⟩ b
    have hx : ∀ x', (x' = x ∨ x' = nxt I x h) → ∀ i, α4 I x h y (Sum.inl i) = none ∨
        α4 I x h y (Sum.inl i) = some (grayF I.n x' i) := by
      intro x' hx' i
      have := (gray_sub_iff x h x').2 hx' i
      by_cases hc : grayF I.n x i = grayF I.n (nxt I x h) i
      · right; simp [α4, hc, this hc]
      · left; simp [α4, hc]
    rcases hk with rfl | rfl <;> rcases b with i | i | i
    · exact hx x (Or.inl rfl) i
    · simp [α4, enc]
    · simp [α4, enc]
    · exact hx _ (Or.inr rfl) i
    · simp [α4, enc]
    · simp [α4, enc]

lemma hits_α5 (x y : Pos I) (h : y.val + 1 < 2 ^ I.n) (a : Addr (AB I)) :
    Hits a (α5 I x y h) ↔ ∃ k, a = enc I x y k ∨ a = enc I x (nxt I y h) k := by
  constructor
  · intro hh
    obtain ⟨x', y', k, rfl⟩ := enc_surj a
    have hx : x' = x := (grayF_bijective _).1 (funext fun i => by
      rcases hh (Sum.inl i) with h1 | h1 <;> simp [α5, enc] at h1; exact h1.symm)
    have hy : y' = y ∨ y' = nxt I y h := by
      rw [← gray_sub_iff y h y']
      intro i hi
      rcases hh (Sum.inr (Sum.inl i)) with h1 | h1 <;> simp [α5, enc, hi] at h1
      exact h1.symm.trans hi.symm
    subst hx
    rcases hy with rfl | rfl
    · exact ⟨k, Or.inl rfl⟩
    · exact ⟨k, Or.inr rfl⟩
  · rintro ⟨k, hk⟩ b
    have hy : ∀ y', (y' = y ∨ y' = nxt I y h) → ∀ i, α5 I x y h (Sum.inr (Sum.inl i)) = none ∨
        α5 I x y h (Sum.inr (Sum.inl i)) = some (grayF I.n y' i) := by
      intro y' hy' i
      have := (gray_sub_iff y h y').2 hy' i
      by_cases hc : grayF I.n y i = grayF I.n (nxt I y h) i
      · right; simp [α5, hc, this hc]
      · left; simp [α5, hc]
    rcases hk with rfl | rfl <;> rcases b with i | i | i
    · simp [α5, enc]
    · exact hy y (Or.inl rfl) i
    · simp [α5, enc]
    · simp [α5, enc]
    · exact hy _ (Or.inr rfl) i
    · simp [α5, enc]

variable (I)

/-! ### The clauses P2–P5 -/

noncomputable def clauses : Set (Clause (AB I)) :=
  {c | (∃ k, c = ⟨fixA I (enc I (zero I) (zero I) k), fun _ => I.code I.t0 k⟩) ∨
       (∃ x y, ∃ w : KIdx I → Bool, w ∉ Set.range I.code ∧
          c = ⟨α3 I x y, fun a => !(w (dec I a).2.2)⟩) ∨
       (∃ x y, ∃ h : x.val + 1 < 2 ^ I.n, ∃ t u, ¬ I.Rh t u ∧
          c = ⟨α4 I x h y, fun a => if (dec I a).1 = x then !(I.code t (dec I a).2.2)
                                     else !(I.code u (dec I a).2.2)⟩) ∨
       (∃ x y, ∃ h : y.val + 1 < 2 ^ I.n, ∃ t u, ¬ I.Rv t u ∧
          c = ⟨α5 I x y h, fun a => if (dec I a).2.1 = y then !(I.code t (dec I a).2.2)
                                     else !(I.code u (dec I a).2.2)⟩)}

variable {I}

lemma par_nxt (x : Pos I) (h : x.val + 1 < 2 ^ I.n) : par I (nxt I x h) ≠ par I x := by
  simp only [par, nxt]
  by_cases hx : x.val % 2 = 1
  · have : ¬ (x.val + 1) % 2 = 1 := by omega
    simp [hx, this]
  · have : (x.val + 1) % 2 = 1 := by omega
    simp [hx, this]

lemma nxt_ne (x : Pos I) (h : x.val + 1 < 2 ^ I.n) : nxt I x h ≠ x := by
  intro e; have := congrArg Fin.val e; simp [nxt] at this

lemma mem2 (k : KIdx I) :
    (⟨fixA I (enc I (zero I) (zero I) k), fun _ => I.code I.t0 k⟩ : Clause (AB I)) ∈ clauses I :=
  Or.inl ⟨k, rfl⟩

lemma mem3 (x y : Pos I) (w : KIdx I → Bool) (hw : w ∉ Set.range I.code) :
    (⟨α3 I x y, fun a => !(w (dec I a).2.2)⟩ : Clause (AB I)) ∈ clauses I :=
  Or.inr (Or.inl ⟨x, y, w, hw, rfl⟩)

lemma mem4 (x y : Pos I) (h : x.val + 1 < 2 ^ I.n) (t u : Fin I.d) (hr : ¬ I.Rh t u) :
    (⟨α4 I x h y, fun a => if (dec I a).1 = x then !(I.code t (dec I a).2.2)
        else !(I.code u (dec I a).2.2)⟩ : Clause (AB I)) ∈ clauses I :=
  Or.inr (Or.inr (Or.inl ⟨x, y, h, t, u, hr, rfl⟩))

lemma mem5 (x y : Pos I) (h : y.val + 1 < 2 ^ I.n) (t u : Fin I.d) (hr : ¬ I.Rv t u) :
    (⟨α5 I x y h, fun a => if (dec I a).2.1 = y then !(I.code t (dec I a).2.2)
        else !(I.code u (dec I a).2.2)⟩ : Clause (AB I)) ∈ clauses I :=
  Or.inr (Or.inr (Or.inr ⟨x, y, h, t, u, hr, rfl⟩))

theorem clauses_wf : ∀ c ∈ clauses I, WF (act I) c := by
  intro c hc
  simp only [clauses, Set.mem_setOf_eq] at hc
  rcases hc with (⟨k, rfl⟩ | ⟨x, y, w, -, rfl⟩ | ⟨x, y, h, t, u, -, rfl⟩ | ⟨x, y, h, t, u, -, rfl⟩)
  · intro a a' ha ha' _
    rw [(hits_fixA _ _).1 ha, (hits_fixA _ _).1 ha']
  · intro a a' ha ha' hact
    obtain ⟨k, rfl⟩ := (hits_α3 x y a).1 ha
    obtain ⟨k', rfl⟩ := (hits_α3 x y a').1 ha'
    simp only [act, dec_enc, Prod.mk.injEq] at hact
    rw [hact.2.2]
  · intro a a' ha ha' hact
    obtain ⟨k, hk⟩ := (hits_α4 x h y a).1 ha
    obtain ⟨k', hk'⟩ := (hits_α4 x h y a').1 ha'
    rcases hk with rfl | rfl <;> rcases hk' with rfl | rfl <;>
      simp only [act, dec_enc, Prod.mk.injEq] at hact
    · rw [hact.2.2]
    · exact absurd hact.1.symm (par_nxt x h)
    · exact absurd hact.1 (par_nxt x h)
    · rw [hact.2.2]
  · intro a a' ha ha' hact
    obtain ⟨k, hk⟩ := (hits_α5 x y h a).1 ha
    obtain ⟨k', hk'⟩ := (hits_α5 x y h a').1 ha'
    rcases hk with rfl | rfl <;> rcases hk' with rfl | rfl <;>
      simp only [act, dec_enc, Prod.mk.injEq] at hact
    · rw [hact.2.2]
    · exact absurd hact.2.1.symm (par_nxt y h)
    · exact absurd hact.2.1 (par_nxt y h)
    · rw [hact.2.2]

lemma bool_ne_not {a b : Bool} (h : a ≠ b) : a = !b := by cases a <;> cases b <;> simp_all

lemma exists_ne_of_code_ne {t t' : Fin I.d} (h : t ≠ t') : ∃ k, I.code t k ≠ I.code t' k := by
  by_contra hc; push_neg at hc
  exact h (I.code_inj (funext hc))

/-- **Satisfiability of P2–P5 is exactly tileability.** -/
theorem sat_iff_tiling : Sat (clauses I) ↔ Tiling I := by
  constructor
  · rintro ⟨σ, hσ⟩
    let word : Pos I → Pos I → KIdx I → Bool := fun x y k => σ (enc I x y k)
    have hrange : ∀ x y, word x y ∈ Set.range I.code := by
      intro x y
      by_contra hw
      obtain ⟨a, ha, hsa⟩ := hσ _ (mem3 x y (word x y) hw)
      obtain ⟨k, rfl⟩ := (hits_α3 x y a).1 ha
      simp [word] at hsa
    choose τ hτ using hrange
    refine ⟨τ, ?_, ?_, ?_⟩
    · apply I.code_inj; funext k
      rw [hτ]
      obtain ⟨a, ha, hsa⟩ := hσ _ (mem2 k)
      rw [(hits_fixA _ _).1 ha] at hsa
      exact hsa
    · intro x y h
      by_contra hr
      obtain ⟨a, ha, hsa⟩ := hσ _ (mem4 x y h _ _ hr)
      obtain ⟨k, rfl | rfl⟩ := (hits_α4 x h y a).1 ha
      · simp only [dec_enc, if_pos rfl, hτ] at hsa; simp [word] at hsa
      · simp only [dec_enc, if_neg (nxt_ne x h), hτ] at hsa; simp [word] at hsa
    · intro x y h
      by_contra hr
      obtain ⟨a, ha, hsa⟩ :=
        hσ _ (mem5 x y h _ _ hr)
      obtain ⟨k, rfl | rfl⟩ := (hits_α5 x y h a).1 ha
      · simp only [dec_enc, if_pos rfl, hτ] at hsa; simp [word] at hsa
      · simp only [dec_enc, if_neg (nxt_ne y h), hτ] at hsa; simp [word] at hsa
  · rintro ⟨τ, h0, hh, hv⟩
    refine ⟨fun a => I.code (τ (dec I a).1 (dec I a).2.1) (dec I a).2.2, ?_⟩
    intro c hc
    simp only [clauses, Set.mem_setOf_eq] at hc
    rcases hc with (⟨k, rfl⟩ | ⟨x, y, w, hw, rfl⟩ | ⟨x, y, h, t, u, hr, rfl⟩ | ⟨x, y, h, t, u, hr, rfl⟩)
    · exact ⟨_, (hits_fixA _ _).2 rfl, by simp [h0]⟩
    · have hne : w ≠ I.code (τ x y) := fun e => hw ⟨_, e.symm⟩
      obtain ⟨k, hk⟩ : ∃ k, w k ≠ I.code (τ x y) k := by
        by_contra hc; push_neg at hc; exact hne (funext hc)
      exact ⟨enc I x y k, (hits_α3 x y _).2 ⟨k, rfl⟩, by simp [bool_ne_not (Ne.symm hk)]⟩
    · by_cases ht : t = τ x y
      · have hu : u ≠ τ (nxt I x h) y := by
          rintro rfl; exact hr (ht ▸ hh x y h)
        obtain ⟨k, hk⟩ := exists_ne_of_code_ne hu
        refine ⟨enc I (nxt I x h) y k, (hits_α4 x h y _).2 ⟨k, Or.inr rfl⟩, ?_⟩
        simp only [dec_enc, if_neg (nxt_ne x h)]
        exact bool_ne_not (Ne.symm hk)
      · obtain ⟨k, hk⟩ := exists_ne_of_code_ne ht
        refine ⟨enc I x y k, (hits_α4 x h y _).2 ⟨k, Or.inl rfl⟩, ?_⟩
        simp only [dec_enc, if_pos rfl]
        exact bool_ne_not (Ne.symm hk)
    · by_cases ht : t = τ x y
      · have hu : u ≠ τ x (nxt I y h) := by
          rintro rfl; exact hr (ht ▸ hv x y h)
        obtain ⟨k, hk⟩ := exists_ne_of_code_ne hu
        refine ⟨enc I x (nxt I y h) k, (hits_α5 x y h _).2 ⟨k, Or.inr rfl⟩, ?_⟩
        simp only [dec_enc, if_neg (nxt_ne y h)]
        exact bool_ne_not (Ne.symm hk)
      · obtain ⟨k, hk⟩ := exists_ne_of_code_ne ht
        refine ⟨enc I x y k, (hits_α5 x y h _).2 ⟨k, Or.inl rfl⟩, ?_⟩
        simp only [dec_enc, if_pos rfl]
        exact bool_ne_not (Ne.symm hk)

variable (I)

/-- The SUBCUBE-HIT family `𝓕(𝒯)` (P1 ∪ P2 ∪ … ∪ P5) over coordinates `AB ⊕ (J × Fin 3)`. -/
noncomputable def family : Set (Coord (AB I) (Jb I) → Option Bool) := Fam (act I) (clauses I)

/-- The budget `K = 2 · |addresses| = 2 · 4^n · 2^β`. -/
def budget : ℕ := 2 * Fintype.card (Addr (AB I))

lemma budget_eq : budget I = 2 * 2 ^ (2 * I.n + I.β) := by
  simp [budget, Fintype.card_sum]; ring_nf

/-- **Theorem N1 (semantic form, machine-checked).** -/
theorem N1 :
    (∀ H : Finset (Coord (AB I) (Jb I) → Bool), HitsAll H (family I) → budget I ≤ H.card) ∧
    ((∃ H : Finset (Coord (AB I) (Jb I) → Bool), HitsAll H (family I) ∧ H.card ≤ budget I)
      ↔ Tiling I) :=
  ⟨fun H hH => lower_bound _ _ H hH,
   (reduction (act I) (clauses I) clauses_wf).trans sat_iff_tiling⟩

/-- The same, with the hitting number `h`: `h ≥ K`, and `h = K` iff a tiling exists. -/
theorem N1_exact (h : ℕ) (hh : IsMinHit (family I) h) :
    budget I ≤ h ∧ (h = budget I ↔ Tiling I) := by
  have := exact_budget (act I) (clauses I) clauses_wf h hh
  exact ⟨this.1, this.2.trans sat_iff_tiling⟩

end TilingN1

#print axioms TilingN1.N1
#print axioms TilingN1.N1_exact
#print axioms TilingN1.budget_eq
