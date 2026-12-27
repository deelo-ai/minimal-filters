import Mathlib
set_option linter.unusedSectionVars false

/-!
# Track gap-closure: finite/arithmetic cores, machine-checked.

* `additive_barrier`  : ((K+d)/K)^k ≤ exp(k d / K).  Product amplification of an additive gap
                         d at threshold K by k exact-multiplicative factors yields ratio ≤ e^{kd/K}.
* `additive_barrier_small` : if k*d ≤ K/ m ... ratio ≤ exp(1/m) (instantiation).
* `frac_clique_conormal` : the tensor of fractional cliques of G and H is a fractional clique of the
                         co-normal (disjunctive) product.  Hence χ_f(G * H) ≥ χ_f(G) χ_f(H).
* `dist_states_differ` : in any DFA consistent with a partial labelling, two distinguishable
                         prefixes reach different states (basis of  sep ≥ χ(Dist)).
* `double_count`       : double-counting step of Theorem P(d).

NOT formalised here: LP duality (χ_f = max fractional clique), used to turn
`frac_clique_conormal` into χ_f(G*H) ≥ χ_f(G)χ_f(H); and all D_k-specific glue
(which words of D_k are labelled, length bookkeeping).
-/

namespace GapClosure

open Finset BigOperators

theorem additive_barrier (K d : ℝ) (hK : 0 < K) (hd : 0 ≤ d) (k : ℕ) :
    ((K + d) / K) ^ k ≤ Real.exp (k * d / K) := by
  have h1 : (K + d) / K = 1 + d / K := by field_simp
  have h2 : (K + d) / K ≤ Real.exp (d / K) := by
    rw [h1]; have := Real.add_one_le_exp (d / K); linarith
  have h0 : 0 ≤ (K + d) / K := by positivity
  calc ((K + d) / K) ^ k ≤ (Real.exp (d / K)) ^ k := pow_le_pow_left₀ h0 h2 k
    _ = Real.exp (k * (d / K)) := by rw [← Real.exp_natCast_mul]
    _ = Real.exp (k * d / K) := by ring_nf

/-- the amplified ratio is below `exp ε` as soon as `k*d ≤ ε*K`. -/
theorem additive_barrier_small (K d ε : ℝ) (hK : 0 < K) (hd : 0 ≤ d) (k : ℕ)
    (hk : (k : ℝ) * d ≤ ε * K) : ((K + d) / K) ^ k ≤ Real.exp ε := by
  refine (additive_barrier K d hK hd k).trans ?_
  apply Real.exp_le_exp.mpr
  rw [div_le_iff₀ hK]; linarith

section conormal
variable {V W : Type*} [DecidableEq V] [DecidableEq W]

/-- independence in a graph given by a symmetric adjacency relation -/
def Indep (adj : V → V → Prop) (S : Finset V) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, ¬ adj x y

/-- co-normal (disjunctive) product adjacency -/
def conormal (adjG : V → V → Prop) (adjH : W → W → Prop) (p q : V × W) : Prop :=
  adjG p.1 q.1 ∨ adjH p.2 q.2

/-- a fractional clique: nonnegative weights with total ≤ 1 on every independent set -/
def FracClique (adj : V → V → Prop) (w : V → ℝ) : Prop :=
  (∀ v, 0 ≤ w v) ∧ ∀ S : Finset V, Indep adj S → ∑ v ∈ S, w v ≤ 1

theorem frac_clique_conormal (adjG : V → V → Prop) (adjH : W → W → Prop)
    (w : V → ℝ) (w' : W → ℝ) (hw : FracClique adjG w) (hw' : FracClique adjH w') :
    FracClique (conormal adjG adjH) (fun p => w p.1 * w' p.2) := by
  refine ⟨fun p => mul_nonneg (hw.1 _) (hw'.1 _), ?_⟩
  intro S hS
  set S1 := S.image Prod.fst
  set S2 := S.image Prod.snd
  have hI1 : Indep adjG S1 := by
    intro x hx y hy hxy
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hy
    exact hS p hp q hq (Or.inl hxy)
  have hI2 : Indep adjH S2 := by
    intro x hx y hy hxy
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hy
    exact hS p hp q hq (Or.inr hxy)
  have hsub : S ⊆ S1 ×ˢ S2 := by
    intro p hp
    exact Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ hp, Finset.mem_image_of_mem _ hp⟩
  have hnn : ∀ p ∈ S1 ×ˢ S2, 0 ≤ w p.1 * w' p.2 := fun p _ => mul_nonneg (hw.1 _) (hw'.1 _)
  calc ∑ p ∈ S, w p.1 * w' p.2 ≤ ∑ p ∈ S1 ×ˢ S2, w p.1 * w' p.2 :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun p hp _ => hnn p hp)
    _ = (∑ x ∈ S1, w x) * (∑ y ∈ S2, w' y) := by rw [Finset.sum_mul_sum, Finset.sum_product]
    _ ≤ 1 * 1 := by
        apply mul_le_mul (hw.2 S1 hI1) (hw'.2 S2 hI2)
          (Finset.sum_nonneg (fun y _ => hw'.1 y)) zero_le_one
    _ = 1 := by norm_num

end conormal

section dfa
variable {α Q : Type*}

def run (δ : Q → α → Q) (q : Q) : List α → Q
  | [] => q
  | a :: w => run δ (δ q a) w

theorem run_append (δ : Q → α → Q) (q : Q) (x z : List α) :
    run δ q (x ++ z) = run δ (run δ q x) z := by
  induction x generalizing q with
  | nil => rfl
  | cons a x ih => simp [run, ih]

/-- `D = (δ,q0,F)` is consistent with a partial labelling `lab`. -/
def Consistent (δ : Q → α → Q) (q0 : Q) (F : Q → Prop) (lab : List α → Option Bool) : Prop :=
  ∀ w b, lab w = some b → (F (run δ q0 w) ↔ b = true)

def Distinguishable (lab : List α → Option Bool) (x y : List α) : Prop :=
  ∃ z b, lab (x ++ z) = some b ∧ lab (y ++ z) = some (!b)

theorem dist_states_differ (δ : Q → α → Q) (q0 : Q) (F : Q → Prop)
    (lab : List α → Option Bool) (hD : Consistent δ q0 F lab) (x y : List α)
    (hxy : Distinguishable lab x y) : run δ q0 x ≠ run δ q0 y := by
  obtain ⟨z, b, hx, hy⟩ := hxy
  intro heq
  have h1 := hD _ _ hx
  have h2 := hD _ _ hy
  rw [run_append, heq, ← run_append] at h1
  rw [h1] at h2
  cases b <;> simp at h2

end dfa


section doublecount
variable {Q Y : Type*} [Fintype Q] [Fintype Y]

/-- Averaging (double-counting) step of Theorem P(d): if every state `q` carries a set `{y | mem q y}` of total
weight ≤ 1 (an independent set, weighed by a fractional clique), and every `y` is carried by at
least `s` states, then `|Q| ≥ s · Σ_y w y`. -/
theorem double_count (mem : Q → Y → Prop) [∀ q y, Decidable (mem q y)] (w : Y → ℝ)
    (hw0 : ∀ y, 0 ≤ w y) (hcl : ∀ q, ∑ y ∈ Finset.univ.filter (fun y => mem q y), w y ≤ 1)
    (s : ℕ) (hR : ∀ y, s ≤ (Finset.univ.filter (fun q => mem q y)).card) :
    (s : ℝ) * ∑ y, w y ≤ Fintype.card Q := by
  have h1 : (s : ℝ) * ∑ y, w y ≤ ∑ y, w y * ((Finset.univ.filter (fun q => mem q y)).card : ℝ) := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro y _
    have := hR y
    have : (s : ℝ) ≤ ((Finset.univ.filter (fun q => mem q y)).card : ℝ) := by exact_mod_cast this
    nlinarith [hw0 y]
  have h2 : ∑ y, w y * ((Finset.univ.filter (fun q => mem q y)).card : ℝ)
      = ∑ q, ∑ y ∈ Finset.univ.filter (fun y => mem q y), w y := by
    simp only [Finset.card_filter, Nat.cast_sum, Finset.mul_sum, Finset.sum_filter]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro q _; apply Finset.sum_congr rfl; intro y _
    split_ifs <;> simp
  have h3 : ∑ q, ∑ y ∈ Finset.univ.filter (fun y => mem q y), w y ≤ ∑ _q : Q, (1 : ℝ) :=
    Finset.sum_le_sum (fun q _ => hcl q)
  have h4 : ∑ _q : Q, (1 : ℝ) = Fintype.card Q := by simp
  linarith
end doublecount

end GapClosure

#print axioms GapClosure.additive_barrier
#print axioms GapClosure.additive_barrier_small
#print axioms GapClosure.frac_clique_conormal
#print axioms GapClosure.dist_states_differ
#print axioms GapClosure.double_count
