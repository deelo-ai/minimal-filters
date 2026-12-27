/-
  Machine-checked combinatorial core of Construction 3.1 / Lemmas 3.3-3.5 of
  `README.md` (track approx): the dictator-bit hypergraph of a (finite) projection game.

  * `indep_of_criterion`, `criterion_of_indep` : Lemma 3.3 (both directions; edges of size
    between 2 and r, with r ≥ 2|Σ_A| + 2).
  * `dictator_indep`, `chi_le_two` : Lemma 3.4 (a perfect strategy gives a proper 2-colouring).
  * `subcube_card` : |I| * 2^|S| ≤ 2^m when every coordinate in S is constant on I.
  * `soundness` : Lemma 3.5 in counting form (plurality decoding):
       if I is independent, ε ≤ 1, 4 ≤ ε 2^m and  Σ_e |I_{b(e)}| ≥ ε |E| 2^m  (i.e. w(I) ≥ ε),
       then some strategy wins at least  ε|E|/(2K)  edges, for every K with
       (2^s ≤ 2/ε → s ≤ K).
  * `no_heavy_indep` : Corollary 3.6 (contrapositive form).
  Games are finite here; the succinct (exponential-size) instances of the paper are finite too,
  so these statements apply to them verbatim.
-/
import Mathlib

open Finset

namespace LCHyp

attribute [local instance] Classical.propDecidable

variable {E A B LA : Type} [Fintype E] [Fintype A] [Fintype B] [Fintype LA] {m : ℕ}

/-- A finite projection game: edge `e` asks A-question `qa e`, B-question `qb e`; an A-answer
`x` is admissible iff `x ∈ acc (qa e)`, and the edge is won iff additionally
`proj e x = (B-answer)`.  B-answers are `Fin m`. -/
structure Game (E A B LA : Type) (m : ℕ) where
  qa : E → A
  qb : E → B
  proj : E → LA → Fin m
  acc : A → Finset LA

/-- Vertices of the hypergraph: a B-question and a vector `z ∈ {0,1}^{Σ_B}`. -/
abbrev Vtx (B : Type) (m : ℕ) := B × (Fin m → Bool)

namespace Game

variable (G : Game E A B LA m)

/-- `X ⊆ N(a0)`. -/
def InN (a0 : A) (X : Finset (Vtx B m)) : Prop :=
  ∀ v ∈ X, ∃ e, G.qa e = a0 ∧ G.qb e = v.1

/-- two observations at `a0` lying in `X` have different values at label `x`. -/
def Disagree (a0 : A) (X : Finset (Vtx B m)) (x : LA) : Prop :=
  ∃ e e' : E, ∃ z z' : Fin m → Bool, G.qa e = a0 ∧ G.qa e' = a0 ∧
    (G.qb e, z) ∈ X ∧ (G.qb e', z') ∈ X ∧ z (G.proj e x) ≠ z' (G.proj e' x)

/-- all observations at `a0` lying in `X` have the same value at `x`. -/
def Agree (a0 : A) (X : Finset (Vtx B m)) (x : LA) : Prop :=
  ∀ e e' : E, ∀ z z' : Fin m → Bool, G.qa e = a0 → G.qa e' = a0 →
    (G.qb e, z) ∈ X → (G.qb e', z') ∈ X → z (G.proj e x) = z' (G.proj e' x)

/-- Construction 3.1: the hyperedges (sets of size 2..r). -/
def IsEdge (r : ℕ) (X : Finset (Vtx B m)) : Prop :=
  2 ≤ X.card ∧ X.card ≤ r ∧ ∃ a0, G.InN a0 X ∧ ∀ x ∈ G.acc a0, G.Disagree a0 X x

def Indep (r : ℕ) (I : Finset (Vtx B m)) : Prop := ∀ X ⊆ I, ¬ G.IsEdge r X

/-- `I ∩ N(a0)`. -/
noncomputable def capN (a0 : A) (I : Finset (Vtx B m)) : Finset (Vtx B m) :=
  I.filter (fun v => ∃ e, G.qa e = a0 ∧ G.qb e = v.1)

lemma not_disagree_iff (a0 : A) (X : Finset (Vtx B m)) (x : LA) :
    ¬ G.Disagree a0 X x ↔ G.Agree a0 X x := by
  unfold Disagree Agree
  constructor
  · intro h e e' z z' h1 h2 h3 h4
    by_contra hne
    exact h ⟨e, e', z, z', h1, h2, h3, h4, hne⟩
  · rintro h ⟨e, e', z, z', h1, h2, h3, h4, hne⟩
    exact hne (h e e' z z' h1 h2 h3 h4)

/-- Lemma 3.3 (⇐). -/
theorem indep_of_criterion (r : ℕ) (I : Finset (Vtx B m))
    (h : ∀ a0, 2 ≤ (G.capN a0 I).card → ∃ x ∈ G.acc a0, G.Agree a0 I x) : G.Indep r I := by
  intro X hXI hX
  obtain ⟨h2, -, a0, hN, hD⟩ := hX
  have hsub : X ⊆ G.capN a0 I := by
    intro v hv
    simp only [capN, mem_filter]
    exact ⟨hXI hv, hN v hv⟩
  obtain ⟨x, hx, hag⟩ := h a0 (le_trans h2 (card_le_card hsub))
  obtain ⟨e, e', z, z', h1, h1', h3, h4, hne⟩ := hD x hx
  exact hne (hag e e' z z' h1 h1' (hXI h3) (hXI h4))

/-- Lemma 3.3 (⇒), with edges allowed up to size `r ≥ 2|Σ_A| + 2`. -/
theorem criterion_of_indep (r : ℕ) (hr : 2 * Fintype.card LA + 2 ≤ r) (I : Finset (Vtx B m))
    (hI : G.Indep r I) (a0 : A) (h2 : 2 ≤ (G.capN a0 I).card) :
    ∃ x ∈ G.acc a0, G.Agree a0 I x := by
  by_contra hcon
  push Not at hcon
  -- for every admissible x, two disagreeing observations
  have hdis : ∀ x ∈ G.acc a0, G.Disagree a0 I x := by
    intro x hx
    by_contra hnd
    exact hcon x hx ((G.not_disagree_iff a0 I x).1 hnd)
  obtain ⟨t1, ht1, t2, ht2, ht12⟩ := Finset.one_lt_card.1 h2
  have hw : ∀ x : LA, ∃ p : Vtx B m × Vtx B m, p.1 ∈ G.capN a0 I ∧ p.2 ∈ G.capN a0 I ∧
      (x ∈ G.acc a0 → ∃ e e' : E, G.qa e = a0 ∧ G.qa e' = a0 ∧ G.qb e = p.1.1 ∧ G.qb e' = p.2.1 ∧
        p.1.2 (G.proj e x) ≠ p.2.2 (G.proj e' x)) := by
    intro x
    by_cases hx : x ∈ G.acc a0
    · obtain ⟨e, e', z, z', h1, h1', h3, h4, hne⟩ := hdis x hx
      refine ⟨((G.qb e, z), (G.qb e', z')), ?_, ?_, fun _ => ⟨e, e', h1, h1', rfl, rfl, hne⟩⟩
      · simp only [capN, mem_filter]; exact ⟨h3, e, h1, rfl⟩
      · simp only [capN, mem_filter]; exact ⟨h4, e', h1', rfl⟩
    · exact ⟨(t1, t1), ht1, ht1, fun h => absurd h hx⟩
  choose f hf1 hf2 hf3 using hw
  let W : Finset (Vtx B m) :=
    ((G.acc a0).image (fun x => (f x).1) ∪ (G.acc a0).image (fun x => (f x).2)) ∪ {t1, t2}
  have hWsub : W ⊆ G.capN a0 I := by
    intro v hv
    simp only [W, mem_union, mem_image, mem_insert, mem_singleton] at hv
    rcases hv with (⟨x, -, rfl⟩ | ⟨x, -, rfl⟩) | rfl | rfl
    · exact hf1 x
    · exact hf2 x
    · exact ht1
    · exact ht2
  have hWI : W ⊆ I := fun v hv => (mem_filter.1 (hWsub hv)).1
  apply hI W hWI
  refine ⟨?_, ?_, a0, ?_, ?_⟩
  · have : ({t1, t2} : Finset (Vtx B m)) ⊆ W := subset_union_right
    have h12 : ({t1, t2} : Finset (Vtx B m)).card = 2 := card_pair ht12
    rw [← h12]; exact card_le_card this
  · calc W.card ≤ ((G.acc a0).image (fun x => (f x).1) ∪ (G.acc a0).image (fun x => (f x).2)).card
              + ({t1, t2} : Finset (Vtx B m)).card := card_union_le _ _
      _ ≤ ((G.acc a0).image (fun x => (f x).1)).card + ((G.acc a0).image (fun x => (f x).2)).card
              + 2 := by
            gcongr
            · exact card_union_le _ _
            · exact card_le_two
      _ ≤ (G.acc a0).card + (G.acc a0).card + 2 := by
            gcongr <;> exact card_image_le
      _ ≤ Fintype.card LA + Fintype.card LA + 2 := by
            gcongr <;> exact card_le_univ _
      _ ≤ r := by omega
  · intro v hv
    exact (mem_filter.1 (hWsub hv)).2
  · intro x hx
    obtain ⟨e, e', h1, h1', hb, hb', hne⟩ := hf3 x hx
    refine ⟨e, e', (f x).1.2, (f x).2.2, h1, h1', ?_, ?_, hne⟩
    · have : (G.qb e, (f x).1.2) = (f x).1 := by rw [hb]
      rw [this]
      simp only [W, mem_union, mem_image]
      exact Or.inl (Or.inl ⟨x, hx, rfl⟩)
    · have : (G.qb e', (f x).2.2) = (f x).2 := by rw [hb']
      rw [this]
      simp only [W, mem_union, mem_image]
      exact Or.inl (Or.inr ⟨x, hx, rfl⟩)

/-- Lemma 3.4: a strategy winning every edge makes each dictator colour class independent. -/
theorem dictator_indep (r : ℕ) (fA : A → LA) (fB : B → Fin m)
    (hwin : ∀ e, fA (G.qa e) ∈ G.acc (G.qa e) ∧ G.proj e (fA (G.qa e)) = fB (G.qb e))
    (β : Bool) : G.Indep r (univ.filter (fun v : Vtx B m => v.2 (fB v.1) = β)) := by
  intro X hXI hX
  obtain ⟨h2, -, a0, hN, hD⟩ := hX
  obtain ⟨v, hv⟩ : X.Nonempty := card_pos.1 (by omega)
  obtain ⟨e0, he0, -⟩ := hN v hv
  have hacc : fA a0 ∈ G.acc a0 := by rw [← he0]; exact (hwin e0).1
  obtain ⟨e, e', z, z', h1, h1', h3, h4, hne⟩ := hD (fA a0) hacc
  have c1 := (mem_filter.1 (hXI h3)).2
  have c2 := (mem_filter.1 (hXI h4)).2
  simp only at c1 c2
  apply hne
  have p1 : G.proj e (fA a0) = fB (G.qb e) := by rw [← h1]; exact (hwin e).2
  have p2 : G.proj e' (fA a0) = fB (G.qb e') := by rw [← h1']; exact (hwin e').2
  rw [p1, p2, c1, c2]

/-- Lemma 3.4, packaged: value 1 gives a proper 2-colouring (every vertex gets a colour in
`Bool`, and every colour class is independent). -/
theorem chi_le_two (r : ℕ) (fA : A → LA) (fB : B → Fin m)
    (hwin : ∀ e, fA (G.qa e) ∈ G.acc (G.qa e) ∧ G.proj e (fA (G.qa e)) = fB (G.qb e)) :
    ∃ col : Vtx B m → Bool, ∀ β : Bool, G.Indep r (univ.filter (fun v => col v = β)) :=
  ⟨fun v => v.2 (fB v.1), fun β => G.dictator_indep r fA fB hwin β⟩

/-- Subcube bound. -/
theorem subcube_card (I : Finset (Fin m → Bool)) (S : Finset (Fin m))
    (h : ∀ y ∈ S, ∀ z ∈ I, ∀ z' ∈ I, z y = z' y) : I.card * 2 ^ S.card ≤ 2 ^ m := by
  classical
  let φ : (Fin m → Bool) × Finset (Fin m) → (Fin m → Bool) :=
    fun p y => if y ∈ S then decide (y ∈ p.2) else p.1 y
  have hinj : Set.InjOn φ ↑(I ×ˢ S.powerset) := by
    rintro ⟨z, T⟩ hzT ⟨z', T'⟩ hzT' heq
    simp only [coe_product, Set.mem_prod, mem_coe, mem_powerset] at hzT hzT'
    have hpt : ∀ y, φ (z, T) y = φ (z', T') y := fun y => congrFun heq y
    have hz : z = z' := by
      funext y
      by_cases hy : y ∈ S
      · exact h y hy z hzT.1 z' hzT'.1
      · have := hpt y; simp only [φ, hy, if_false] at this; exact this
    have hT : T = T' := by
      ext y
      by_cases hy : y ∈ S
      · have := hpt y; simp only [φ, hy, if_true, decide_eq_decide] at this; exact this
      · constructor
        · intro hyT; exact absurd (hzT.2 hyT) hy
        · intro hyT; exact absurd (hzT'.2 hyT) hy
    rw [hz, hT]
  have := card_le_card_of_injOn φ (fun _ _ => mem_univ _) hinj
  rw [card_product, card_powerset, card_univ] at this
  simpa [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] using this

/-- `I_b = {z : (b,z) ∈ I}`. -/
noncomputable def blk (I : Finset (Vtx B m)) (b : B) : Finset (Fin m → Bool) :=
  univ.filter (fun z => (b, z) ∈ I)

/-- number of edges won by a strategy. -/
noncomputable def won (fA : A → LA) (fB : B → Fin m) : ℕ :=
  (univ.filter (fun e => fA (G.qa e) ∈ G.acc (G.qa e) ∧ G.proj e (fA (G.qa e)) = fB (G.qb e))).card

/-- Lemma 3.5 (soundness), counting form with plurality decoding. -/
theorem soundness [Nonempty LA] (r : ℕ) (hr : 2 * Fintype.card LA + 2 ≤ r)
    (I : Finset (Vtx B m)) (hI : G.Indep r I)
    (ε : ℝ) (hε : 0 < ε) (hε1 : ε ≤ 1) (hm : 4 ≤ ε * 2 ^ m)
    (hw : ε * Fintype.card E * 2 ^ m ≤ ∑ e : E, ((blk I (G.qb e)).card : ℝ))
    (K : ℕ) (hK : ∀ s : ℕ, (2 : ℝ) ^ s ≤ 2 / ε → s ≤ K) :
    ∃ fA : A → LA, ∃ fB : B → Fin m, ε / 2 * Fintype.card E ≤ (K : ℝ) * G.won fA fB := by
  classical
  have hm1 : 0 < m := by
    by_contra h0
    have : m = 0 := by omega
    subst this
    simp at hm; linarith
  haveI : Nonempty (Fin m) := ⟨⟨0, hm1⟩⟩
  have h2m : (0 : ℝ) < 2 ^ m := by positivity
  -- good edges / good blocks
  let good : B → Prop := fun b => ε / 2 * 2 ^ m ≤ ((blk I b).card : ℝ)
  -- the decoded A-strategy
  let fA : A → LA := fun a0 =>
    if h : ∃ x ∈ G.acc a0, G.Agree a0 I x then Classical.choose h else Classical.arbitrary LA
  have hfA : ∀ a0, 2 ≤ (G.capN a0 I).card → fA a0 ∈ G.acc a0 ∧ G.Agree a0 I (fA a0) := by
    intro a0 h2
    have h := G.criterion_of_indep r hr I hI a0 h2
    simp only [fA, dif_pos h]
    exact Classical.choose_spec h
  -- S(b)
  let S : B → Finset (Fin m) := fun b =>
    univ.filter (fun y => ∀ z ∈ blk I b, ∀ z' ∈ blk I b, z y = z' y)
  -- every good edge has |I ∩ N(a)| ≥ 2 and its decoded projection lies in S(b)
  have hgood2 : ∀ b, good b → 2 ≤ (blk I b).card := by
    intro b hb
    have : (2 : ℝ) ≤ (blk I b).card := by
      have : (2 : ℝ) ≤ ε / 2 * 2 ^ m := by linarith
      linarith [hb]
    exact_mod_cast this
  have hcap : ∀ e, good (G.qb e) → 2 ≤ (G.capN (G.qa e) I).card := by
    intro e he
    have hsub : (blk I (G.qb e)).image (fun z => (G.qb e, z)) ⊆ G.capN (G.qa e) I := by
      intro v hv
      simp only [mem_image, blk, mem_filter, mem_univ, true_and] at hv
      obtain ⟨z, hz, rfl⟩ := hv
      simp only [capN, mem_filter]
      exact ⟨hz, e, rfl, rfl⟩
    have hinj : (blk I (G.qb e)).card = ((blk I (G.qb e)).image (fun z => (G.qb e, z))).card := by
      rw [card_image_of_injective]
      intro z z' h; simpa using h
    have := card_le_card hsub
    have := hgood2 _ he
    omega
  have hinS : ∀ e, good (G.qb e) → G.proj e (fA (G.qa e)) ∈ S (G.qb e) := by
    intro e he
    have hag := (hfA _ (hcap e he)).2
    simp only [S, mem_filter, mem_univ, true_and]
    intro z hz z' hz'
    simp only [blk, mem_filter, mem_univ, true_and] at hz hz'
    exact hag e e z z' rfl rfl hz hz'
  -- |S(b)| ≤ K on good blocks
  have hSK : ∀ b, good b → (S b).card ≤ K := by
    intro b hb
    apply hK
    have hsc := subcube_card (blk I b) (S b) (by
      intro y hy z hz z' hz'
      simp only [S, mem_filter, mem_univ, true_and] at hy
      exact hy z hz z' hz')
    have hsc' : ((blk I b).card : ℝ) * 2 ^ (S b).card ≤ 2 ^ m := by exact_mod_cast hsc
    have : ε / 2 * 2 ^ m * 2 ^ (S b).card ≤ 2 ^ m := by
      calc ε / 2 * 2 ^ m * 2 ^ (S b).card ≤ ((blk I b).card : ℝ) * 2 ^ (S b).card := by
            gcongr
        _ ≤ 2 ^ m := hsc'
    rw [le_div_iff₀ hε]
    nlinarith
  -- plurality B-strategy, counting good edges per block and projection
  let cntY : B → Fin m → ℕ := fun b y =>
    (univ.filter (fun e => good (G.qb e) ∧ G.qb e = b ∧ G.proj e (fA (G.qa e)) = y)).card
  let fB : B → Fin m := fun b =>
    Classical.choose (exists_max_image (univ : Finset (Fin m)) (cntY b) univ_nonempty)
  have hfB : ∀ b y, cntY b y ≤ cntY b (fB b) := by
    intro b y
    exact (Classical.choose_spec
      (exists_max_image (univ : Finset (Fin m)) (cntY b) univ_nonempty)).2 y (mem_univ _)
  -- good edges at b
  let gb : B → Finset E := fun b => univ.filter (fun e => good (G.qb e) ∧ G.qb e = b)
  have hblock : ∀ b, (gb b).card ≤ K * cntY b (fB b) := by
    intro b
    by_cases hb : good b
    · have hfib := card_eq_sum_card_fiberwise (s := gb b) (t := S b)
          (f := fun e => G.proj e (fA (G.qa e))) (by
            intro e he
            have he' := mem_filter.1 (mem_coe.1 he)
            have := hinS e he'.2.1
            rw [he'.2.2] at this
            exact mem_coe.2 this)
      have hfib' : ∀ y ∈ S b, ((gb b).filter (fun e => G.proj e (fA (G.qa e)) = y)).card
          = cntY b y := by
        intro y _
        simp only [gb, cntY, filter_filter]
        congr 1
        ext e; simp [and_assoc]
      rw [sum_congr rfl hfib'] at hfib
      rw [hfib]
      calc ∑ y ∈ S b, cntY b y ≤ (S b).card * cntY b (fB b) := by
            have := sum_le_card_nsmul (S b) (cntY b) (cntY b (fB b)) (fun y _ => hfB b y)
            simpa using this
        _ ≤ K * cntY b (fB b) := by
            gcongr; exact hSK b hb
    · have : gb b = ∅ := by
        apply filter_eq_empty_iff.2
        intro e _ ⟨h1, h2⟩
        exact hb (h2 ▸ h1)
      rw [this]; simp
  -- total number of good edges
  let goodE : Finset E := univ.filter (fun e => good (G.qb e))
  have hgoodsum : goodE.card = ∑ b : B, (gb b).card := by
    rw [card_eq_sum_card_fiberwise (s := goodE) (t := univ) (f := G.qb) (fun _ _ => mem_univ _)]
    apply sum_congr rfl
    intro b _
    simp only [goodE, gb, filter_filter]
  -- won edges dominate the plurality counts
  let W' : Finset E := univ.filter (fun e => good (G.qb e) ∧
      G.proj e (fA (G.qa e)) = fB (G.qb e))
  have hW'sum : W'.card = ∑ b : B, cntY b (fB b) := by
    rw [card_eq_sum_card_fiberwise (s := W') (t := univ) (f := G.qb) (fun _ _ => mem_univ _)]
    apply sum_congr rfl
    intro b _
    simp only [W', cntY, filter_filter]
    congr 1
    ext e
    simp only [mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨h1, h3, h3 ▸ h2⟩
    · rintro ⟨h1, h3, h2⟩; exact ⟨⟨h1, h3 ▸ h2⟩, h3⟩
  have hW'won : W'.card ≤ G.won fA fB := by
    apply card_le_card
    intro e he
    simp only [W', mem_filter, mem_univ, true_and] at he
    simp only [mem_filter, mem_univ, true_and]
    exact ⟨(hfA _ (hcap e he.1)).1, he.2⟩
  have hgoodK : goodE.card ≤ K * G.won fA fB := by
    calc goodE.card = ∑ b : B, (gb b).card := hgoodsum
      _ ≤ ∑ b : B, K * cntY b (fB b) := sum_le_sum (fun b _ => hblock b)
      _ = K * W'.card := by rw [hW'sum, mul_sum]
      _ ≤ K * G.won fA fB := by gcongr
  -- averaging: |good| ≥ ε/2 |E|
  have hcnt_le : ∀ e, ((blk I (G.qb e)).card : ℝ) ≤ 2 ^ m := by
    intro e
    have : (blk I (G.qb e)).card ≤ 2 ^ m := by
      calc (blk I (G.qb e)).card ≤ (univ : Finset (Fin m → Bool)).card := card_le_univ _
        _ = 2 ^ m := by simp [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    exact_mod_cast this
  have havg : ε / 2 * Fintype.card E ≤ goodE.card := by
    have hsplit : ∑ e : E, ((blk I (G.qb e)).card : ℝ)
        ≤ ∑ e : E, (if good (G.qb e) then (2 : ℝ) ^ m else ε / 2 * 2 ^ m) := by
      apply sum_le_sum
      intro e _
      split_ifs with hg
      · exact hcnt_le e
      · exact le_of_lt (not_le.1 hg)
    have hite : ∑ e : E, (if good (G.qb e) then (2 : ℝ) ^ m else ε / 2 * 2 ^ m)
        ≤ (goodE.card : ℝ) * 2 ^ m + Fintype.card E * (ε / 2 * 2 ^ m) := by
      rw [sum_ite]
      simp only [sum_const, nsmul_eq_mul]
      have h1 : ((univ.filter (fun e => ¬ good (G.qb e))).card : ℝ) ≤ Fintype.card E := by
        exact_mod_cast card_le_univ _
      have h0 : (0 : ℝ) ≤ ε / 2 * 2 ^ m := by positivity
      have : ((univ.filter (fun e => good (G.qb e))).card : ℝ) = goodE.card := rfl
      rw [this]
      nlinarith
    have := le_trans hw (le_trans hsplit hite)
    -- ε|E|2^m ≤ |good| 2^m + |E| ε/2 2^m
    have : ε / 2 * Fintype.card E * 2 ^ m ≤ goodE.card * 2 ^ m := by nlinarith
    exact le_of_mul_le_mul_right this h2m
  refine ⟨fA, fB, ?_⟩
  calc ε / 2 * Fintype.card E ≤ goodE.card := havg
    _ ≤ ((K * G.won fA fB : ℕ) : ℝ) := by exact_mod_cast hgoodK
    _ = (K : ℝ) * G.won fA fB := by push_cast; ring

/-- Corollary 3.6 (contrapositive form): if no strategy wins `ε|E|/(2K)` edges, then every
independent set has weight `< ε`. -/
theorem no_heavy_indep [Nonempty LA] (r : ℕ) (hr : 2 * Fintype.card LA + 2 ≤ r)
    (ε : ℝ) (hε : 0 < ε) (hε1 : ε ≤ 1) (hm : 4 ≤ ε * 2 ^ m)
    (K : ℕ) (hK : ∀ s : ℕ, (2 : ℝ) ^ s ≤ 2 / ε → s ≤ K)
    (hval : ∀ fA fB, (K : ℝ) * G.won fA fB < ε / 2 * Fintype.card E)
    (I : Finset (Vtx B m)) (hI : G.Indep r I) :
    ∑ e : E, ((blk I (G.qb e)).card : ℝ) < ε * Fintype.card E * 2 ^ m := by
  by_contra h
  push Not at h
  obtain ⟨fA, fB, hge⟩ := G.soundness r hr I hI ε hε hε1 hm h K hK
  exact absurd hge (not_le.2 (hval fA fB))

/-- Weak LP duality used in (∗): for nonnegative weights `w` on vertices and any fractional
cover `y` by independent sets, `(∑ y) * max_I w(I) ≥ ∑_v w v`. -/
theorem weak_duality {V ι : Type} [Fintype V] (s : Finset ι) (cls : ι → Finset V)
    (y : ι → ℝ) (hy : ∀ i ∈ s, 0 ≤ y i) (w : V → ℝ) (hw : ∀ v, 0 ≤ w v)
    (hcov : ∀ v, 1 ≤ ∑ i ∈ s, if v ∈ cls i then y i else 0)
    (M : ℝ) (hM : ∀ i ∈ s, ∑ v ∈ cls i, w v ≤ M) :
    ∑ v, w v ≤ (∑ i ∈ s, y i) * M := by
  calc ∑ v, w v ≤ ∑ v, w v * ∑ i ∈ s, (if v ∈ cls i then y i else 0) := by
        apply sum_le_sum; intro v _
        have := hcov v
        nlinarith [hw v]
    _ = ∑ i ∈ s, y i * ∑ v ∈ cls i, w v := by
        simp_rw [mul_sum]
        rw [Finset.sum_comm]
        apply sum_congr rfl; intro i _
        have h1 : ∀ v, w v * (if v ∈ cls i then y i else 0) = if v ∈ cls i then y i * w v else 0 := by
          intro v; split_ifs <;> ring
        simp_rw [h1]
        rw [← sum_filter, filter_mem_eq_inter, univ_inter]
    _ ≤ ∑ i ∈ s, y i * M := by
        apply sum_le_sum; intro i hi
        exact mul_le_mul_of_nonneg_left (hM i hi) (hy i hi)
    _ = (∑ i ∈ s, y i) * M := by rw [sum_mul]

end Game

end LCHyp

-- ===== audit =====
#print axioms LCHyp.Game.indep_of_criterion
#print axioms LCHyp.Game.criterion_of_indep
#print axioms LCHyp.Game.dictator_indep
#print axioms LCHyp.Game.chi_le_two
#print axioms LCHyp.Game.subcube_card
#print axioms LCHyp.Game.soundness
#print axioms LCHyp.Game.no_heavy_indep
#print axioms LCHyp.Game.weak_duality

-- non-vacuity: a concrete 1-edge game, whose perfect strategy yields the dictator 2-colouring,
-- and the subcube bound on a concrete set.
open LCHyp in
example : ∃ col : Vtx Unit 2 → Bool, ∀ β : Bool,
    (⟨fun _ => (), fun _ => (), fun _ (x : Bool) => if x then 1 else 0, fun _ => {true}⟩ :
      Game Unit Unit Unit Bool 2).Indep 6 (Finset.univ.filter (fun v => col v = β)) :=
  Game.chi_le_two _ 6 (fun _ => true) (fun _ => 1) (by intro e; simp)
example : ({fun _ => true, fun i => decide (i = 0)} : Finset (Fin 2 → Bool)).card * 2 ^ ({0} : Finset (Fin 2)).card ≤ 2 ^ 2 :=
  LCHyp.Game.subcube_card _ _ (by decide)
