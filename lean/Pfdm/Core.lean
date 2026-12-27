import Pfdm.Table
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum

/-!
# The core theorem of the union-semantics reduction (theory paper, Appendix B.2)

For every `ℓ ≥ 1` and every predicate `acc : {0,1}^ℓ → {0,1}^ℓ → Prop`, let `S = tableSpec acc`
be the specification given by the output table (rows S1–S7, file `Pfdm/Table.lean`).
With `k = 5 · 2^ℓ + 1`:

* `core_theorem` : there is a deterministic filter with at most `k` states that output
  simulates `S` **iff** the conflict relation `E = {(u,v) | ¬ acc u v}` has a proper
  3-colouring.
* `lower_bound` : every deterministic filter that output simulates `S` has at least `k`
  states (the rigid clique, Lemma "rigid clique" of the note).
* `exists_simulator_card_eq` : on YES instances some deterministic simulator has exactly
  `k` states (the intended minimizer `F'_χ`, Lemma "completeness").
* `coloring_of_simulator` : a deterministic simulator with at most `k` states yields a proper
  3-colouring (Lemma "soundness"); `min_size` : on NO instances every deterministic simulator
  has at least `k + 1` states.
* `core_theorem_conflict` : the same statement phrased with the conflict relation `E`;
  `core_theorem_fin` : the same statement over the finite colour set `CF ℓ`.

No reflexivity assumption on `acc` is needed: if `acc u u` fails for some `u`, then both
sides of `core_theorem` are false.
-/

namespace Pfdm

variable {l : ℕ}

/-! ### Counting bit strings -/

/-- Bit strings of length `< m`. -/
abbrev BS (m : ℕ) := {p : List Bool // p.length < m}

/-- A string of length `≤ m` is either empty or `a :: p` with `|p| < m`. -/
def bsEquiv (m : ℕ) : BS (m + 1) ≃ Option (Bool × BS m) where
  toFun p := match p with
    | ⟨[], _⟩ => none
    | ⟨a :: q, h⟩ => some (a, ⟨q, by simp at h; omega⟩)
  invFun o := match o with
    | none => ⟨[], by simp⟩
    | some (a, q) => ⟨a :: q.1, by have := q.2; simp; omega⟩
  left_inv := by
    rintro ⟨_ | ⟨a, q⟩, h⟩ <;> rfl
  right_inv := by
    rintro (_ | ⟨a, q, h⟩) <;> rfl

instance instFintypeBS : (m : ℕ) → Fintype (BS m)
  | 0 => ⟨∅, fun ⟨_, h⟩ => absurd h (Nat.not_lt_zero _)⟩
  | m + 1 =>
    haveI : Fintype (BS m) := instFintypeBS m
    Fintype.ofEquiv (Option (Bool × BS m)) (bsEquiv m).symm

theorem card_BS (m : ℕ) : Fintype.card (BS m) + 1 = 2 ^ m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [Fintype.card_congr (bsEquiv m), Fintype.card_option, Fintype.card_prod,
      Fintype.card_bool, pow_succ]
    omega

/-! ### The rigid clique `K` -/

/-- Index set of the rigid clique `K = K_T ∪ K₁ ∪ K₂ ∪ K₃ ∪ K_S`; it is also the state set of
the intended minimizer `F'_χ`:
* `node p` (`|p| ≤ ℓ`) : the address-trie string `p` (state `[p]`);
* `cls c q` (`|q| ≤ ℓ - 1`) : the class-trie string `$_c q` (state `[c, q]`);
* `query a` : the string `a σ₁` (state `ô_a`);
* `sink c` : the string `$_c !` (state `ĥ_c`). -/
inductive KIdx (l : ℕ)
  | node (p : BS (l + 1))
  | cls (c : Fin 3) (q : BS l)
  | query (a : Bool)
  | sink (c : Fin 3)

/-- `KIdx ℓ ≃ BS (ℓ+1) ⊕ (Fin 3 × BS ℓ) ⊕ Bool ⊕ Fin 3`. -/
def kidxEquiv (l : ℕ) : KIdx l ≃ BS (l + 1) ⊕ (Fin 3 × BS l) ⊕ Bool ⊕ Fin 3 where
  toFun i := match i with
    | .node p => .inl p
    | .cls c q => .inr (.inl (c, q))
    | .query a => .inr (.inr (.inl a))
    | .sink c => .inr (.inr (.inr c))
  invFun x := match x with
    | .inl p => .node p
    | .inr (.inl (c, q)) => .cls c q
    | .inr (.inr (.inl a)) => .query a
    | .inr (.inr (.inr c)) => .sink c
  left_inv := by rintro (_ | _ | _ | _) <;> rfl
  right_inv := by rintro (_ | ⟨_, _⟩ | _ | _) <;> rfl

instance : Fintype (KIdx l) := Fintype.ofEquiv _ (kidxEquiv l).symm

/-- `|K| = (2^{ℓ+1} - 1) + 3 (2^ℓ - 1) + 5 = 5 · 2^ℓ + 1`. -/
theorem card_KIdx : Fintype.card (KIdx l) = 5 * 2 ^ l + 1 := by
  rw [Fintype.card_congr (kidxEquiv l)]
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
  have h1 := card_BS (l + 1)
  have h2 := card_BS l
  rw [pow_succ] at h1
  omega

/-- The strings of the rigid clique: `K_T = {0,1}^{≤ℓ}`, `K_c = {$_c q : |q| ≤ ℓ-1}`,
`K_S = {0σ₁, 1σ₁, $₁!, $₂!, $₃!}`. -/
def kstr (hl : 0 < l) : KIdx l → List (Obs l)
  | .node p => bits p.1
  | .cls c q => Obs.dollar c :: bits q.1
  | .query a => bits [a] ++ [Obs.sigma ⟨0, hl⟩]
  | .sink c => Obs.dollar c :: (bits [] ++ [Obs.bang])

/-- The colour of the (singleton) output of `kstr i`. -/
def kcol : KIdx l → Color
  | .node p => .d p.1.length
  | .cls _ q => .e q.1.length
  | .query a => .b a
  | .sink c => .eta c

theorem kstr_row (hl : 0 < l) (acc : Addr l → Addr l → Prop) (i : KIdx l) :
    Row acc (kstr hl i) {kcol i} := by
  cases i with
  | node p => exact Row.s1 p.1 (by have := p.2; omega)
  | cls c q => exact Row.s3 c q.1 q.2
  | query a => exact Row.s2 [a] (by simp; omega) ⟨0, hl⟩ (by simp)
  | sink c => exact Row.s5 c [] hl

theorem incompat_of_rows {acc : Addr l → Addr l → Prop} {s t w : List (Obs l)}
    {O₁ O₂ : Set Color} (h₁ : Row acc (s ++ w) O₁) (h₂ : Row acc (t ++ w) O₂)
    (hd : O₁ ∩ O₂ = ∅) : (tableSpec acc).Incompatible s t :=
  ⟨w, mem_tableSpec_L h₁, mem_tableSpec_L h₂, by
    rw [tableSpec_out_eq h₁, tableSpec_out_eq h₂]; exact hd⟩

theorem singleton_inter_singleton_eq_empty {α : Type*} {a b : α} (h : a ≠ b) :
    ({a} : Set α) ∩ {b} = ∅ := by
  ext x
  simp only [Set.mem_inter_iff, Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false,
    not_and]
  rintro rfl
  exact h

theorem exists_ne_getElem {p p' : List Bool} (hlen : p.length = p'.length) (hne : p ≠ p') :
    ∃ i, ∃ h : i < p.length, p[i] ≠ p'[i]'(hlen ▸ h) := by
  by_contra H
  push Not at H
  exact hne (List.ext_getElem hlen fun i h1 _ => H i h1)

/-- **Rigid clique.** The members of `K` are pairwise incompatible. -/
theorem kstr_incompatible (hl : 0 < l) (acc : Addr l → Addr l → Prop) {i j : KIdx l}
    (hij : i ≠ j) : (tableSpec acc).Incompatible (kstr hl i) (kstr hl j) := by
  by_cases hc : kcol i = kcol j
  · cases i with
    | node p =>
      cases j with
      | node p' =>
        simp only [kcol, Color.d.injEq] at hc
        have hne : p.1 ≠ p'.1 := fun h => hij (congrArg KIdx.node (Subtype.ext h))
        obtain ⟨idx, hidx, hdiff⟩ := exists_ne_getElem hc hne
        have hidx' : idx < l := by have := p.2; omega
        refine incompat_of_rows (w := [Obs.sigma ⟨idx, hidx'⟩])
          (Row.s2 p.1 (by have := p.2; omega) ⟨idx, hidx'⟩ hidx)
          (Row.s2 p'.1 (by have := p'.2; omega) ⟨idx, hidx'⟩ (hc ▸ hidx)) ?_
        apply singleton_inter_singleton_eq_empty
        simpa using hdiff
      | cls _ _ => simp [kcol] at hc
      | query _ => simp [kcol] at hc
      | sink _ => simp [kcol] at hc
    | cls c q =>
      cases j with
      | node _ => simp [kcol] at hc
      | cls c' q' =>
        simp only [kcol, Color.e.injEq] at hc
        by_cases hcc : c = c'
        · subst hcc
          have hne : q.1 ≠ q'.1 := fun h => hij (by rw [Subtype.ext h])
          obtain ⟨idx, hidx, hdiff⟩ := exists_ne_getElem hc hne
          have hidx' : idx < l := by have := q.2; omega
          refine incompat_of_rows (w := [Obs.sigma ⟨idx, hidx'⟩])
            (Row.s4 c q.1 q.2 ⟨idx, hidx'⟩ hidx) (Row.s4 c q'.1 q'.2 ⟨idx, hidx'⟩ (hc ▸ hidx)) ?_
          apply singleton_inter_singleton_eq_empty
          simpa using hdiff
        · refine incompat_of_rows (w := [Obs.bang]) (Row.s5 c q.1 q.2) (Row.s5 c' q'.1 q'.2) ?_
          apply singleton_inter_singleton_eq_empty
          simpa using hcc
      | query _ => simp [kcol] at hc
      | sink _ => simp [kcol] at hc
    | query a =>
      cases j with
      | query a' =>
        simp only [kcol, Color.b.injEq] at hc
        exact absurd (congrArg KIdx.query hc) hij
      | _ => simp [kcol] at hc
    | sink c =>
      cases j with
      | sink c' =>
        simp only [kcol, Color.eta.injEq] at hc
        exact absurd (congrArg KIdx.sink hc) hij
      | _ => simp [kcol] at hc
  · refine incompat_of_rows (w := []) (by simpa using kstr_row hl acc i)
      (by simpa using kstr_row hl acc j) ?_
    exact singleton_inter_singleton_eq_empty hc

theorem kstr_mem (hl : 0 < l) (acc : Addr l → Addr l → Prop) (i : KIdx l) :
    kstr hl i ∈ (tableSpec acc).L :=
  mem_tableSpec_L (kstr_row hl acc i)

/-! ### Lower bound and soundness -/

/-- **Lower bound.** Every deterministic filter (with arbitrary, possibly multi-output, vertices
and partial transitions) that output simulates the table has at least `5 · 2^ℓ + 1` states. -/
theorem lower_bound (hl : 0 < l) (acc : Addr l → Addr l → Prop) {V' : Type*} [Fintype V']
    {F' : Filter V' (Obs l) Color} (hdet : F'.IsDeterministic)
    (hsim : F'.Simulates (tableSpec acc)) : 5 * 2 ^ l + 1 ≤ Fintype.card V' := by
  rw [← card_KIdx]
  exact Filter.card_le_of_fooling hdet hsim (kstr hl) (kstr_mem hl acc)
    (fun _ _ h => kstr_incompatible hl acc h)

/-- **Soundness.** A deterministic simulator with at most `5 · 2^ℓ + 1` states yields a proper
3-colouring of the conflict relation `{(u, v) | ¬ acc u v}`. -/
theorem coloring_of_simulator (hl : 0 < l) (acc : Addr l → Addr l → Prop) {V' : Type*}
    [Fintype V'] {F' : Filter V' (Obs l) Color} (hdet : F'.IsDeterministic)
    (hsim : F'.Simulates (tableSpec acc)) (hcard : Fintype.card V' ≤ 5 * 2 ^ l + 1) :
    ∃ χ : Addr l → Fin 3, ∀ u v, ¬ acc u v → χ u ≠ χ v := by
  have key : ∀ u : Addr l, ∃ c : Fin 3,
      F'.reach (bits u.1 ++ [Obs.hash]) = F'.reach [Obs.dollar c] := by
    intro u
    have hrow : Row acc (bits u.1 ++ [Obs.hash]) {Color.e 0} := Row.s6 u [] hl
    have hmem := mem_tableSpec_L hrow
    obtain ⟨i, hi⟩ := Filter.exists_reach_eq_of_fooling hdet hsim (kstr hl) (kstr_mem hl acc)
      (fun _ _ h => kstr_incompatible hl acc h) (by rw [card_KIdx]; exact hcard) _ hmem
    obtain ⟨o, ho⟩ := Filter.out_nonempty_of_mem_L (hsim.1 hmem)
    have ho1 : o ∈ ({Color.e 0} : Set Color) := by
      rw [← tableSpec_out_eq hrow]
      exact hsim.2 _ hmem ho
    have ho2 : o ∈ ({kcol i} : Set Color) := by
      rw [← tableSpec_out_eq (kstr_row hl acc i)]
      apply hsim.2 _ (kstr_mem hl acc i)
      obtain ⟨v, hv, hov⟩ := ho
      exact ⟨v, hi ▸ hv, hov⟩
    rw [Set.mem_singleton_iff] at ho1 ho2
    rw [ho1] at ho2
    cases i with
    | node p => simp [kcol] at ho2
    | cls c q =>
      simp only [kcol, Color.e.injEq] at ho2
      refine ⟨c, ?_⟩
      rw [hi]
      have : q.1 = [] := List.eq_nil_of_length_eq_zero ho2.symm
      simp [kstr, this]
    | query a => simp [kcol] at ho2
    | sink c => simp [kcol] at ho2
  choose χ hχ using key
  refine ⟨χ, fun u v huv hc => ?_⟩
  have hinc : (tableSpec acc).Incompatible (bits u.1 ++ [Obs.hash]) (bits v.1 ++ [Obs.hash]) := by
    refine incompat_of_rows (w := bits v.1) (by simpa using Row.s7 (acc := acc) u v)
      (by simpa using Row.s7 (acc := acc) v v) ?_
    ext o
    simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false]
    rintro ⟨h1, h2⟩
    simp only [Set.mem_ofPred_eq] at h1 h2
    rcases h1 with ⟨rfl, h⟩ | ⟨rfl, -⟩
    · exact huv h
    · simp at h2
  apply hsim.reach_ne hinc
  rw [hχ u, hχ v, hc]

/-! ### Completeness: the intended minimizer `F'_χ` -/

/-- The transition function of the intended minimizer `F'_χ`:
`[p] →a [pa]`, `[p] →σ_i ô_{p_i}`, `[ε] →$_c [c, ε]`, `[u] →# [χ(u), ε]`,
`[c, q] →a [c, qa]` (for `|qa| ≤ ℓ - 1`), `[c, q] →a ô_{[χ(qa) = c]}` (for `|qa| = ℓ`),
`[c, q] →σ_i ô_{q_i}` and `[c, q] →! ĥ_c`. -/
def chiδ (hl : 0 < l) (χ : Addr l → Fin 3) : KIdx l → Obs l → Option (KIdx l)
  | .node p, .bit a =>
    if h : p.1.length < l then some (.node ⟨p.1 ++ [a], by simp; omega⟩) else none
  | .node p, .sigma i => if h : i.val < p.1.length then some (.query p.1[i.val]) else none
  | .node p, .dollar c => if p.1 = [] then some (.cls c ⟨[], hl⟩) else none
  | .node p, .hash =>
    if h : p.1.length = l then some (.cls (χ ⟨p.1, h⟩) ⟨[], hl⟩) else none
  | .node _, .bang => none
  | .cls c q, .bit a =>
    if h : q.1.length + 1 < l then some (.cls c ⟨q.1 ++ [a], by simp; omega⟩)
    else some (.query (decide (χ ⟨q.1 ++ [a], by have := q.2; simp; omega⟩ = c)))
  | .cls _ q, .sigma i => if h : i.val < q.1.length then some (.query q.1[i.val]) else none
  | .cls c _, .bang => some (.sink c)
  | .cls _ _, .hash => none
  | .cls _ _, .dollar _ => none
  | .query _, _ => none
  | .sink _, _ => none

/-- The intended minimizer `F'_χ`; its state `i` has the single output `kcol i`. -/
def Fchi (hl : 0 < l) (χ : Addr l → Fin 3) : DetFilter (KIdx l) (Obs l) Color where
  init := .node ⟨[], by simp⟩
  δ := chiδ hl χ
  c i := {kcol i}
  c_nonempty _ := Set.singleton_nonempty _

section Fchi

variable (hl : 0 < l) (χ : Addr l → Fin 3)

@[simp] theorem Fchi_δ : (Fchi hl χ).δ = chiδ hl χ := rfl

@[simp] theorem Fchi_c (i : KIdx l) : (Fchi hl χ).c i = {kcol i} := rfl

@[simp] theorem Fchi_init : (Fchi hl χ).init = .node ⟨[], by simp⟩ := rfl

theorem run_node (p q : List Bool) (hp : p.length < l + 1) (hpq : (p ++ q).length < l + 1) :
    (Fchi hl χ).run (.node ⟨p, hp⟩) (bits q) = some (.node ⟨p ++ q, hpq⟩) := by
  induction q generalizing p with
  | nil => simp
  | cons a q ih =>
    have h' : p.length < l := by simp at hpq; omega
    simp only [bits_cons, DetFilter.run_cons, Fchi_δ, chiδ, h', dite_true, Option.bind_some]
    rw [ih (p ++ [a]) _ (by simpa using hpq)]
    simp

theorem run_cls (c : Fin 3) (p q : List Bool) (hp : p.length < l) (hpq : (p ++ q).length < l) :
    (Fchi hl χ).run (.cls c ⟨p, hp⟩) (bits q) = some (.cls c ⟨p ++ q, hpq⟩) := by
  induction q generalizing p with
  | nil => simp
  | cons a q ih =>
    have h' : p.length + 1 < l := by simp at hpq; omega
    simp only [bits_cons, DetFilter.run_cons, Fchi_δ, chiδ, h', dite_true, Option.bind_some]
    rw [ih (p ++ [a]) _ (by simpa using hpq)]
    simp

theorem run_bits (p : List Bool) (hp : p.length ≤ l) :
    (Fchi hl χ).run (Fchi hl χ).init (bits p) = some (.node ⟨p, by omega⟩) := by
  simpa using run_node hl χ [] p (by simp) (by simp; omega)

theorem run_dollar_bits (c : Fin 3) (q : List Bool) (hq : q.length < l) :
    (Fchi hl χ).run (Fchi hl χ).init (Obs.dollar c :: bits q) = some (.cls c ⟨q, hq⟩) := by
  simp only [Fchi_init, DetFilter.run_cons, Fchi_δ, chiδ, ↓reduceIte, Option.bind_some]
  simpa using run_cls hl χ c [] q hl (by simpa using hq)

theorem run_hash (u : Addr l) :
    (Fchi hl χ).run (Fchi hl χ).init (bits u.1 ++ [Obs.hash]) =
      some (.cls (χ u) ⟨[], hl⟩) := by
  rw [DetFilter.run_append, run_bits hl χ u.1 (le_of_eq u.2)]
  simp [chiδ, u.2]

/-- `F'_χ` output simulates the table whenever `χ` is a proper colouring. -/
theorem Fchi_simulates (acc : Addr l → Addr l → Prop) (hχ : ∀ u v, ¬ acc u v → χ u ≠ χ v) :
    (Fchi hl χ).toFilter.Simulates (tableSpec acc) := by
  rw [DetFilter.toFilter_simulates_iff]
  rintro s ⟨O, hO⟩
  rw [tableSpec_out_eq hO]
  cases hO with
  | s1 p hp =>
    exact ⟨_, run_bits hl χ p hp, by simp [kcol]⟩
  | s2 p hp i hi =>
    refine ⟨.query p[i.val], ?_, by simp [kcol]⟩
    rw [DetFilter.run_append, run_bits hl χ p hp]
    simp [chiδ, hi]
  | s3 c q hq =>
    exact ⟨_, run_dollar_bits hl χ c q hq, by simp [kcol]⟩
  | s4 c q hq i hi =>
    refine ⟨.query q[i.val], ?_, by simp [kcol]⟩
    rw [← List.cons_append, DetFilter.run_append, run_dollar_bits hl χ c q hq]
    simp [chiδ, hi]
  | s5 c q hq =>
    refine ⟨.sink c, ?_, by simp [kcol]⟩
    rw [← List.cons_append, DetFilter.run_append, run_dollar_bits hl χ c q hq]
    simp [chiδ]
  | s6 u q hq =>
    refine ⟨.cls (χ u) ⟨q, hq⟩, ?_, by simp [kcol]⟩
    rw [← List.singleton_append, ← List.append_assoc, DetFilter.run_append, run_hash hl χ u]
    simpa using run_cls hl χ (χ u) [] q hl (by simpa using hq)
  | s7 u x =>
    obtain ⟨x, hx⟩ := x
    have hx0 : x ≠ [] := by
      rintro rfl
      simp at hx
      omega
    obtain ⟨x', a, rfl⟩ : ∃ x' a, x = x' ++ [a] :=
      ⟨x.dropLast, x.getLast hx0, (List.dropLast_append_getLast hx0).symm⟩
    have hx' : x'.length + 1 = l := by simpa using hx
    refine ⟨.query (decide (χ ⟨x' ++ [a], hx⟩ = χ u)), ?_, ?_⟩
    · rw [← List.singleton_append, ← List.append_assoc, DetFilter.run_append, run_hash hl χ u,
        Option.bind_some, bits_append, DetFilter.run_append,
        run_cls hl χ (χ u) [] x' hl (by simp; omega)]
      simp [chiδ, show ¬ (x'.length + 1 < l) by omega]
    · intro o ho
      simp only [Fchi_c, kcol, Set.mem_singleton_iff] at ho
      subst ho
      by_cases h : χ ⟨x' ++ [a], hx⟩ = χ u
      · simp only [h, decide_true, Set.mem_ofPred_eq, true_and]
        left
        by_contra hacc
        exact hχ u _ hacc h.symm
      · simp only [h, decide_false, Set.mem_ofPred_eq]
        right
        refine ⟨trivial, ?_⟩
        rintro rfl
        exact h rfl

end Fchi

/-- **Completeness.** If the conflict relation has a proper 3-colouring, some deterministic
filter with exactly `5 · 2^ℓ + 1` states output simulates the table. -/
theorem exists_simulator_card_eq (hl : 0 < l) (acc : Addr l → Addr l → Prop)
    (χ : Addr l → Fin 3) (hχ : ∀ u v, ¬ acc u v → χ u ≠ χ v) :
    ∃ (V' : Type) (_ : Fintype V') (F' : Filter V' (Obs l) Color),
      F'.IsDeterministic ∧ Fintype.card V' = 5 * 2 ^ l + 1 ∧ F'.Simulates (tableSpec acc) :=
  ⟨KIdx l, inferInstance, (Fchi hl χ).toFilter, DetFilter.toFilter_isDeterministic _, card_KIdx,
    Fchi_simulates hl χ acc hχ⟩

/-- **Core theorem (Theorem "reduction" of the note, at the level of the output table).**
For every `ℓ ≥ 1` and every `acc`, the table specification has a deterministic output
simulator with at most `k = 5 · 2^ℓ + 1` states iff the conflict relation
`E = {(u, v) | ¬ acc u v}` on `{0,1}^ℓ` has a proper 3-colouring. -/
theorem core_theorem (hl : 0 < l) (acc : Addr l → Addr l → Prop) :
    PFDMDec (tableSpec acc) (5 * 2 ^ l + 1) ↔
      ∃ χ : Addr l → Fin 3, ∀ u v, ¬ acc u v → χ u ≠ χ v := by
  constructor
  · rintro ⟨V', _, F', hdet, hcard, hsim⟩
    exact coloring_of_simulator hl acc hdet hsim hcard
  · rintro ⟨χ, hχ⟩
    obtain ⟨V', hV', F', hdet, hcard, hsim⟩ := exists_simulator_card_eq hl acc χ hχ
    exact ⟨V', hV', F', hdet, le_of_eq hcard, hsim⟩

/-- The core theorem phrased with a conflict relation `E` (the table uses `acc u x := ¬ E u x`,
i.e. `u # x ∈ L(𝒩)` iff `(u, x) ∉ E`). -/
theorem core_theorem_conflict (hl : 0 < l) (E : Addr l → Addr l → Prop) :
    PFDMDec (tableSpec fun u x => ¬ E u x) (5 * 2 ^ l + 1) ↔
      ∃ χ : Addr l → Fin 3, ∀ u v, E u v → χ u ≠ χ v := by
  rw [core_theorem hl]
  simp only [not_not]

/-- **Exact minimum.** Every deterministic simulator has at least `k = 5 · 2^ℓ + 1` states; on
YES instances (proper 3-colouring exists) the minimum is exactly `k`, on NO instances every
deterministic simulator has at least `k + 1` states. -/
theorem min_size (hl : 0 < l) (acc : Addr l → Addr l → Prop) {V' : Type*} [Fintype V']
    {F' : Filter V' (Obs l) Color} (hdet : F'.IsDeterministic)
    (hsim : F'.Simulates (tableSpec acc)) :
    5 * 2 ^ l + 1 ≤ Fintype.card V' ∧
      ((¬ ∃ χ : Addr l → Fin 3, ∀ u v, ¬ acc u v → χ u ≠ χ v) →
        5 * 2 ^ l + 1 + 1 ≤ Fintype.card V') := by
  refine ⟨lower_bound hl acc hdet hsim, fun hno => ?_⟩
  by_contra hlt
  exact hno (coloring_of_simulator hl acc hdet hsim (by omega))

/-- **Core theorem with the finite colour set.** The same statement as `core_theorem`, for the
table specification over the `2ℓ + 6` colours `CF ℓ` of the Construction. -/
theorem core_theorem_fin (hl : 0 < l) (acc : Addr l → Addr l → Prop) :
    PFDMDec ((tableSpec acc).comap (CF.toColor (l := l))) (5 * 2 ^ l + 1) ↔
      ∃ χ : Addr l → Fin 3, ∀ u v, ¬ acc u v → χ u ≠ χ v := by
  rw [pfdmDec_comap_iff _ _ (tableSpec_out_range acc)]
  exact core_theorem hl acc

end Pfdm
