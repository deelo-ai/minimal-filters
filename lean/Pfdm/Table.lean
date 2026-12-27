import Pfdm.Filter
import Mathlib.Tactic.DeriveFintype
import Mathlib.Data.Fintype.Sum

/-!
# The output table of the main reduction (rows S1–S7)

This file defines, for a fixed address length `ℓ` and an arbitrary predicate
`acc : {0,1}^ℓ → {0,1}^ℓ → Prop` (which plays the role of `u # x ∈ L(𝒩)`),
the specification given by the output table of the theory paper (`papers/theory.pdf`, Lemma B.7;
rows S1–S7 of the earlier report `pfdm.tex`, not included):

| row | strings          | range                        | output                                   |
|-----|------------------|------------------------------|------------------------------------------|
| S1  | `p`              | `|p| ≤ ℓ`                    | `{d_{|p|}}`                              |
| S2  | `p σ_i`          | `1 ≤ i ≤ |p| ≤ ℓ`            | `{b_{p_i}}`                              |
| S3  | `$_c q`          | `|q| ≤ ℓ-1`                  | `{e_{|q|}}`                              |
| S4  | `$_c q σ_i`      | `1 ≤ i ≤ |q| ≤ ℓ-1`          | `{b_{q_i}}`                              |
| S5  | `$_c q !`        | `|q| ≤ ℓ-1`                  | `{η_c}`                                  |
| S6  | `u # q`          | `|u| = ℓ`, `|q| ≤ ℓ-1`       | `{e_{|q|}}`                              |
| S7  | `u # x`          | `|u| = |x| = ℓ`              | `{b₁ : u#x ∈ L(𝒩)} ∪ {b₀ : x ≠ u}`       |

The rows are given by the inductive predicate `Row`, and `tableSpec acc` is the
specification whose language is the union of the rows and whose output on a string is the
output listed in its row.  A deterministic *parser* (`parse`) is used to prove that a string determines its row's output
(`Row.unique`, `tableSpec_out_eq`), that the rows are pairwise disjoint as sets of strings
(`rowSet_disjoint`), and that the language is prefix-closed (`row_prefix`).

Conventions: positions are 0-based in Lean.  `Obs.sigma i` (with `i : Fin ℓ`) is the paper's
`σ_{i+1}` and `p[i]` is the paper's `p_{i+1}`; `Obs.dollar c` and `Color.eta c`
(with `c : Fin 3`) are the paper's `$_{c+1}` and `η_{c+1}`.

Observations and colours: `Obs ℓ` is the paper's observation set
`Y = {0, 1, #, !, $_1, $_2, $_3, σ_1, …, σ_ℓ}` (`Obs.card : |Y| = ℓ + 7`). For convenience the
table is stated over the colour type `Color`, whose indices `d_j, e_j` range over all of `ℕ`;
the paper's colour set `C = {d_0, …, d_ℓ, e_0, …, e_{ℓ-1}, b₀, b₁, η₁, η₂, η₃}` is `CF ℓ`
(`CF.card : |C| = 2ℓ + 6`), embedded by `CF.toColor`. All outputs of the table lie in `C`
(`tableSpec_out_range`), so by `pfdmDec_comap_iff` the choice of colour type does not change
the answer to PFDM-DEC (`core_theorem_fin`, `main_reduction`).
-/

namespace Pfdm

/-- The observation alphabet `Y = {0, 1, #, !, $₁, $₂, $₃, σ₁, …, σ_ℓ}` of the reduction
(`|Y| = ℓ + 7`). -/
inductive Obs (l : ℕ) where
  | bit (a : Bool)
  | hash
  | bang
  | dollar (c : Fin 3)
  | sigma (i : Fin l)
  deriving DecidableEq, Fintype

/-- The colours (outputs) `d_j`, `e_j`, `b₀, b₁`, `η_c` of the reduction. -/
inductive Color where
  | d (j : ℕ)
  | e (j : ℕ)
  | b (a : Bool)
  | eta (c : Fin 3)
  deriving DecidableEq

/-- The finite colour set `{d_0, …, d_ℓ, e_0, …, e_{ℓ-1}, b₀, b₁, η₁, η₂, η₃}` of the
Construction (`2ℓ + 6` colours), embedded into `Color` by `CF.toColor`. -/
inductive CF (l : ℕ) where
  | d (j : Fin (l + 1))
  | e (j : Fin l)
  | b (a : Bool)
  | eta (c : Fin 3)
  deriving DecidableEq, Fintype

namespace CF

variable {l : ℕ}

/-- The embedding of the finite colour set into `Color`. -/
def toColor : CF l → Color
  | .d j => .d j.val
  | .e j => .e j.val
  | .b a => .b a
  | .eta c => .eta c

theorem toColor_injective : Function.Injective (toColor (l := l)) := by
  intro x y h
  cases x <;> cases y <;> simp only [toColor, Color.d.injEq, Color.e.injEq, Color.b.injEq,
    Color.eta.injEq, reduceCtorEq] at h
  · exact congrArg CF.d (Fin.ext h)
  · exact congrArg CF.e (Fin.ext h)
  · exact congrArg CF.b h
  · exact congrArg CF.eta h

instance : Nonempty (CF l) := ⟨.b false⟩

/-- `CF l ≃ Fin (ℓ+1) ⊕ Fin ℓ ⊕ Bool ⊕ Fin 3`. -/
def equivSum : CF l ≃ Fin (l + 1) ⊕ Fin l ⊕ Bool ⊕ Fin 3 where
  toFun
    | .d j => .inl j
    | .e j => .inr (.inl j)
    | .b a => .inr (.inr (.inl a))
    | .eta c => .inr (.inr (.inr c))
  invFun
    | .inl j => .d j
    | .inr (.inl j) => .e j
    | .inr (.inr (.inl a)) => .b a
    | .inr (.inr (.inr c)) => .eta c
  left_inv x := by cases x <;> rfl
  right_inv x := by rcases x with j | j | a | c <;> rfl

/-- The Construction uses `2ℓ + 6` colours. -/
theorem card : Fintype.card (CF l) = 2 * l + 6 := by
  rw [Fintype.card_congr equivSum]
  simp only [Fintype.card_sum, Fintype.card_fin, Fintype.card_bool]
  omega

end CF

/-- Addresses: bit strings of length `ℓ`, i.e. `{0,1}^ℓ`. -/
abbrev Addr (l : ℕ) := {u : List Bool // u.length = l}

/-- `Obs ℓ ≃ Bool ⊕ Unit ⊕ Unit ⊕ Fin 3 ⊕ Fin ℓ`. -/
def Obs.equivSum {l : ℕ} : Obs l ≃ Bool ⊕ Unit ⊕ Unit ⊕ Fin 3 ⊕ Fin l where
  toFun
    | .bit a => .inl a
    | .hash => .inr (.inl ())
    | .bang => .inr (.inr (.inl ()))
    | .dollar c => .inr (.inr (.inr (.inl c)))
    | .sigma i => .inr (.inr (.inr (.inr i)))
  invFun
    | .inl a => .bit a
    | .inr (.inl ()) => .hash
    | .inr (.inr (.inl ())) => .bang
    | .inr (.inr (.inr (.inl c))) => .dollar c
    | .inr (.inr (.inr (.inr i))) => .sigma i
  left_inv x := by cases x <;> rfl
  right_inv x := by rcases x with a | ⟨⟩ | ⟨⟩ | c | i <;> rfl

/-- The Construction uses `ℓ + 7` observations. -/
theorem Obs.card {l : ℕ} : Fintype.card (Obs l) = l + 7 := by
  rw [Fintype.card_congr Obs.equivSum]
  simp only [Fintype.card_sum, Fintype.card_fin, Fintype.card_bool, Fintype.card_unit]
  omega

/-- A bit string read as a string of observations. -/
def bits {l : ℕ} (p : List Bool) : List (Obs l) := p.map Obs.bit

variable {l : ℕ}

@[simp] theorem bits_nil : (bits [] : List (Obs l)) = [] := rfl

@[simp] theorem bits_cons (a : Bool) (p : List Bool) :
    (bits (a :: p) : List (Obs l)) = Obs.bit a :: bits p := rfl

@[simp] theorem bits_append (p q : List Bool) :
    (bits (p ++ q) : List (Obs l)) = bits p ++ bits q := List.map_append

@[simp] theorem length_bits (p : List Bool) : (bits p : List (Obs l)).length = p.length :=
  List.length_map _

/-- The output table: `Row acc s O` holds iff the string `s` lies in one of the rows S1–S7
and `O` is the output listed in that row.  Here `acc u x` stands for `u # x ∈ L(𝒩)`. -/
inductive Row (acc : Addr l → Addr l → Prop) : List (Obs l) → Set Color → Prop
  /-- S1: `p` with `|p| ≤ ℓ` has output `{d_{|p|}}`. -/
  | s1 (p : List Bool) (hp : p.length ≤ l) : Row acc (bits p) {Color.d p.length}
  /-- S2: `p σ_i` with `i ≤ |p| ≤ ℓ` has output `{b_{p_i}}`. -/
  | s2 (p : List Bool) (hp : p.length ≤ l) (i : Fin l) (hi : i.val < p.length) :
      Row acc (bits p ++ [Obs.sigma i]) {Color.b p[i.val]}
  /-- S3: `$_c q` with `|q| ≤ ℓ - 1` has output `{e_{|q|}}`. -/
  | s3 (c : Fin 3) (q : List Bool) (hq : q.length < l) :
      Row acc (Obs.dollar c :: bits q) {Color.e q.length}
  /-- S4: `$_c q σ_i` with `i ≤ |q| ≤ ℓ - 1` has output `{b_{q_i}}`. -/
  | s4 (c : Fin 3) (q : List Bool) (hq : q.length < l) (i : Fin l) (hi : i.val < q.length) :
      Row acc (Obs.dollar c :: (bits q ++ [Obs.sigma i])) {Color.b q[i.val]}
  /-- S5: `$_c q !` with `|q| ≤ ℓ - 1` has output `{η_c}`. -/
  | s5 (c : Fin 3) (q : List Bool) (hq : q.length < l) :
      Row acc (Obs.dollar c :: (bits q ++ [Obs.bang])) {Color.eta c}
  /-- S6: `u # q` with `|u| = ℓ`, `|q| ≤ ℓ - 1` has output `{e_{|q|}}`. -/
  | s6 (u : Addr l) (q : List Bool) (hq : q.length < l) :
      Row acc (bits u.1 ++ Obs.hash :: bits q) {Color.e q.length}
  /-- S7: `u # x` with `|u| = |x| = ℓ` has output `{b₁ : u # x ∈ L(𝒩)} ∪ {b₀ : x ≠ u}`. -/
  | s7 (u x : Addr l) :
      Row acc (bits u.1 ++ Obs.hash :: bits x.1)
        {o | (o = Color.b true ∧ acc u x) ∨ (o = Color.b false ∧ x ≠ u)}

/-! ### A deterministic parser for the table -/

/-- States of a deterministic parser of the table language. -/
inductive PSt (l : ℕ)
  | addr (p : List Bool)
  | query (a : Bool)
  | cls (c : Fin 3) (q : List Bool)
  | sink (c : Fin 3)
  | post (u : Addr l) (q : List Bool)
  | dead

/-- One parser step. -/
def pstep : PSt l → Obs l → PSt l
  | .addr p, .bit a => if p.length < l then .addr (p ++ [a]) else .dead
  | .addr p, .sigma i => if h : i.val < p.length then .query p[i.val] else .dead
  | .addr p, .dollar c => if p = [] ∧ 0 < l then .cls c [] else .dead
  | .addr p, .hash => if h : p.length = l then .post ⟨p, h⟩ [] else .dead
  | .addr _, .bang => .dead
  | .query _, _ => .dead
  | .cls c q, .bit a => if q.length + 1 < l then .cls c (q ++ [a]) else .dead
  | .cls _ q, .sigma i => if h : i.val < q.length then .query q[i.val] else .dead
  | .cls c _, .bang => .sink c
  | .cls _ _, .hash => .dead
  | .cls _ _, .dollar _ => .dead
  | .sink _, _ => .dead
  | .post u q, .bit a => if q.length < l then .post u (q ++ [a]) else .dead
  | .post _ _, .sigma _ => .dead
  | .post _ _, .hash => .dead
  | .post _ _, .bang => .dead
  | .post _ _, .dollar _ => .dead
  | .dead, _ => .dead

/-- The output of a parser state (`none` = not in the language). -/
def pout (acc : Addr l → Addr l → Prop) : PSt l → Option (Set Color)
  | .addr p => some {Color.d p.length}
  | .query a => some {Color.b a}
  | .cls _ q => some {Color.e q.length}
  | .sink c => some {Color.eta c}
  | .post u q =>
    if h : q.length = l then
      some {o | (o = Color.b true ∧ acc u ⟨q, h⟩) ∨ (o = Color.b false ∧ (⟨q, h⟩ : Addr l) ≠ u)}
    else some {Color.e q.length}
  | .dead => none

/-- Run the parser on a string. -/
def parse (s : List (Obs l)) : PSt l := s.foldl pstep (.addr [])

theorem parse_append (s t : List (Obs l)) : parse (s ++ t) = t.foldl pstep (parse s) := by
  simp [parse, List.foldl_append]

theorem parse_concat (s : List (Obs l)) (y : Obs l) : parse (s ++ [y]) = pstep (parse s) y := by
  simp [parse_append]

theorem foldl_dead (t : List (Obs l)) : t.foldl pstep PSt.dead = PSt.dead := by
  induction t with
  | nil => rfl
  | cons y t ih =>
    simp only [List.foldl_cons]
    cases y <;> exact ih

theorem foldl_addr (p q : List Bool) (h : p.length + q.length ≤ l) :
    (bits q : List (Obs l)).foldl pstep (.addr p) = .addr (p ++ q) := by
  induction q generalizing p with
  | nil => simp
  | cons a q ih =>
    simp only [List.length_cons] at h
    simp only [bits_cons, List.foldl_cons, pstep, show p.length < l by omega, ite_true]
    rw [ih (p ++ [a]) (by simp; omega)]
    simp

theorem foldl_cls (c : Fin 3) (p q : List Bool) (h : p.length + q.length < l) :
    (bits q : List (Obs l)).foldl pstep (.cls c p) = .cls c (p ++ q) := by
  induction q generalizing p with
  | nil => simp
  | cons a q ih =>
    simp only [List.length_cons] at h
    simp only [bits_cons, List.foldl_cons, pstep, show p.length + 1 < l by omega, ite_true]
    rw [ih (p ++ [a]) (by simp; omega)]
    simp

theorem foldl_post (u : Addr l) (p q : List Bool) (h : p.length + q.length ≤ l) :
    (bits q : List (Obs l)).foldl pstep (.post u p) = .post u (p ++ q) := by
  induction q generalizing p with
  | nil => simp
  | cons a q ih =>
    simp only [List.length_cons] at h
    simp only [bits_cons, List.foldl_cons, pstep, show p.length < l by omega, ite_true]
    rw [ih (p ++ [a]) (by simp; omega)]
    simp

theorem parse_bits (p : List Bool) (hp : p.length ≤ l) :
    parse (bits p : List (Obs l)) = .addr p := by
  simpa [parse] using foldl_addr (l := l) [] p (by simpa using hp)

theorem parse_dollar_bits (c : Fin 3) (q : List Bool) (hq : q.length < l) :
    parse (Obs.dollar c :: bits q : List (Obs l)) = .cls c q := by
  have h0 : 0 < l := by omega
  simp only [parse, List.foldl_cons, pstep, h0, and_self, ite_true]
  simpa using foldl_cls (l := l) c [] q (by simpa using hq)

theorem parse_hash_bits (u : Addr l) (q : List Bool) (hq : q.length ≤ l) :
    parse (bits u.1 ++ Obs.hash :: bits q : List (Obs l)) = .post u q := by
  rw [parse_append, parse_bits u.1 (le_of_eq u.2)]
  simp only [List.foldl_cons, pstep, u.2, dite_true]
  simpa using foldl_post (l := l) u [] q (by simpa using hq)

/-- Every row is recognised by the parser, with the row's output. -/
theorem Row.pout_parse {acc : Addr l → Addr l → Prop} {s : List (Obs l)} {O : Set Color}
    (h : Row acc s O) : pout acc (parse s) = some O := by
  cases h with
  | s1 p hp => rw [parse_bits p hp]; rfl
  | s2 p hp i hi => rw [parse_concat, parse_bits p hp]; simp [pstep, hi, pout]
  | s3 c q hq => rw [parse_dollar_bits c q hq]; rfl
  | s4 c q hq i hi =>
    rw [← List.cons_append, parse_concat, parse_dollar_bits c q hq]
    simp [pstep, hi, pout]
  | s5 c q hq =>
    rw [← List.cons_append, parse_concat, parse_dollar_bits c q hq]
    simp [pstep, pout]
  | s6 u q hq =>
    rw [parse_hash_bits u q (le_of_lt hq)]
    simp [pout, Nat.ne_of_lt hq]
  | s7 u x =>
    rw [parse_hash_bits u x.1 (le_of_eq x.2)]
    simp [pout, x.2]

/-- The shape of the strings that lead the parser to a given state. -/
def Shape : PSt l → List (Obs l) → Prop
  | .addr p, s => s = bits p ∧ p.length ≤ l
  | .query a, s =>
    (∃ p : List Bool, ∃ _ : p.length ≤ l, ∃ i : Fin l, ∃ hi : i.val < p.length,
        s = bits p ++ [Obs.sigma i] ∧ a = p[i.val]) ∨
      (∃ c : Fin 3, ∃ q : List Bool, ∃ _ : q.length < l, ∃ i : Fin l, ∃ hi : i.val < q.length,
        s = Obs.dollar c :: (bits q ++ [Obs.sigma i]) ∧ a = q[i.val])
  | .cls c q, s => s = Obs.dollar c :: bits q ∧ q.length < l
  | .sink c, s => ∃ q : List Bool, q.length < l ∧ s = Obs.dollar c :: (bits q ++ [Obs.bang])
  | .post u q, s => s = bits u.1 ++ Obs.hash :: bits q ∧ q.length ≤ l
  | .dead, _ => True

theorem shape_step {st : PSt l} {s : List (Obs l)} (h : Shape st s) (y : Obs l) :
    Shape (pstep st y) (s ++ [y]) := by
  cases st with
  | addr p =>
    obtain ⟨rfl, hp⟩ := h
    cases y with
    | bit a =>
      by_cases hl : p.length < l
      · simp only [pstep, hl, ite_true, Shape]
        exact ⟨by simp, by simp; omega⟩
      · simp [pstep, hl, Shape]
    | hash =>
      by_cases hl : p.length = l
      · simp only [pstep, hl, dite_true, Shape]
        exact ⟨by simp, by simp⟩
      · simp [pstep, hl, Shape]
    | bang => simp [pstep, Shape]
    | dollar c =>
      by_cases hp0 : p = [] ∧ 0 < l
      · obtain ⟨rfl, h0⟩ := hp0
        simp only [pstep, h0, and_self, ite_true, Shape]
        exact ⟨by simp, by simpa using h0⟩
      · simp [pstep, hp0, Shape]
    | sigma i =>
      by_cases hi : i.val < p.length
      · simp only [pstep, hi, dite_true, Shape]
        exact Or.inl ⟨p, hp, i, hi, rfl, rfl⟩
      · simp [pstep, hi, Shape]
  | query a => cases y <;> simp [pstep, Shape]
  | cls c q =>
    obtain ⟨rfl, hq⟩ := h
    cases y with
    | bit a =>
      by_cases hl : q.length + 1 < l
      · simp only [pstep, hl, ite_true, Shape]
        exact ⟨by simp, by simp; omega⟩
      · simp [pstep, hl, Shape]
    | hash => simp [pstep, Shape]
    | bang =>
      simp only [pstep, Shape]
      exact ⟨q, hq, by simp⟩
    | dollar c' => simp [pstep, Shape]
    | sigma i =>
      by_cases hi : i.val < q.length
      · simp only [pstep, hi, dite_true, Shape]
        exact Or.inr ⟨c, q, hq, i, hi, by simp, rfl⟩
      · simp [pstep, hi, Shape]
  | sink c => cases y <;> simp [pstep, Shape]
  | post u q =>
    obtain ⟨rfl, hq⟩ := h
    cases y with
    | bit a =>
      by_cases hl : q.length < l
      · simp only [pstep, hl, ite_true, Shape]
        exact ⟨by simp, by simp; omega⟩
      · simp [pstep, hl, Shape]
    | hash => simp [pstep, Shape]
    | bang => simp [pstep, Shape]
    | dollar c => simp [pstep, Shape]
    | sigma i => simp [pstep, Shape]
  | dead => cases y <;> simp [pstep, Shape]

theorem shape_parse (s : List (Obs l)) : Shape (parse s) s := by
  induction s using List.reverseRecOn with
  | nil => exact ⟨rfl, Nat.zero_le _⟩
  | append_singleton s y ih =>
    rw [parse_concat]
    exact shape_step ih y

/-- Conversely, every string recognised by the parser lies in a row, with the parser's output. -/
theorem row_of_pout_parse {acc : Addr l → Addr l → Prop} {s : List (Obs l)} {O : Set Color}
    (h : pout acc (parse s) = some O) : Row acc s O := by
  have hs := shape_parse s
  generalize parse s = st at h hs
  cases st with
  | addr p =>
    obtain ⟨rfl, hp⟩ := hs
    simp only [pout, Option.some.injEq] at h
    subst h
    exact Row.s1 p hp
  | query a =>
    simp only [pout, Option.some.injEq] at h
    subst h
    rcases hs with ⟨p, hp, i, hi, rfl, rfl⟩ | ⟨c, q, hq, i, hi, rfl, rfl⟩
    · exact Row.s2 p hp i hi
    · exact Row.s4 c q hq i hi
  | cls c q =>
    obtain ⟨rfl, hq⟩ := hs
    simp only [pout, Option.some.injEq] at h
    subst h
    exact Row.s3 c q hq
  | sink c =>
    obtain ⟨q, hq, rfl⟩ := hs
    simp only [pout, Option.some.injEq] at h
    subst h
    exact Row.s5 c q hq
  | post u q =>
    obtain ⟨rfl, hq⟩ := hs
    by_cases hql : q.length = l
    · simp only [pout, hql, dite_true, Option.some.injEq] at h
      subst h
      exact Row.s7 u ⟨q, hql⟩
    · simp only [pout, hql, dite_false, Option.some.injEq] at h
      subst h
      exact Row.s6 u q (by omega)
  | dead => simp [pout] at h

/-- **The rows are exactly what the parser recognises.** -/
theorem row_iff {acc : Addr l → Addr l → Prop} {s : List (Obs l)} {O : Set Color} :
    Row acc s O ↔ pout acc (parse s) = some O :=
  ⟨Row.pout_parse, row_of_pout_parse⟩

/-- **A string determines its output**: if `s` lies in the table with outputs `O` and `O'`,
then `O = O'`. (Literal pairwise disjointness of the rows S1–S7 is `rowSet_disjoint`.) -/
theorem Row.unique {acc : Addr l → Addr l → Prop} {s : List (Obs l)} {O O' : Set Color}
    (h : Row acc s O) (h' : Row acc s O') : O = O' := by
  have h1 := h.pout_parse
  rw [h'.pout_parse] at h1
  exact (Option.some.inj h1).symm

theorem pout_isSome {acc : Addr l → Addr l → Prop} {st : PSt l} (h : st ≠ .dead) :
    ∃ O, pout acc st = some O := by
  cases st with
  | post u q =>
    by_cases hq : q.length = l
    · simp [pout, hq]
    · simp [pout, hq]
  | dead => exact absurd rfl h
  | _ => simp [pout]

/-- The table language is prefix-closed. -/
theorem row_prefix {acc : Addr l → Addr l → Prop} (s t : List (Obs l))
    (h : ∃ O, Row acc (s ++ t) O) : ∃ O, Row acc s O := by
  obtain ⟨O, hO⟩ := h
  have h1 := hO.pout_parse
  rw [parse_append] at h1
  have hne : parse s ≠ .dead := by
    intro hd
    rw [hd, foldl_dead] at h1
    simp [pout] at h1
  obtain ⟨O', hO'⟩ := pout_isSome (acc := acc) hne
  exact ⟨O', row_of_pout_parse hO'⟩

/-! ### Literal pairwise disjointness of the rows -/

/-- The strings of row `S(r+1)` of the output table, for `r = 0, …, 6` (so `rowSet l 0` is S1
and `rowSet l 6` is S7). The string sets do not depend on `acc`. -/
def rowSet (l : ℕ) : Fin 7 → Set (List (Obs l))
  | 0 => {s | ∃ p : List Bool, p.length ≤ l ∧ s = bits p}
  | 1 => {s | ∃ (p : List Bool) (i : Fin l), p.length ≤ l ∧ i.val < p.length ∧
      s = bits p ++ [Obs.sigma i]}
  | 2 => {s | ∃ (c : Fin 3) (q : List Bool), q.length < l ∧ s = Obs.dollar c :: bits q}
  | 3 => {s | ∃ (c : Fin 3) (q : List Bool) (i : Fin l), q.length < l ∧ i.val < q.length ∧
      s = Obs.dollar c :: (bits q ++ [Obs.sigma i])}
  | 4 => {s | ∃ (c : Fin 3) (q : List Bool), q.length < l ∧
      s = Obs.dollar c :: (bits q ++ [Obs.bang])}
  | 5 => {s | ∃ (u : Addr l) (q : List Bool), q.length < l ∧ s = bits u.1 ++ Obs.hash :: bits q}
  | 6 => {s | ∃ u x : Addr l, s = bits u.1 ++ Obs.hash :: bits x.1}

/-- Does a string start with some `$_c`? -/
def startsDollar : List (Obs l) → Bool
  | Obs.dollar _ :: _ => true
  | _ => false

/-- A classifier that computes the row of a string from the parser state (and, to separate
S2 from S4, the first symbol). -/
def rowClass (s : List (Obs l)) : Option (Fin 7) :=
  match parse s with
  | .addr _ => some 0
  | .query _ => if startsDollar s then some 3 else some 1
  | .cls _ _ => some 2
  | .sink _ => some 4
  | .post _ q => if q.length = l then some 6 else some 5
  | .dead => none

theorem rowClass_of_mem {r : Fin 7} {s : List (Obs l)} (h : s ∈ rowSet l r) :
    rowClass s = some r := by
  match r, h with
  | 0, ⟨p, hp, hs⟩ =>
    subst hs
    unfold rowClass
    rw [parse_bits p hp]
  | 1, ⟨p, i, hp, hi, hs⟩ =>
    subst hs
    obtain ⟨a, p', rfl⟩ : ∃ a p', p = a :: p' := by
      cases p with
      | nil => simp at hi
      | cons a p' => exact ⟨a, p', rfl⟩
    unfold rowClass
    have hi' : i.val < p'.length + 1 := by simpa using hi
    rw [parse_concat, parse_bits _ hp]
    simp [pstep, hi', startsDollar]
  | 2, ⟨c, q, hq, hs⟩ =>
    subst hs
    unfold rowClass
    rw [parse_dollar_bits c q hq]
  | 3, ⟨c, q, i, hq, hi, hs⟩ =>
    subst hs
    unfold rowClass
    rw [← List.cons_append, parse_concat, parse_dollar_bits c q hq]
    simp [pstep, hi, startsDollar]
  | 4, ⟨c, q, hq, hs⟩ =>
    subst hs
    unfold rowClass
    rw [← List.cons_append, parse_concat, parse_dollar_bits c q hq]
    simp [pstep]
  | 5, ⟨u, q, hq, hs⟩ =>
    subst hs
    unfold rowClass
    rw [parse_hash_bits u q (le_of_lt hq)]
    simp [hq.ne]
  | 6, ⟨u, x, hs⟩ =>
    subst hs
    unfold rowClass
    rw [parse_hash_bits u x.1 (le_of_eq x.2)]
    simp [x.2]

/-- **The rows S1–S7 are pairwise disjoint** (as sets of strings). -/
theorem rowSet_disjoint {r r' : Fin 7} (h : r ≠ r') : Disjoint (rowSet l r) (rowSet l r') :=
  Set.disjoint_left.mpr fun _ hs hs' =>
    h (Option.some.inj ((rowClass_of_mem hs).symm.trans (rowClass_of_mem hs')))

/-- Every string of the table lies in one of the row sets. -/
theorem Row.exists_rowSet {acc : Addr l → Addr l → Prop} {s : List (Obs l)} {O : Set Color}
    (h : Row acc s O) : ∃ r, s ∈ rowSet l r := by
  cases h with
  | s1 p hp => exact ⟨0, p, hp, rfl⟩
  | s2 p hp i hi => exact ⟨1, p, i, hp, hi, rfl⟩
  | s3 c q hq => exact ⟨2, c, q, hq, rfl⟩
  | s4 c q hq i hi => exact ⟨3, c, q, i, hq, hi, rfl⟩
  | s5 c q hq => exact ⟨4, c, q, hq, rfl⟩
  | s6 u q hq => exact ⟨5, u, q, hq, rfl⟩
  | s7 u x => exact ⟨6, u, x, rfl⟩

/-- Conversely, every string of a row set lies in the table. -/
theorem row_of_mem_rowSet (acc : Addr l → Addr l → Prop) {r : Fin 7} {s : List (Obs l)}
    (h : s ∈ rowSet l r) : ∃ O, Row acc s O := by
  match r, h with
  | 0, ⟨p, hp, hs⟩ => subst hs; exact ⟨_, Row.s1 p hp⟩
  | 1, ⟨p, i, hp, hi, hs⟩ => subst hs; exact ⟨_, Row.s2 p hp i hi⟩
  | 2, ⟨c, q, hq, hs⟩ => subst hs; exact ⟨_, Row.s3 c q hq⟩
  | 3, ⟨c, q, i, hq, hi, hs⟩ => subst hs; exact ⟨_, Row.s4 c q hq i hi⟩
  | 4, ⟨c, q, hq, hs⟩ => subst hs; exact ⟨_, Row.s5 c q hq⟩
  | 5, ⟨u, q, hq, hs⟩ => subst hs; exact ⟨_, Row.s6 u q hq⟩
  | 6, ⟨u, x, hs⟩ => subst hs; exact ⟨_, Row.s7 u x⟩

/-- **The specification of the output table** (rows S1–S7): its language is the union of the
rows and the allowed outputs of a string are those listed in its row. -/
def tableSpec (acc : Addr l → Addr l → Prop) : Spec (Obs l) Color where
  L := {s | ∃ O, Row acc s O}
  prefix_closed := row_prefix
  out s := {o | ∃ O, Row acc s O ∧ o ∈ O}

theorem mem_tableSpec_L {acc : Addr l → Addr l → Prop} {s : List (Obs l)} {O : Set Color}
    (h : Row acc s O) : s ∈ (tableSpec acc).L := ⟨O, h⟩

theorem tableSpec_out_eq {acc : Addr l → Addr l → Prop} {s : List (Obs l)} {O : Set Color}
    (h : Row acc s O) : (tableSpec acc).out s = O := by
  ext o
  constructor
  · rintro ⟨O', h', ho⟩
    rwa [h.unique h']
  · intro ho
    exact ⟨O, h, ho⟩

/-- All outputs of the table are among the `2ℓ + 6` colours of `CF ℓ`. -/
theorem Row.subset_range {acc : Addr l → Addr l → Prop} {s : List (Obs l)} {O : Set Color}
    (h : Row acc s O) : O ⊆ Set.range (CF.toColor (l := l)) := by
  cases h with
  | s1 p hp =>
    intro o ho
    rw [Set.mem_singleton_iff.mp ho]
    exact ⟨.d ⟨p.length, by omega⟩, rfl⟩
  | s2 p hp i hi =>
    intro o ho
    rw [Set.mem_singleton_iff.mp ho]
    exact ⟨.b _, rfl⟩
  | s3 c q hq =>
    intro o ho
    rw [Set.mem_singleton_iff.mp ho]
    exact ⟨.e ⟨q.length, hq⟩, rfl⟩
  | s4 c q hq i hi =>
    intro o ho
    rw [Set.mem_singleton_iff.mp ho]
    exact ⟨.b _, rfl⟩
  | s5 c q hq =>
    intro o ho
    rw [Set.mem_singleton_iff.mp ho]
    exact ⟨.eta c, rfl⟩
  | s6 u q hq =>
    intro o ho
    rw [Set.mem_singleton_iff.mp ho]
    exact ⟨.e ⟨q.length, hq⟩, rfl⟩
  | s7 u x =>
    rintro o (⟨rfl, -⟩ | ⟨rfl, -⟩)
    · exact ⟨.b true, rfl⟩
    · exact ⟨.b false, rfl⟩

theorem tableSpec_out_range (acc : Addr l → Addr l → Prop) :
    ∀ s ∈ (tableSpec acc).L, (tableSpec acc).out s ⊆ Set.range (CF.toColor (l := l)) := by
  rintro s - o ⟨O, hO, ho⟩
  exact hO.subset_range ho

end Pfdm
