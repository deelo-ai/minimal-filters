import Pfdm.Core

/-!
# The nondeterministic filter `F` of the main reduction (Construction, rules T1–T13)

Given `ℓ ≥ 1` and an NFA `𝒩 = (Q, I, Δ, Fin)` over `{0, 1, #}` without ε-moves, this file
defines the filter `F = filterF N l` of Construction B.5 of the theory paper (§4 of the earlier
report), literally:
vertices (`FV`), initial vertices, the transition rules (T1)–(T13) (`Tr`), and the colouring.

Indices are those of the paper: memory, guard and `f` vertices use the paper's 1-based bit
positions `i`; the observation `σ_i` of the paper is `Obs.sigma i'` with `i'.val + 1 = i`.

Main results:

* `tr_iff` : the transition rules grouped by source vertex (used for (R7));
* `reach_eq` : **Lemma "reached sets" (R1)–(R7)**: `V_F(s) = reachOf (parse s)`, where
  `reachOf` lists the sets (R1)–(R6) indexed by the state of the table parser, and the parser's
  crash state gives `∅` (R7);
* `filterF_toSpec` : **Lemma "output table"**: for an `ℓ`-reflexive `𝒩`, the interaction
  language and the outputs of `F` are exactly those of the table (rows S1–S7) with
  `acc u x := (u # x ∈ L(𝒩))`;
* `filterFin`, `FV.finite_valid`, `theFilter` : `F` on its finitely many vertices in the index
  ranges of the paper, with the `2ℓ + 6` colours `CF ℓ`;
* `main_reduction` : **Theorem "reduction"**: `(F, 5 · 2^ℓ + 1)` is a YES instance of PFDM-DEC
  iff `(𝒩, ℓ)` has a proper 3-colouring; `main_min_size` : the minimum size of a deterministic
  output simulator of `F` is exactly `k` on YES instances and at least `k + 1` on NO instances.
-/

universe u

namespace Pfdm

/-- The input symbols `0, 1, #` of the source NFA. -/
inductive NSym where
  | bit (a : Bool)
  | hash
  deriving DecidableEq

/-- An NFA `(Q, I, Δ, Fin)` without ε-moves over `{0, 1, #}`. -/
structure NFA (Q : Type*) where
  /-- initial states -/
  I : Set Q
  /-- transition function -/
  Δ : Q → NSym → Set Q
  /-- accepting states -/
  final : Set Q

namespace NFA

variable {Q : Type*} (N : NFA Q)

/-- One step of the subset construction. -/
def step (X : Set Q) (a : NSym) : Set Q := {π' | ∃ π ∈ X, π' ∈ N.Δ π a}

/-- `Δ̂(X, w)`: the states reachable from `X` by reading `w`. -/
def run (X : Set Q) (w : List NSym) : Set Q := w.foldl N.step X

/-- `w ∈ L(𝒩)`. -/
def Accepts (w : List NSym) : Prop := ∃ π ∈ N.run N.I w, π ∈ N.final

theorem run_nil (X : Set Q) : N.run X [] = X := rfl

theorem run_concat (X : Set Q) (w : List NSym) (a : NSym) :
    N.run X (w ++ [a]) = N.step (N.run X w) a := by
  simp [run, List.foldl_append]

end NFA

/-- A bit string as a word over `{0, 1, #}`. -/
def nbits (p : List Bool) : List NSym := p.map NSym.bit

/-- The word `u # x`. -/
def nword (u x : List Bool) : List NSym := nbits u ++ NSym.hash :: nbits x

/-- The acceptance predicate of the table: `accN N u x ↔ u # x ∈ L(𝒩)`. -/
def accN {Q : Type*} (N : NFA Q) {l : ℕ} (u x : Addr l) : Prop := N.Accepts (nword u.1 x.1)

/-- `𝒩` is `ℓ`-reflexive if `u # u ∈ L(𝒩)` for all `u ∈ {0,1}^ℓ`. -/
def NFA.Reflexive {Q : Type*} (N : NFA Q) (l : ℕ) : Prop := ∀ u : Addr l, accN N u u

/-- The vertices of `F` (with natural-number indices; the vertices that occur in the paper's
table are those satisfying `FV.Valid`). -/
inductive FV (Q : Type*) where
  /-- `t_j` : skeleton of the address trie -/
  | t (j : ℕ)
  /-- `m_{i,a,j}` : memory "bit `i` was `a`" -/
  | m (i : ℕ) (a : Bool) (j : ℕ)
  /-- `ν_{π,j}` : copy of `𝒩` while reading `u` -/
  | ν (π : Q) (j : ℕ)
  /-- `r^c_j` : skeleton of class trie `c` -/
  | r (c : Fin 3) (j : ℕ)
  /-- `m^c_{i,a,j}` : class-trie memory -/
  | mc (c : Fin 3) (i : ℕ) (a : Bool) (j : ℕ)
  /-- `w_j` : skeleton after `#` -/
  | w (j : ℕ)
  /-- `g_{i,a,j}` : guard, compares bit `i` of `x` with `a = u_i` -/
  | g (i : ℕ) (a : Bool) (j : ℕ)
  /-- `f_j` : "`x` already differs from `u`" -/
  | f (j : ℕ)
  /-- `ν'_{π,j}` : copy of `𝒩` while reading `x` -/
  | ν' (π : Q) (j : ℕ)
  /-- `o_a` : bit sinks -/
  | o (a : Bool)
  /-- `h_c` : class sinks -/
  | h (c : Fin 3)

namespace FV

variable {Q : Type*}

/-- The vertex ranges of the Construction:
`t_j` (`0 ≤ j ≤ ℓ`), `m_{i,a,j}` (`1 ≤ i ≤ j ≤ ℓ`), `ν_{π,j}` (`0 ≤ j ≤ ℓ`),
`r^c_j` (`0 ≤ j ≤ ℓ-1`), `m^c_{i,a,j}` (`1 ≤ i ≤ j ≤ ℓ-1`), `w_j` (`0 ≤ j ≤ ℓ-1`),
`g_{i,a,j}` (`1 ≤ i ≤ ℓ`, `0 ≤ j < i`), `f_j` (`1 ≤ j ≤ ℓ-1`), `ν'_{π,j}` (`0 ≤ j ≤ ℓ-1`),
`o_0, o_1, h_1, h_2, h_3`. -/
def Valid (l : ℕ) : FV Q → Prop
  | .t j => j ≤ l
  | .m i _ j => 1 ≤ i ∧ i ≤ j ∧ j ≤ l
  | .ν _ j => j ≤ l
  | .r _ j => j < l
  | .mc _ i _ j => 1 ≤ i ∧ i ≤ j ∧ j < l
  | .w j => j < l
  | .g i _ j => 1 ≤ i ∧ i ≤ l ∧ j < i
  | .f j => 1 ≤ j ∧ j < l
  | .ν' _ j => j < l
  | .o _ => True
  | .h _ => True

/-- The colour of a vertex (each vertex has exactly one colour). -/
def col : FV Q → Color
  | .t j => .d j
  | .m _ _ j => .d j
  | .ν _ j => .d j
  | .r _ j => .e j
  | .mc _ _ _ j => .e j
  | .w j => .e j
  | .g _ _ j => .e j
  | .f j => .e j
  | .ν' _ j => .e j
  | .o a => .b a
  | .h c => .eta c

end FV

variable {Q : Type*}

/-- The transition rules (T1)–(T13) of the Construction (and no others). -/
inductive Tr (l : ℕ) (N : NFA Q) : FV Q → Obs l → FV Q → Prop
  /-- (T1) `t_j →a t_{j+1}`, for `j < ℓ` -/
  | t1a (j : ℕ) (a : Bool) (hj : j < l) : Tr l N (.t j) (.bit a) (.t (j + 1))
  /-- (T1) `t_j →a m_{j+1,a,j+1}`, for `j < ℓ` -/
  | t1b (j : ℕ) (a : Bool) (hj : j < l) : Tr l N (.t j) (.bit a) (.m (j + 1) a (j + 1))
  /-- (T2) `t_ℓ →# w_0` -/
  | t2 (hl : 0 < l) : Tr l N (.t l) .hash (.w 0)
  /-- (T3) `t_0 →$_c r^c_0` -/
  | t3 (c : Fin 3) (hl : 0 < l) : Tr l N (.t 0) (.dollar c) (.r c 0)
  /-- (T4) `m_{i,a,j} →a' m_{i,a,j+1}`, for `j < ℓ` -/
  | t4 (i : ℕ) (a a' : Bool) (j : ℕ) (hi : 1 ≤ i) (hij : i ≤ j) (hj : j < l) :
      Tr l N (.m i a j) (.bit a') (.m i a (j + 1))
  /-- (T5) `ν_{π,j} →a ν_{π',j+1}` for `π' ∈ Δ(π,a)`, `j < ℓ` -/
  | t5 (π : Q) (j : ℕ) (a : Bool) (π' : Q) (hj : j < l) (h : π' ∈ N.Δ π (.bit a)) :
      Tr l N (.ν π j) (.bit a) (.ν π' (j + 1))
  /-- (T6) `m_{i,a,j} →σ_i o_a` -/
  | t6a (i : ℕ) (a : Bool) (j : ℕ) (hi : 1 ≤ i) (hij : i ≤ j) (hj : j ≤ l) (i' : Fin l)
      (hi' : i'.val + 1 = i) : Tr l N (.m i a j) (.sigma i') (.o a)
  /-- (T6) `m_{i,a,ℓ} →# g_{i,a,0}` -/
  | t6b (i : ℕ) (a : Bool) (hi : 1 ≤ i) (hil : i ≤ l) : Tr l N (.m i a l) .hash (.g i a 0)
  /-- (T6) `ν_{π,ℓ} →# ν'_{π',0}` for `π' ∈ Δ(π,#)` -/
  | t6c (π π' : Q) (hl : 0 < l) (h : π' ∈ N.Δ π .hash) : Tr l N (.ν π l) .hash (.ν' π' 0)
  /-- (T7) `r^c_j →a r^c_{j+1}`, for `j < ℓ - 1` -/
  | t7a (c : Fin 3) (j : ℕ) (a : Bool) (hj : j + 1 < l) : Tr l N (.r c j) (.bit a) (.r c (j + 1))
  /-- (T7) `r^c_j →a m^c_{j+1,a,j+1}`, for `j < ℓ - 1` -/
  | t7b (c : Fin 3) (j : ℕ) (a : Bool) (hj : j + 1 < l) :
      Tr l N (.r c j) (.bit a) (.mc c (j + 1) a (j + 1))
  /-- (T8) `m^c_{i,a,j} →a' m^c_{i,a,j+1}`, for `j < ℓ - 1` -/
  | t8 (c : Fin 3) (i : ℕ) (a a' : Bool) (j : ℕ) (hi : 1 ≤ i) (hij : i ≤ j) (hj : j + 1 < l) :
      Tr l N (.mc c i a j) (.bit a') (.mc c i a (j + 1))
  /-- (T9) `w_j →a w_{j+1}`, for `j < ℓ - 1` -/
  | t9 (j : ℕ) (a : Bool) (hj : j + 1 < l) : Tr l N (.w j) (.bit a) (.w (j + 1))
  /-- (T10) `r^c_j →! h_c` -/
  | t10a (c : Fin 3) (j : ℕ) (hj : j < l) : Tr l N (.r c j) .bang (.h c)
  /-- (T10) `m^c_{i,a,j} →σ_i o_a` -/
  | t10b (c : Fin 3) (i : ℕ) (a : Bool) (j : ℕ) (hi : 1 ≤ i) (hij : i ≤ j) (hj : j < l)
      (i' : Fin l) (hi' : i'.val + 1 = i) : Tr l N (.mc c i a j) (.sigma i') (.o a)
  /-- (T11) `g_{i,a,j} →a' g_{i,a,j+1}` if `j + 1 < i` -/
  | t11a (i : ℕ) (a a' : Bool) (j : ℕ) (hil : i ≤ l) (hj : j + 1 < i) :
      Tr l N (.g i a j) (.bit a') (.g i a (j + 1))
  /-- (T11) `g_{i,a,i-1} →(1-a) f_i` when `i < ℓ` (no transition on `a` itself) -/
  | t11b (i : ℕ) (a : Bool) (hi : 1 ≤ i) (hil : i < l) :
      Tr l N (.g i a (i - 1)) (.bit (!a)) (.f i)
  /-- (T11) `g_{ℓ,a,ℓ-1} →(1-a) o_0` (no transition on `a` itself) -/
  | t11c (a : Bool) (hl : 0 < l) : Tr l N (.g l a (l - 1)) (.bit (!a)) (.o false)
  /-- (T12) `f_j →a' f_{j+1}` if `j + 1 < ℓ` -/
  | t12a (j : ℕ) (a' : Bool) (hj : 1 ≤ j) (hjl : j + 1 < l) : Tr l N (.f j) (.bit a') (.f (j + 1))
  /-- (T12) `f_{ℓ-1} →a' o_0` -/
  | t12b (a' : Bool) (hl : 2 ≤ l) : Tr l N (.f (l - 1)) (.bit a') (.o false)
  /-- (T13) `ν'_{π,j} →a ν'_{π',j+1}` for `π' ∈ Δ(π,a)` if `j + 1 < ℓ` -/
  | t13a (π : Q) (j : ℕ) (a : Bool) (π' : Q) (hj : j + 1 < l) (h : π' ∈ N.Δ π (.bit a)) :
      Tr l N (.ν' π j) (.bit a) (.ν' π' (j + 1))
  /-- (T13) `ν'_{π,ℓ-1} →a o_1` iff `Δ(π,a) ∩ Fin ≠ ∅` -/
  | t13b (π : Q) (a : Bool) (hl : 0 < l) (h : (N.Δ π (.bit a) ∩ N.final).Nonempty) :
      Tr l N (.ν' π (l - 1)) (.bit a) (.o true)

/-- **The filter `F` of the Construction**, first on the vertex type `FV Q` of all index values,
with initial vertices `V₀ = {t_0} ∪ {ν_{π,0} : π ∈ I}`, transitions (T1)–(T13) and colours
`FV.col`. Only vertices in the index ranges of the paper are ever entered (`tr_valid`); the
restriction to them is `filterFin`, and `theFilter` is that restriction with the finite colour
set `CF ℓ`. All three have the same interaction language and outputs (`filterFin_toSpec`,
`theFilter_toSpec`). -/
def filterF (N : NFA Q) (l : ℕ) : Filter (FV Q) (Obs l) Color where
  V0 := {v | v = .t 0 ∨ ∃ π ∈ N.I, v = .ν π 0}
  τ v w := {y | Tr l N v y w}
  c v := {v.col}
  c_nonempty _ := Set.singleton_nonempty _

/-! ### The outgoing transitions of each vertex -/

/-- The successors of a vertex under an observation (the transition rules grouped by source
vertex, as in the proof of (R7)); `tr_iff` shows that this is exactly `Tr`. -/
def succ (l : ℕ) (N : NFA Q) : FV Q → Obs l → Set (FV Q)
  | .t j, .bit a => {w | j < l ∧ (w = .t (j + 1) ∨ w = .m (j + 1) a (j + 1))}
  | .t j, .hash => {w | j = l ∧ 0 < l ∧ w = .w 0}
  | .t j, .dollar c => {w | j = 0 ∧ 0 < l ∧ w = .r c 0}
  | .m i a j, .bit _ => {w | 1 ≤ i ∧ i ≤ j ∧ j < l ∧ w = .m i a (j + 1)}
  | .m i a j, .sigma i' => {w | 1 ≤ i ∧ i ≤ j ∧ j ≤ l ∧ i'.val + 1 = i ∧ w = .o a}
  | .m i a j, .hash => {w | 1 ≤ i ∧ i ≤ j ∧ j = l ∧ w = .g i a 0}
  | .ν π j, .bit a => {w | j < l ∧ ∃ π' ∈ N.Δ π (.bit a), w = .ν π' (j + 1)}
  | .ν π j, .hash => {w | j = l ∧ 0 < l ∧ ∃ π' ∈ N.Δ π .hash, w = .ν' π' 0}
  | .r c j, .bit a => {w | j + 1 < l ∧ (w = .r c (j + 1) ∨ w = .mc c (j + 1) a (j + 1))}
  | .r c j, .bang => {w | j < l ∧ w = .h c}
  | .mc c i a j, .bit _ => {w | 1 ≤ i ∧ i ≤ j ∧ j + 1 < l ∧ w = .mc c i a (j + 1)}
  | .mc _ i a j, .sigma i' => {w | 1 ≤ i ∧ i ≤ j ∧ j < l ∧ i'.val + 1 = i ∧ w = .o a}
  | .w j, .bit _ => {w | j + 1 < l ∧ w = .w (j + 1)}
  | .g i a j, .bit b =>
    {w | (i ≤ l ∧ j + 1 < i ∧ w = .g i a (j + 1)) ∨
      (b = !a ∧ 1 ≤ i ∧ i < l ∧ j + 1 = i ∧ w = .f i) ∨
      (b = !a ∧ 0 < l ∧ i = l ∧ j + 1 = l ∧ w = .o false)}
  | .f j, .bit _ => {w | (1 ≤ j ∧ j + 1 < l ∧ w = .f (j + 1)) ∨ (2 ≤ l ∧ j + 1 = l ∧ w = .o false)}
  | .ν' π j, .bit a =>
    {w | (j + 1 < l ∧ ∃ π' ∈ N.Δ π (.bit a), w = .ν' π' (j + 1)) ∨
      (0 < l ∧ j + 1 = l ∧ (N.Δ π (.bit a) ∩ N.final).Nonempty ∧ w = .o true)}
  | _, _ => ∅

theorem tr_iff {l : ℕ} {N : NFA Q} {v w : FV Q} {y : Obs l} : Tr l N v y w ↔ w ∈ succ l N v y := by
  constructor
  · intro h
    cases h <;> simp_all [succ] <;> omega
  · intro h
    cases v with
    | t j =>
      cases y with
      | bit a =>
        simp only [succ, Set.mem_ofPred_eq] at h
        obtain ⟨hj, rfl | rfl⟩ := h
        exacts [Tr.t1a j a hj, Tr.t1b j a hj]
      | hash =>
        simp only [succ, Set.mem_ofPred_eq] at h
        obtain ⟨rfl, hl, rfl⟩ := h
        exact Tr.t2 hl
      | dollar c =>
        simp only [succ, Set.mem_ofPred_eq] at h
        obtain ⟨rfl, hl, rfl⟩ := h
        exact Tr.t3 c hl
      | _ => simp [succ] at h
    | m i a j =>
      cases y with
      | bit a' =>
        simp only [succ, Set.mem_ofPred_eq] at h
        obtain ⟨hi, hij, hj, rfl⟩ := h
        exact Tr.t4 i a a' j hi hij hj
      | sigma i' =>
        simp only [succ, Set.mem_ofPred_eq] at h
        obtain ⟨hi, hij, hj, hi', rfl⟩ := h
        exact Tr.t6a i a j hi hij hj i' hi'
      | hash =>
        simp only [succ, Set.mem_ofPred_eq] at h
        obtain ⟨hi, hij, rfl, rfl⟩ := h
        exact Tr.t6b i a hi hij
      | _ => simp [succ] at h
    | ν π j =>
      cases y with
      | bit a =>
        simp only [succ, Set.mem_ofPred_eq] at h
        obtain ⟨hj, π', hπ', rfl⟩ := h
        exact Tr.t5 π j a π' hj hπ'
      | hash =>
        simp only [succ, Set.mem_ofPred_eq] at h
        obtain ⟨rfl, hl, π', hπ', rfl⟩ := h
        exact Tr.t6c π π' hl hπ'
      | _ => simp [succ] at h
    | r c j =>
      cases y with
      | bit a =>
        simp only [succ, Set.mem_ofPred_eq] at h
        obtain ⟨hj, rfl | rfl⟩ := h
        exacts [Tr.t7a c j a hj, Tr.t7b c j a hj]
      | bang =>
        simp only [succ, Set.mem_ofPred_eq] at h
        obtain ⟨hj, rfl⟩ := h
        exact Tr.t10a c j hj
      | _ => simp [succ] at h
    | mc c i a j =>
      cases y with
      | bit a' =>
        simp only [succ, Set.mem_ofPred_eq] at h
        obtain ⟨hi, hij, hj, rfl⟩ := h
        exact Tr.t8 c i a a' j hi hij hj
      | sigma i' =>
        simp only [succ, Set.mem_ofPred_eq] at h
        obtain ⟨hi, hij, hj, hi', rfl⟩ := h
        exact Tr.t10b c i a j hi hij hj i' hi'
      | _ => simp [succ] at h
    | w j =>
      cases y with
      | bit a =>
        simp only [succ, Set.mem_ofPred_eq] at h
        obtain ⟨hj, rfl⟩ := h
        exact Tr.t9 j a hj
      | _ => simp [succ] at h
    | g i a j =>
      cases y with
      | bit b =>
        simp only [succ, Set.mem_ofPred_eq] at h
        rcases h with ⟨hil, hj, rfl⟩ | ⟨rfl, hi, hil, hj, rfl⟩ | ⟨rfl, hl, rfl, hj, rfl⟩
        · exact Tr.t11a i a b j hil hj
        · obtain rfl : j = i - 1 := by omega
          exact Tr.t11b i a hi hil
        · obtain rfl : j = i - 1 := by omega
          exact Tr.t11c a hl
      | _ => simp [succ] at h
    | f j =>
      cases y with
      | bit a' =>
        simp only [succ, Set.mem_ofPred_eq] at h
        rcases h with ⟨hj, hjl, rfl⟩ | ⟨hl, hj, rfl⟩
        · exact Tr.t12a j a' hj hjl
        · obtain rfl : j = l - 1 := by omega
          exact Tr.t12b a' hl
      | _ => simp [succ] at h
    | ν' π j =>
      cases y with
      | bit a =>
        simp only [succ, Set.mem_ofPred_eq] at h
        rcases h with ⟨hj, π', hπ', rfl⟩ | ⟨hl, hj, hne, rfl⟩
        · exact Tr.t13a π j a π' hj hπ'
        · obtain rfl : j = l - 1 := by omega
          exact Tr.t13b π a hl hne
      | _ => simp [succ] at h
    | o a => cases y <;> simp [succ] at h
    | h c => cases y <;> simp [succ] at h

/-! ### The reached sets (Lemma "reached sets", (R1)–(R7)) -/

/-- The reached sets of Lemma "reached sets", indexed by the parser state of the string:
(R1) for `addr p`, (R2)/(R4) for `query a`, (R3) for `cls c q`, (R4) for `sink c`,
(R5)/(R6) for `post u q` (according as `|q| < ℓ` or `|q| = ℓ`), and `∅` (R7) for `dead`. -/
def reachOf (N : NFA Q) (l : ℕ) : PSt l → Set (FV Q)
  | .addr p => {v | v = .t p.length ∨
      (∃ i a, 1 ≤ i ∧ i ≤ p.length ∧ p[i - 1]? = some a ∧ v = .m i a p.length) ∨
      (∃ π ∈ N.run N.I (nbits p), v = .ν π p.length)}
  | .query a => {v | v = .o a}
  | .cls c q => {v | v = .r c q.length ∨
      ∃ i a, 1 ≤ i ∧ i ≤ q.length ∧ q[i - 1]? = some a ∧ v = .mc c i a q.length}
  | .sink c => {v | v = .h c}
  | .post u q =>
    if q.length < l then
      {v | v = .w q.length ∨
        (∃ i a, q.length < i ∧ i ≤ l ∧ u.1[i - 1]? = some a ∧ v = .g i a q.length) ∨
        (1 ≤ q.length ∧ q ≠ u.1.take q.length ∧ v = .f q.length) ∨
        (∃ π ∈ N.run N.I (nword u.1 q), v = .ν' π q.length)}
    else {v | (q ≠ u.1 ∧ v = .o false) ∨ (N.Accepts (nword u.1 q) ∧ v = .o true)}
  | .dead => ∅

/-- Parser states that satisfy the length invariants. -/
def PSt.Valid {l : ℕ} : PSt l → Prop
  | .addr p => p.length ≤ l
  | .cls _ q => q.length < l
  | .post _ q => q.length ≤ l
  | _ => True

theorem valid_parse {l : ℕ} (s : List (Obs l)) : (parse s).Valid := by
  have h := shape_parse s
  generalize parse s = st at h
  cases st <;> simp only [Shape, PSt.Valid] at h ⊢ <;> tauto

variable {l : ℕ} {N : NFA Q}

theorem mem_post_iff {S : Set (FV Q)} {y : Obs l} {w : FV Q} :
    w ∈ (filterF N l).post S y ↔ ∃ v ∈ S, w ∈ succ l N v y := by
  simp [Filter.post, filterF, tr_iff]

theorem nbits_concat (p : List Bool) (a : Bool) : nbits (p ++ [a]) = nbits p ++ [.bit a] := by
  simp [nbits]

theorem nword_nil (u : List Bool) : nword u [] = nbits u ++ [.hash] := by
  simp [nword, nbits]

theorem nword_concat (u q : List Bool) (a : Bool) :
    nword u (q ++ [a]) = nword u q ++ [.bit a] := by
  simp [nword, nbits]

theorem mem_run_concat {X : Set Q} {w : List NSym} {a : NSym} {π' : Q} :
    π' ∈ N.run X (w ++ [a]) ↔ ∃ π ∈ N.run X w, π' ∈ N.Δ π a := by
  rw [NFA.run_concat]
  rfl

theorem append_singleton_eq_take_iff {u q : List Bool} {b : Bool} (hq : q.length < u.length) :
    q ++ [b] = u.take (q.length + 1) ↔ q = u.take q.length ∧ u[q.length]? = some b := by
  rw [List.take_add_one, List.getElem?_eq_getElem hq]
  simp only [Option.toList_some, Option.some.injEq]
  constructor
  · intro h
    have := List.append_inj' h rfl
    exact ⟨this.1, (List.singleton_inj.mp this.2).symm⟩
  · rintro ⟨h1, h2⟩
    rw [← h1, h2]

/-- The guard/`f` bookkeeping: `qb` differs from `u₁⋯u_{|q|+1}` iff `q` already differs from
`u₁⋯u_{|q|}` or `b ≠ u_{|q|+1}`. -/
theorem f_step {u q : List Bool} {b : Bool} (hq : q.length < u.length) :
    ((∃ a, u[q.length]? = some a ∧ b = !a) ∨ (1 ≤ q.length ∧ q ≠ u.take q.length)) ↔
      q ++ [b] ≠ u.take (q.length + 1) := by
  simp only [ne_eq]
  rw [append_singleton_eq_take_iff hq, List.getElem?_eq_getElem hq]
  constructor
  · rintro (⟨a, ha, rfl⟩ | ⟨-, hne⟩) ⟨h1, h2⟩
    · simp only [Option.some.injEq] at ha h2
      rw [ha] at h2
      cases a <;> simp at h2
    · exact hne h1
  · intro h
    by_cases h1 : q = u.take q.length
    · left
      refine ⟨u[q.length], rfl, ?_⟩
      have : u[q.length] ≠ b := fun h2 => h ⟨h1, by rw [h2]⟩
      generalize u[q.length] = c at this ⊢
      cases c <;> cases b <;> simp at this ⊢
    · right
      refine ⟨?_, h1⟩
      rcases Nat.eq_zero_or_pos q.length with h0 | h0
      · exact absurd (by rw [List.length_eq_zero_iff.mp h0]; simp) h1
      · exact h0

theorem post_addr (hl : 0 < l) (p : List Bool) (hp : p.length ≤ l) (y : Obs l) :
    (filterF N l).post (reachOf N l (.addr p)) y = reachOf N l (pstep (.addr p) y) := by
  ext w
  rw [mem_post_iff]
  cases y with
  | bit b =>
    by_cases hpl : p.length < l
    · simp only [pstep, hpl, ite_true, reachOf, Set.mem_ofPred_eq, List.length_append,
        List.length_singleton]
      constructor
      · rintro ⟨v, hv, hw⟩
        rcases hv with rfl | ⟨i, a, hi1, hi2, hia, rfl⟩ | ⟨π, hπ, rfl⟩
        · simp only [succ, Set.mem_ofPred_eq] at hw
          rcases hw with ⟨-, rfl | rfl⟩
          · exact Or.inl rfl
          · exact Or.inr (Or.inl ⟨p.length + 1, b, by omega, le_rfl, by simp, rfl⟩)
        · simp only [succ, Set.mem_ofPred_eq] at hw
          obtain ⟨-, -, -, rfl⟩ := hw
          refine Or.inr (Or.inl ⟨i, a, hi1, by omega, ?_, rfl⟩)
          rw [List.getElem?_append_left (by omega)]
          exact hia
        · simp only [succ, Set.mem_ofPred_eq] at hw
          obtain ⟨-, π', hπ', rfl⟩ := hw
          refine Or.inr (Or.inr ⟨π', ?_, rfl⟩)
          rw [nbits_concat, mem_run_concat]
          exact ⟨π, hπ, hπ'⟩
      · rintro (rfl | ⟨i, a, hi1, hi2, hia, rfl⟩ | ⟨π', hπ', rfl⟩)
        · exact ⟨.t p.length, Or.inl rfl, by simp [succ, hpl]⟩
        · by_cases hip : i ≤ p.length
          · refine ⟨.m i a p.length, Or.inr (Or.inl ⟨i, a, hi1, hip, ?_, rfl⟩), ?_⟩
            · rwa [List.getElem?_append_left (by omega)] at hia
            · simp [succ, hi1, hip, hpl]
          · obtain rfl : i = p.length + 1 := by omega
            simp only [Nat.add_sub_cancel, List.getElem?_concat_length, Option.some.injEq] at hia
            subst hia
            exact ⟨.t p.length, Or.inl rfl, by simp [succ, hpl]⟩
        · rw [nbits_concat, mem_run_concat] at hπ'
          obtain ⟨π, hπ, hπ'⟩ := hπ'
          refine ⟨.ν π p.length, Or.inr (Or.inr ⟨π, hπ, rfl⟩), ?_⟩
          simp only [succ, Set.mem_ofPred_eq]
          exact ⟨hpl, π', hπ', rfl⟩
    · simp only [pstep, hpl, ite_false, reachOf, Set.mem_empty_iff_false, iff_false]
      rintro ⟨v, hv, hw⟩
      rcases hv with rfl | ⟨i, a, hi1, hi2, hia, rfl⟩ | ⟨π, hπ, rfl⟩ <;>
        simp [succ] at hw <;> omega
  | hash =>
    by_cases hpl : p.length = l
    · subst hpl
      simp only [pstep, dite_true, reachOf, List.length_nil, hl, ite_true,
        Set.mem_ofPred_eq]
      constructor
      · rintro ⟨v, hv, hw⟩
        rcases hv with rfl | ⟨i, a, hi1, hi2, hia, rfl⟩ | ⟨π, hπ, rfl⟩
        · simp only [succ, Set.mem_ofPred_eq] at hw
          obtain ⟨-, -, rfl⟩ := hw
          exact Or.inl rfl
        · simp only [succ, Set.mem_ofPred_eq] at hw
          obtain ⟨-, -, -, rfl⟩ := hw
          exact Or.inr (Or.inl ⟨i, a, by omega, by omega, hia, rfl⟩)
        · simp only [succ, Set.mem_ofPred_eq] at hw
          obtain ⟨-, -, π', hπ', rfl⟩ := hw
          refine Or.inr (Or.inr (Or.inr ⟨π', ?_, rfl⟩))
          rw [nword_nil, mem_run_concat]
          exact ⟨π, hπ, hπ'⟩
      · rintro (rfl | ⟨i, a, hi1, hi2, hia, rfl⟩ | ⟨h0, -, -⟩ | ⟨π', hπ', rfl⟩)
        · exact ⟨.t p.length, Or.inl rfl, by simp [succ, hl]⟩
        · refine ⟨.m i a p.length, Or.inr (Or.inl ⟨i, a, by omega, by omega, hia, rfl⟩), ?_⟩
          simp only [succ, Set.mem_ofPred_eq, and_true]
          omega
        · exact absurd h0 (by simp)
        · rw [nword_nil, mem_run_concat] at hπ'
          obtain ⟨π, hπ, hπ'⟩ := hπ'
          refine ⟨.ν π p.length, Or.inr (Or.inr ⟨π, hπ, rfl⟩), ?_⟩
          simp [succ, hl, hπ']
    · simp only [pstep, hpl, dite_false, reachOf, Set.mem_empty_iff_false, iff_false]
      rintro ⟨v, hv, hw⟩
      rcases hv with rfl | ⟨i, a, hi1, hi2, hia, rfl⟩ | ⟨π, hπ, rfl⟩ <;>
        simp [succ] at hw <;> omega
  | bang =>
    simp only [pstep, reachOf, Set.mem_empty_iff_false, iff_false]
    rintro ⟨v, hv, hw⟩
    rcases hv with rfl | ⟨i, a, hi1, hi2, hia, rfl⟩ | ⟨π, hπ, rfl⟩ <;> simp [succ] at hw
  | dollar c =>
    by_cases hp0 : p = []
    · subst hp0
      simp only [pstep, hl, and_self, ite_true, reachOf, Set.mem_ofPred_eq, List.length_nil]
      constructor
      · rintro ⟨v, hv, hw⟩
        rcases hv with rfl | ⟨i, a, hi1, hi2, hia, rfl⟩ | ⟨π, hπ, rfl⟩
        · simp only [succ, Set.mem_ofPred_eq] at hw
          obtain ⟨-, -, rfl⟩ := hw
          exact Or.inl rfl
        · omega
        · simp [succ] at hw
      · rintro (rfl | ⟨i, a, hi1, hi2, -, -⟩)
        · exact ⟨.t 0, Or.inl rfl, by simp [succ, hl]⟩
        · omega
    · simp only [pstep, hp0, false_and, ite_false, reachOf, Set.mem_empty_iff_false, iff_false]
      rintro ⟨v, hv, hw⟩
      have hp1 : p.length ≠ 0 := fun h => hp0 (List.length_eq_zero_iff.mp h)
      rcases hv with rfl | ⟨i, a, hi1, hi2, hia, rfl⟩ | ⟨π, hπ, rfl⟩ <;> simp [succ] at hw
      exact hp0 hw.1
  | sigma i' =>
    by_cases hi : i'.val < p.length
    · simp only [pstep, hi, dite_true, reachOf, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨v, hv, hw⟩
        rcases hv with rfl | ⟨i, a, hi1, hi2, hia, rfl⟩ | ⟨π, hπ, rfl⟩
        · simp [succ] at hw
        · simp only [succ, Set.mem_ofPred_eq] at hw
          obtain ⟨-, -, -, hii, rfl⟩ := hw
          subst hii
          simp only [Nat.add_sub_cancel, List.getElem?_eq_getElem hi, Option.some.injEq] at hia
          rw [hia]
        · simp [succ] at hw
      · rintro rfl
        refine ⟨.m (i'.val + 1) p[i'.val] p.length,
          Or.inr (Or.inl ⟨i'.val + 1, p[i'.val], by omega, by omega, by simp, rfl⟩), ?_⟩
        simp only [succ, Set.mem_ofPred_eq, true_and, and_true]
        omega
    · simp only [pstep, hi, dite_false, reachOf, Set.mem_empty_iff_false, iff_false]
      rintro ⟨v, hv, hw⟩
      rcases hv with rfl | ⟨i, a, hi1, hi2, hia, rfl⟩ | ⟨π, hπ, rfl⟩ <;> simp [succ] at hw
      omega

theorem post_query (a : Bool) (y : Obs l) :
    (filterF N l).post (reachOf N l (.query a)) y = reachOf N l (pstep (.query a) y) := by
  ext w
  rw [mem_post_iff]
  cases y <;> simp [reachOf, pstep, succ]

theorem post_sink (c : Fin 3) (y : Obs l) :
    (filterF N l).post (reachOf N l (.sink c)) y = reachOf N l (pstep (.sink c) y) := by
  ext w
  rw [mem_post_iff]
  cases y <;> simp [reachOf, pstep, succ]

theorem post_dead (y : Obs l) :
    (filterF N l).post (reachOf N l .dead) y = reachOf N l (pstep .dead y) := by
  ext w
  rw [mem_post_iff]
  cases y <;> simp [reachOf, pstep]

theorem post_cls (c : Fin 3) (q : List Bool) (hq : q.length < l) (y : Obs l) :
    (filterF N l).post (reachOf N l (.cls c q)) y = reachOf N l (pstep (.cls c q) y) := by
  ext w
  rw [mem_post_iff]
  cases y with
  | bit b =>
    by_cases hql : q.length + 1 < l
    · simp only [pstep, hql, ite_true, reachOf, Set.mem_ofPred_eq, List.length_append,
        List.length_singleton]
      constructor
      · rintro ⟨v, hv, hw⟩
        rcases hv with rfl | ⟨i, a, hi1, hi2, hia, rfl⟩
        · simp only [succ, Set.mem_ofPred_eq] at hw
          rcases hw with ⟨-, rfl | rfl⟩
          · exact Or.inl rfl
          · exact Or.inr ⟨q.length + 1, b, by omega, le_rfl, by simp, rfl⟩
        · simp only [succ, Set.mem_ofPred_eq] at hw
          obtain ⟨-, -, -, rfl⟩ := hw
          refine Or.inr ⟨i, a, hi1, by omega, ?_, rfl⟩
          rw [List.getElem?_append_left (by omega)]
          exact hia
      · rintro (rfl | ⟨i, a, hi1, hi2, hia, rfl⟩)
        · exact ⟨.r c q.length, Or.inl rfl, by simp [succ, hql]⟩
        · by_cases hiq : i ≤ q.length
          · refine ⟨.mc c i a q.length, Or.inr ⟨i, a, hi1, hiq, ?_, rfl⟩, ?_⟩
            · rwa [List.getElem?_append_left (by omega)] at hia
            · simp [succ, hi1, hiq, hql]
          · obtain rfl : i = q.length + 1 := by omega
            simp only [Nat.add_sub_cancel, List.getElem?_concat_length, Option.some.injEq] at hia
            subst hia
            exact ⟨.r c q.length, Or.inl rfl, by simp [succ, hql]⟩
    · simp only [pstep, hql, ite_false, reachOf, Set.mem_empty_iff_false, iff_false]
      rintro ⟨v, hv, hw⟩
      rcases hv with rfl | ⟨i, a, hi1, hi2, hia, rfl⟩ <;> simp [succ] at hw <;> omega
  | sigma i' =>
    by_cases hi : i'.val < q.length
    · simp only [pstep, hi, dite_true, reachOf, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨v, hv, hw⟩
        rcases hv with rfl | ⟨i, a, hi1, hi2, hia, rfl⟩
        · simp [succ] at hw
        · simp only [succ, Set.mem_ofPred_eq] at hw
          obtain ⟨-, -, -, hii, rfl⟩ := hw
          subst hii
          simp only [Nat.add_sub_cancel, List.getElem?_eq_getElem hi, Option.some.injEq] at hia
          rw [hia]
      · rintro rfl
        refine ⟨.mc c (i'.val + 1) q[i'.val] q.length,
          Or.inr ⟨i'.val + 1, q[i'.val], by omega, by omega, by simp, rfl⟩, ?_⟩
        simp only [succ, Set.mem_ofPred_eq, true_and, and_true]
        omega
    · simp only [pstep, hi, dite_false, reachOf, Set.mem_empty_iff_false, iff_false]
      rintro ⟨v, hv, hw⟩
      rcases hv with rfl | ⟨i, a, hi1, hi2, hia, rfl⟩ <;> simp [succ] at hw
      omega
  | bang =>
    simp only [pstep, reachOf, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨v, hv, hw⟩
      rcases hv with rfl | ⟨i, a, hi1, hi2, hia, rfl⟩
      · simp only [succ, Set.mem_ofPred_eq] at hw
        exact hw.2
      · simp [succ] at hw
    · rintro rfl
      exact ⟨.r c q.length, Or.inl rfl, by simp [succ, hq]⟩
  | hash =>
    simp only [pstep, reachOf, Set.mem_empty_iff_false, iff_false]
    rintro ⟨v, hv, hw⟩
    rcases hv with rfl | ⟨i, a, hi1, hi2, hia, rfl⟩ <;> simp [succ] at hw
  | dollar c' =>
    simp only [pstep, reachOf, Set.mem_empty_iff_false, iff_false]
    rintro ⟨v, hv, hw⟩
    rcases hv with rfl | ⟨i, a, hi1, hi2, hia, rfl⟩ <;> simp [succ] at hw

theorem post_post (u : Addr l) (q : List Bool) (hq : q.length ≤ l) (y : Obs l) :
    (filterF N l).post (reachOf N l (.post u q)) y = reachOf N l (pstep (.post u q) y) := by
  ext w
  rw [mem_post_iff]
  have hu := u.2
  by_cases hql : q.length < l
  · cases y with
    | bit b =>
      have hfs := f_step (u := u.1) (q := q) (b := b) (by omega)
      by_cases hql1 : q.length + 1 < l
      · simp only [pstep, hql, ite_true, reachOf, Set.mem_ofPred_eq, List.length_append,
          List.length_singleton, hql1]
        constructor
        · rintro ⟨v, hv, hw⟩
          rcases hv with rfl | ⟨i, a, hi1, hi2, hia, rfl⟩ | ⟨h1, h2, rfl⟩ | ⟨π, hπ, rfl⟩
          · simp only [succ, Set.mem_ofPred_eq] at hw
            exact Or.inl hw.2
          · simp only [succ, Set.mem_ofPred_eq] at hw
            rcases hw with ⟨-, h3, rfl⟩ | ⟨hb, -, -, rfl, rfl⟩ | ⟨-, -, -, h4, -⟩
            · exact Or.inr (Or.inl ⟨i, a, h3, hi2, hia, rfl⟩)
            · refine Or.inr (Or.inr (Or.inl ⟨by omega, hfs.mp (Or.inl ⟨a, ?_, hb⟩), rfl⟩))
              simpa using hia
            · omega
          · simp only [succ, Set.mem_ofPred_eq] at hw
            rcases hw with ⟨-, -, rfl⟩ | ⟨-, h4, -⟩
            · exact Or.inr (Or.inr (Or.inl ⟨by omega, hfs.mp (Or.inr ⟨h1, h2⟩), rfl⟩))
            · omega
          · simp only [succ, Set.mem_ofPred_eq] at hw
            rcases hw with ⟨-, π', hπ', rfl⟩ | ⟨-, h4, -⟩
            · refine Or.inr (Or.inr (Or.inr ⟨π', ?_, rfl⟩))
              rw [nword_concat, mem_run_concat]
              exact ⟨π, hπ, hπ'⟩
            · omega
        · rintro (rfl | ⟨i, a, hi1, hi2, hia, rfl⟩ | ⟨-, hne, rfl⟩ | ⟨π', hπ', rfl⟩)
          · exact ⟨.w q.length, Or.inl rfl, by simp [succ, hql1]⟩
          · exact ⟨.g i a q.length, Or.inr (Or.inl ⟨i, a, by omega, hi2, hia, rfl⟩),
              by simp [succ, hi2, hi1]⟩
          · rcases hfs.mpr hne with ⟨a, ha, hb⟩ | ⟨h1, h2⟩
            · refine ⟨.g (q.length + 1) a q.length,
                Or.inr (Or.inl ⟨q.length + 1, a, by omega, by omega, by simpa using ha, rfl⟩), ?_⟩
              simp only [succ, Set.mem_ofPred_eq]
              exact Or.inr (Or.inl ⟨hb, by omega, hql1, by trivial, by trivial⟩)
            · refine ⟨.f q.length, Or.inr (Or.inr (Or.inl ⟨h1, h2, rfl⟩)), ?_⟩
              simp only [succ, Set.mem_ofPred_eq]
              exact Or.inl ⟨h1, hql1, by trivial⟩
          · rw [nword_concat, mem_run_concat] at hπ'
            obtain ⟨π, hπ, hπ'⟩ := hπ'
            refine ⟨.ν' π q.length, Or.inr (Or.inr (Or.inr ⟨π, hπ, rfl⟩)), ?_⟩
            simp only [succ, Set.mem_ofPred_eq]
            exact Or.inl ⟨hql1, π', hπ', rfl⟩
      · have hql2 : q.length + 1 = l := by omega
        have hut : u.1.take (q.length + 1) = u.1 := List.take_of_length_le (by omega)
        rw [hut] at hfs
        simp only [pstep, hql, ite_true, reachOf, Set.mem_ofPred_eq, List.length_append,
          List.length_singleton, hql1, ite_false]
        constructor
        · rintro ⟨v, hv, hw⟩
          rcases hv with rfl | ⟨i, a, hi1, hi2, hia, rfl⟩ | ⟨h1, h2, rfl⟩ | ⟨π, hπ, rfl⟩
          · simp only [succ, Set.mem_ofPred_eq] at hw
            omega
          · simp only [succ, Set.mem_ofPred_eq] at hw
            rcases hw with ⟨-, h3, -⟩ | ⟨-, -, h3, h4, -⟩ | ⟨hb, -, rfl, -, rfl⟩
            · omega
            · omega
            · refine Or.inl ⟨hfs.mp (Or.inl ⟨a, ?_, hb⟩), rfl⟩
              rw [← hia]
              congr 1
              omega
          · simp only [succ, Set.mem_ofPred_eq] at hw
            rcases hw with ⟨-, h4, -⟩ | ⟨-, -, rfl⟩
            · omega
            · exact Or.inl ⟨hfs.mp (Or.inr ⟨h1, h2⟩), rfl⟩
          · simp only [succ, Set.mem_ofPred_eq] at hw
            rcases hw with ⟨h4, -⟩ | ⟨-, -, ⟨π'', hπ''⟩, rfl⟩
            · omega
            · refine Or.inr ⟨⟨π'', ?_, hπ''.2⟩, rfl⟩
              rw [nword_concat, mem_run_concat]
              exact ⟨π, hπ, hπ''.1⟩
        · rintro (⟨hne, rfl⟩ | ⟨⟨π'', hπ'', hfin⟩, rfl⟩)
          · rcases hfs.mpr hne with ⟨a, ha, hb⟩ | ⟨h1, h2⟩
            · refine ⟨.g l a q.length,
                Or.inr (Or.inl ⟨l, a, by omega, le_rfl, ?_, rfl⟩), ?_⟩
              · rw [← ha]
                congr 1
                omega
              · simp only [succ, Set.mem_ofPred_eq]
                exact Or.inr (Or.inr ⟨hb, by omega, by trivial, hql2, by trivial⟩)
            · refine ⟨.f q.length, Or.inr (Or.inr (Or.inl ⟨h1, h2, rfl⟩)), ?_⟩
              simp only [succ, Set.mem_ofPred_eq]
              exact Or.inr ⟨by omega, hql2, by trivial⟩
          · rw [nword_concat, mem_run_concat] at hπ''
            obtain ⟨π, hπ, hπ''⟩ := hπ''
            refine ⟨.ν' π q.length, Or.inr (Or.inr (Or.inr ⟨π, hπ, rfl⟩)), ?_⟩
            simp only [succ, Set.mem_ofPred_eq]
            exact Or.inr ⟨by omega, hql2, ⟨π'', hπ'', hfin⟩, by trivial⟩
    | _ =>
      simp only [pstep, reachOf, hql, ite_true, Set.mem_empty_iff_false, iff_false]
      rintro ⟨v, hv, hw⟩
      rcases hv with rfl | ⟨i, a, hi1, hi2, hia, rfl⟩ | ⟨h1, h2, rfl⟩ | ⟨π, hπ, rfl⟩ <;>
        simp [succ] at hw
  · simp only [reachOf, hql, ite_false, Set.mem_ofPred_eq]
    have hpd : pstep (PSt.post u q) y = .dead := by
      cases y <;> simp [pstep, hql]
    rw [hpd]
    simp only [Set.mem_empty_iff_false, iff_false]
    rintro ⟨v, hv, hw⟩
    rcases hv with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> cases y <;> simp [succ] at hw

theorem post_reachOf (hl : 0 < l) (st : PSt l) (hst : st.Valid) (y : Obs l) :
    (filterF N l).post (reachOf N l st) y = reachOf N l (pstep st y) := by
  cases st with
  | addr p => exact post_addr hl p hst y
  | query a => exact post_query a y
  | cls c q => exact post_cls c q hst y
  | sink c => exact post_sink c y
  | post u q => exact post_post u q hst y
  | dead => exact post_dead y

/-- **Lemma "reached sets" (R1)–(R7).** For `ℓ ≥ 1`, the set `V_F(s)` of vertices of `F`
reached by `s` is `reachOf (parse s)`. -/
theorem reach_eq (hl : 0 < l) (s : List (Obs l)) :
    (filterF N l).reach s = reachOf N l (parse s) := by
  induction s using List.reverseRecOn with
  | nil =>
    ext v
    simp only [Filter.reach_nil, filterF, parse, List.foldl_nil, reachOf, List.length_nil,
      Set.mem_ofPred_eq, nbits, List.map_nil, NFA.run_nil]
    constructor
    · rintro (rfl | h)
      · exact Or.inl rfl
      · exact Or.inr (Or.inr h)
    · rintro (rfl | ⟨i, a, hi1, hi2, -⟩ | h)
      · exact Or.inl rfl
      · omega
      · exact Or.inr h
  | append_singleton s y ih =>
    rw [Filter.reach_concat, ih, parse_concat, post_reachOf hl _ (valid_parse s)]

theorem reachOf_dead : reachOf N l .dead = ∅ := rfl

/-- Every non-crashing parser state has a non-empty reached set, provided `𝒩` is
`ℓ`-reflexive (needed only for the strings `u # u`). -/
theorem reachOf_nonempty (hrefl : N.Reflexive l) {st : PSt l} (hd : st ≠ .dead) :
    (reachOf N l st).Nonempty := by
  cases st with
  | addr p => exact ⟨.t p.length, Or.inl rfl⟩
  | query a => exact ⟨.o a, rfl⟩
  | cls c q => exact ⟨.r c q.length, Or.inl rfl⟩
  | sink c => exact ⟨.h c, rfl⟩
  | post u q =>
    by_cases hq : q.length < l
    · exact ⟨.w q.length, by simp only [reachOf, hq, ite_true]; exact Or.inl rfl⟩
    · by_cases hqu : q = u.1
      · refine ⟨.o true, ?_⟩
        simp only [reachOf, hq, ite_false, Set.mem_ofPred_eq]
        refine Or.inr ⟨?_, by trivial⟩
        subst hqu
        exact hrefl u
      · exact ⟨.o false, by simp only [reachOf, hq, ite_false]; exact Or.inl ⟨hqu, rfl⟩⟩
  | dead => exact absurd rfl hd

/-- The colours of a reached set are the outputs of the table. -/
theorem colours_reachOf {st : PSt l} (hst : st.Valid) {O : Set Color}
    (hO : pout (accN N) st = some O) : {o | ∃ v ∈ reachOf N l st, o ∈ ({v.col} : Set Color)} = O := by
  ext o
  simp only [Set.mem_singleton_iff, Set.mem_ofPred_eq]
  cases st with
  | addr p =>
    simp only [pout, Option.some.injEq] at hO
    subst hO
    simp only [Set.mem_singleton_iff]
    constructor
    · rintro ⟨v, hv, rfl⟩
      rcases hv with rfl | ⟨i, a, -, -, -, rfl⟩ | ⟨π, -, rfl⟩ <;> rfl
    · rintro rfl
      exact ⟨.t p.length, Or.inl rfl, rfl⟩
  | query a =>
    simp only [pout, Option.some.injEq] at hO
    subst hO
    simp only [Set.mem_singleton_iff]
    constructor
    · rintro ⟨v, rfl, rfl⟩; rfl
    · rintro rfl; exact ⟨.o a, rfl, rfl⟩
  | cls c q =>
    simp only [pout, Option.some.injEq] at hO
    subst hO
    simp only [Set.mem_singleton_iff]
    constructor
    · rintro ⟨v, hv, rfl⟩
      rcases hv with rfl | ⟨i, a, -, -, -, rfl⟩ <;> rfl
    · rintro rfl
      exact ⟨.r c q.length, Or.inl rfl, rfl⟩
  | sink c =>
    simp only [pout, Option.some.injEq] at hO
    subst hO
    simp only [Set.mem_singleton_iff]
    constructor
    · rintro ⟨v, rfl, rfl⟩; rfl
    · rintro rfl; exact ⟨.h c, rfl, rfl⟩
  | post u q =>
    by_cases hq : q.length < l
    · have hq' : q.length ≠ l := by omega
      simp only [pout, hq', dite_false, Option.some.injEq] at hO
      subst hO
      simp only [reachOf, hq, ite_true, Set.mem_singleton_iff, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨v, hv, rfl⟩
        rcases hv with rfl | ⟨i, a, -, -, -, rfl⟩ | ⟨-, -, rfl⟩ | ⟨π, -, rfl⟩ <;> rfl
      · rintro rfl
        exact ⟨.w q.length, Or.inl rfl, rfl⟩
    · have hq' : q.length = l := by simp only [PSt.Valid] at hst; omega
      simp only [pout, hq', dite_true, Option.some.injEq] at hO
      subst hO
      simp only [reachOf, hq, ite_false, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨v, hv, rfl⟩
        rcases hv with ⟨hne, rfl⟩ | ⟨hacc, rfl⟩
        · exact Or.inr ⟨rfl, fun h => hne (congrArg Subtype.val h)⟩
        · exact Or.inl ⟨rfl, hacc⟩
      · rintro (⟨rfl, hacc⟩ | ⟨rfl, hne⟩)
        · exact ⟨.o true, Or.inr ⟨hacc, rfl⟩, rfl⟩
        · exact ⟨.o false, Or.inl ⟨fun h => hne (Subtype.ext h), rfl⟩, rfl⟩
  | dead => simp [pout] at hO

/-- **Lemma "output table".** For `ℓ ≥ 1` and an `ℓ`-reflexive NFA `𝒩`, the filter `F` of the
Construction has exactly the specification of the output table (rows S1–S7) with
`acc u x := (u # x ∈ L(𝒩))`: `L_I(F)` is the union of the rows and `C(F, s)` is the listed
output. -/
theorem filterF_toSpec (hl : 0 < l) (hrefl : N.Reflexive l) :
    (filterF N l).toSpec = tableSpec (accN N) := by
  apply Spec.ext'
  · ext s
    change ((filterF N l).reach s).Nonempty ↔ ∃ O, Row (accN N) s O
    simp only [reach_eq hl, row_iff]
    constructor
    · intro hne
      have hd : parse s ≠ .dead := by
        intro hd
        rw [hd, reachOf_dead] at hne
        exact Set.not_nonempty_empty hne
      exact pout_isSome hd
    · rintro ⟨O, hO⟩
      have hd : parse s ≠ .dead := by
        intro hd
        rw [hd] at hO
        simp [pout] at hO
      exact reachOf_nonempty hrefl hd
  · funext s
    change {o | ∃ v ∈ (filterF N l).reach s, o ∈ ({v.col} : Set Color)} =
      {o | ∃ O, Row (accN N) s O ∧ o ∈ O}
    rw [reach_eq hl]
    by_cases hd : parse s = .dead
    · ext o
      simp only [hd, reachOf_dead, Set.mem_empty_iff_false, false_and, exists_false,
        Set.mem_ofPred_eq, false_iff, not_exists, not_and]
      intro O hO
      rw [row_iff, hd] at hO
      simp [pout] at hO
    · obtain ⟨O, hO⟩ := pout_isSome (acc := accN N) hd
      rw [colours_reachOf (valid_parse s) hO]
      ext o
      simp only [Set.mem_ofPred_eq]
      constructor
      · intro ho
        exact ⟨O, row_of_pout_parse hO, ho⟩
      · rintro ⟨O', hO', ho⟩
        rw [row_iff, hO] at hO'
        rwa [Option.some.inj hO']

/-- **Theorem "reduction" of the note (for the explicit filter `F` of the Construction).**
For every `ℓ ≥ 1` and every `ℓ`-reflexive NFA `𝒩`: `(F, 5 · 2^ℓ + 1)` is a YES instance of
PFDM-DEC iff the conflict relation `E_𝒩 = {(u, v) | u # v ∉ L(𝒩)}` has a proper 3-colouring. -/
theorem reduction_correct (hl : 0 < l) (N : NFA Q) (hrefl : N.Reflexive l) :
    PFDMDec (filterF N l).toSpec (5 * 2 ^ l + 1) ↔
      ∃ χ : Addr l → Fin 3, ∀ u v, ¬ N.Accepts (nword u.1 v.1) → χ u ≠ χ v := by
  rw [filterF_toSpec hl hrefl]
  exact core_theorem hl (accN N)

/-- The minimum size of a deterministic output simulator of `F` is at least `k = 5 · 2^ℓ + 1`,
exactly `k` on YES instances, and at least `k + 1` on NO instances. -/
theorem reduction_min_size (hl : 0 < l) (N : NFA Q) (hrefl : N.Reflexive l) :
    (∀ (V' : Type u) [Fintype V'] (F' : Filter V' (Obs l) Color), F'.IsDeterministic →
        F'.OutputSimulates (filterF N l) →
        5 * 2 ^ l + 1 ≤ Fintype.card V' ∧
          ((¬ ∃ χ : Addr l → Fin 3, ∀ u v, ¬ N.Accepts (nword u.1 v.1) → χ u ≠ χ v) →
            5 * 2 ^ l + 1 + 1 ≤ Fintype.card V')) ∧
    ((∃ χ : Addr l → Fin 3, ∀ u v, ¬ N.Accepts (nword u.1 v.1) → χ u ≠ χ v) →
      ∃ (V' : Type) (_ : Fintype V') (F' : Filter V' (Obs l) Color),
        F'.IsDeterministic ∧ Fintype.card V' = 5 * 2 ^ l + 1 ∧
          F'.OutputSimulates (filterF N l)) := by
  refine ⟨fun V' _ F' hdet hsim => ?_, fun ⟨χ, hχ⟩ => ?_⟩
  · rw [Filter.outputSimulates_iff_simulates_toSpec, filterF_toSpec hl hrefl] at hsim
    exact min_size hl (accN N) hdet hsim
  · obtain ⟨V', hV', F', hdet, hcard, hsim⟩ := exists_simulator_card_eq hl (accN N) χ hχ
    refine ⟨V', hV', F', hdet, hcard, ?_⟩
    rw [Filter.outputSimulates_iff_simulates_toSpec, filterF_toSpec hl hrefl]
    exact hsim

/-! ### The finite filter: restriction to the vertices of the Construction -/

theorem tr_valid {v w : FV Q} {y : Obs l} (h : Tr l N v y w) : w.Valid l := by
  cases h <;> simp only [FV.Valid] at * <;> omega

theorem V0_valid {v : FV Q} (h : v ∈ (filterF N l).V0) : v.Valid l := by
  rcases h with rfl | ⟨π, -, rfl⟩ <;> simp [FV.Valid]

/-- The filter `F` of the Construction on its (finitely many, if `Q` is finite) vertices
`t_j, m_{i,a,j}, ν_{π,j}, r^c_j, m^c_{i,a,j}, w_j, g_{i,a,j}, f_j, ν'_{π,j}, o_a, h_c` in the
index ranges of the paper. -/
def filterFin (N : NFA Q) (l : ℕ) : Filter {v : FV Q // v.Valid l} (Obs l) Color :=
  (filterF N l).restrict (FV.Valid l)

theorem filterFin_toSpec : (filterFin N l).toSpec = (filterF N l).toSpec :=
  Filter.restrict_toSpec (fun _ h => V0_valid h) (fun _ _ _ h _ => tr_valid h)

/-- An injective code of the valid vertices into a finite type. -/
def FV.code (l : ℕ) : {v : FV Q // v.Valid l} →
    Fin 11 × Fin (l + 1) × Bool × Fin (l + 1) × Fin 3 × Option Q
  | ⟨.t j, hv⟩ => (0, 0, false, ⟨j, by simp only [FV.Valid] at hv; omega⟩, 0, none)
  | ⟨.m i a j, hv⟩ => (1, ⟨i, by simp only [FV.Valid] at hv; omega⟩, a,
      ⟨j, by simp only [FV.Valid] at hv; omega⟩, 0, none)
  | ⟨.ν π j, hv⟩ => (2, 0, false, ⟨j, by simp only [FV.Valid] at hv; omega⟩, 0, some π)
  | ⟨.r c j, hv⟩ => (3, 0, false, ⟨j, by simp only [FV.Valid] at hv; omega⟩, c, none)
  | ⟨.mc c i a j, hv⟩ => (4, ⟨i, by simp only [FV.Valid] at hv; omega⟩, a,
      ⟨j, by simp only [FV.Valid] at hv; omega⟩, c, none)
  | ⟨.w j, hv⟩ => (5, 0, false, ⟨j, by simp only [FV.Valid] at hv; omega⟩, 0, none)
  | ⟨.g i a j, hv⟩ => (6, ⟨i, by simp only [FV.Valid] at hv; omega⟩, a,
      ⟨j, by simp only [FV.Valid] at hv; omega⟩, 0, none)
  | ⟨.f j, hv⟩ => (7, 0, false, ⟨j, by simp only [FV.Valid] at hv; omega⟩, 0, none)
  | ⟨.ν' π j, hv⟩ => (8, 0, false, ⟨j, by simp only [FV.Valid] at hv; omega⟩, 0, some π)
  | ⟨FV.o a, _⟩ => (9, 0, a, 0, 0, none)
  | ⟨FV.h c, _⟩ => (10, 0, false, 0, c, none)

/-- A decoding of the code of `FV.code`. -/
def FV.decode (l : ℕ) : Fin 11 × Fin (l + 1) × Bool × Fin (l + 1) × Fin 3 × Option Q →
    Option (FV Q)
  | (k, i, a, j, c, oq) =>
    match k.val, oq with
    | 0, _ => some (.t j)
    | 1, _ => some (.m i a j)
    | 2, some π => some (.ν π j)
    | 3, _ => some (.r c j)
    | 4, _ => some (.mc c i a j)
    | 5, _ => some (.w j)
    | 6, _ => some (.g i a j)
    | 7, _ => some (.f j)
    | 8, some π => some (.ν' π j)
    | 9, _ => some (.o a)
    | 10, _ => some (.h c)
    | _, _ => none

theorem FV.decode_code (l : ℕ) (v : {v : FV Q // v.Valid l}) :
    FV.decode l (FV.code l v) = some v.1 := by
  rcases v with ⟨v, hv⟩
  cases v <;> rfl

theorem FV.code_injective (l : ℕ) : Function.Injective (FV.code (Q := Q) l) := by
  intro v w h
  apply Subtype.ext
  apply Option.some.inj
  rw [← FV.decode_code l v, ← FV.decode_code l w, h]

/-- The filter of the Construction has finitely many vertices when `Q` is finite. -/
instance FV.finite_valid [Finite Q] (l : ℕ) : Finite {v : FV Q // v.Valid l} := by
  have := Fintype.ofFinite Q
  exact Finite.of_injective _ (FV.code_injective l)

/-- **Main reduction, finite form.** For every `ℓ ≥ 1` and every `ℓ`-reflexive NFA `𝒩`
(with finitely many states), the finite filter `F` of the Construction satisfies:
`(F, 5 · 2^ℓ + 1) ∈ PFDM-DEC` iff the conflict relation of `𝒩` has a proper 3-colouring. -/
theorem reduction_correct_fin (hl : 0 < l) (N : NFA Q) (hrefl : N.Reflexive l) :
    PFDMDec (filterFin N l).toSpec (5 * 2 ^ l + 1) ↔
      ∃ χ : Addr l → Fin 3, ∀ u v, ¬ N.Accepts (nword u.1 v.1) → χ u ≠ χ v := by
  rw [filterFin_toSpec]
  exact reduction_correct hl N hrefl

/-! ### The filter `F` of the Construction with its finite colour set -/

/-- The colour of a valid vertex, in the finite colour set `CF ℓ`. -/
def FV.colFin : {v : FV Q // v.Valid l} → CF l
  | ⟨.t j, hv⟩ => .d ⟨j, by simp only [FV.Valid] at hv; omega⟩
  | ⟨.m _ _ j, hv⟩ => .d ⟨j, by simp only [FV.Valid] at hv; omega⟩
  | ⟨.ν _ j, hv⟩ => .d ⟨j, by simp only [FV.Valid] at hv; omega⟩
  | ⟨.r _ j, hv⟩ => .e ⟨j, by simp only [FV.Valid] at hv; omega⟩
  | ⟨.mc _ _ _ j, hv⟩ => .e ⟨j, by simp only [FV.Valid] at hv; omega⟩
  | ⟨.w j, hv⟩ => .e ⟨j, by simp only [FV.Valid] at hv; omega⟩
  | ⟨.g _ _ j, hv⟩ => .e ⟨j, by simp only [FV.Valid] at hv; omega⟩
  | ⟨.f j, hv⟩ => .e ⟨j, by simp only [FV.Valid] at hv; omega⟩
  | ⟨.ν' _ j, hv⟩ => .e ⟨j, by simp only [FV.Valid] at hv; omega⟩
  | ⟨FV.o a, _⟩ => .b a
  | ⟨FV.h c, _⟩ => .eta c

theorem FV.toColor_colFin (v : {v : FV Q // v.Valid l}) : (FV.colFin v).toColor = v.1.col := by
  rcases v with ⟨v, hv⟩
  cases v <;> rfl

/-- **The filter `F` of the Construction**, exactly as in the paper: the vertices
`t_j, m_{i,a,j}, ν_{π,j}, r^c_j, m^c_{i,a,j}, w_j, g_{i,a,j}, f_j, ν'_{π,j}, o_a, h_c` in their
index ranges (finitely many if `Q` is finite, `FV.finite_valid`), the `ℓ + 7` observations
`Obs ℓ` (`Obs.card`), the `2ℓ + 6` colours `CF ℓ` (`CF.card`), initial vertices
`{t_0} ∪ {ν_{π,0} : π ∈ I}`, and transitions (T1)–(T13). -/
def theFilter (N : NFA Q) (l : ℕ) : Filter {v : FV Q // v.Valid l} (Obs l) (CF l) where
  V0 := (filterFin N l).V0
  τ := (filterFin N l).τ
  c v := {FV.colFin v}
  c_nonempty _ := Set.singleton_nonempty _

theorem theFilter_toSpec : (theFilter N l).toSpec = (filterFin N l).toSpec.comap CF.toColor := by
  have hr := Filter.reach_congr (F := theFilter N l) (G' := filterFin N l) rfl rfl
  apply Spec.ext'
  · ext s
    change ((theFilter N l).reach s).Nonempty ↔ ((filterFin N l).reach s).Nonempty
    rw [hr]
  · funext s
    ext o
    change (∃ v ∈ (theFilter N l).reach s, o ∈ ({FV.colFin v} : Set (CF l))) ↔
      ∃ v ∈ (filterFin N l).reach s, CF.toColor o ∈ ({v.1.col} : Set Color)
    rw [hr]
    simp only [Set.mem_singleton_iff]
    constructor
    · rintro ⟨v, hv, rfl⟩
      exact ⟨v, hv, FV.toColor_colFin v⟩
    · rintro ⟨v, hv, h⟩
      exact ⟨v, hv, CF.toColor_injective (h.trans (FV.toColor_colFin v).symm)⟩

theorem theFilter_out_range (hl : 0 < l) (hrefl : N.Reflexive l) :
    ∀ s ∈ (filterFin N l).toSpec.L,
      (filterFin N l).toSpec.out s ⊆ Set.range (CF.toColor (l := l)) := by
  rw [filterFin_toSpec, filterF_toSpec hl hrefl]
  exact tableSpec_out_range _

/-- **Main reduction (Theorem "reduction" of the note).** For every `ℓ ≥ 1` and every
`ℓ`-reflexive NFA `𝒩` over `{0, 1, #}`, the filter `F` of the Construction satisfies:
`(F, 5 · 2^ℓ + 1)` is a YES instance of PFDM-DEC iff `(𝒩, ℓ)` has a proper 3-colouring,
i.e. a map `χ : {0,1}^ℓ → [3]` with `χ(u) ≠ χ(v)` whenever `u # v ∉ L(𝒩)`. -/
theorem main_reduction (hl : 0 < l) (N : NFA Q) (hrefl : N.Reflexive l) :
    PFDMDec (theFilter N l).toSpec (5 * 2 ^ l + 1) ↔
      ∃ χ : Addr l → Fin 3, ∀ u v, ¬ N.Accepts (nword u.1 v.1) → χ u ≠ χ v := by
  rw [theFilter_toSpec, pfdmDec_comap_iff _ _ (theFilter_out_range hl hrefl), filterFin_toSpec]
  exact reduction_correct hl N hrefl

/-- **Minimum simulator size for the filter of the Construction.** Every deterministic output
simulator of `F` has at least `k = 5 · 2^ℓ + 1` states, and at least `k + 1` on NO instances;
on YES instances there is one with exactly `k` states. -/
theorem main_min_size (hl : 0 < l) (N : NFA Q) (hrefl : N.Reflexive l) :
    (∀ (V' : Type u) [Fintype V'] (F' : Filter V' (Obs l) (CF l)), F'.IsDeterministic →
        F'.OutputSimulates (theFilter N l) →
        5 * 2 ^ l + 1 ≤ Fintype.card V' ∧
          ((¬ ∃ χ : Addr l → Fin 3, ∀ u v, ¬ N.Accepts (nword u.1 v.1) → χ u ≠ χ v) →
            5 * 2 ^ l + 1 + 1 ≤ Fintype.card V')) ∧
    ((∃ χ : Addr l → Fin 3, ∀ u v, ¬ N.Accepts (nword u.1 v.1) → χ u ≠ χ v) →
      ∃ (V' : Type) (_ : Fintype V') (F' : Filter V' (Obs l) (CF l)),
        F'.IsDeterministic ∧ Fintype.card V' = 5 * 2 ^ l + 1 ∧
          F'.OutputSimulates (theFilter N l)) := by
  obtain ⟨hlow, hex⟩ := reduction_min_size hl N hrefl
  refine ⟨fun V' _ F' hdet hsim => ?_, fun hχ => ?_⟩
  · rw [Filter.outputSimulates_iff_simulates_toSpec, theFilter_toSpec] at hsim
    have h2 := hsim.mapColor
    rw [filterFin_toSpec] at h2
    exact hlow V' (F'.mapColor CF.toColor) hdet h2
  · obtain ⟨V', hV', F', hdet, hcard, hsim⟩ := hex hχ
    refine ⟨V', hV', F'.pullColor CF.toColor (.b false), hdet, hcard, ?_⟩
    rw [Filter.outputSimulates_iff_simulates_toSpec, theFilter_toSpec]
    rw [Filter.outputSimulates_iff_simulates_toSpec, ← filterFin_toSpec] at hsim
    exact hsim.pullColor _ (theFilter_out_range hl hrefl)

end Pfdm
