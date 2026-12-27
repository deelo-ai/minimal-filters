import SSOCover
import SubcubeCore

/-!
# Theorem B, part 1: the filter `F_N` and its reachable cells

`N` is an NFA over `{0,1,*}` (`Option Bool`, `none = *`); the pattern family is
`𝓕 = {p : Fin m → Option Bool | N accepts p}` (words of length exactly `m`).
`F_N` is the filter of README.md §3 (sso-upper), built literally from these rules
(`D` is the trie depth `n'`):

* prefix phase: clock `clk t →^{0,1,*} clk (t+1)` (`t < m`), `clk m →^# λ 0`, `clk t →^K o₁`;
  NFA copies `z t q` follow `N`; on a letter `a ∈ {0,1}` read at position `t`, `z t q` also
  spawns a token `tok (t+1) q' t a`; tokens follow `N`; a token `tok m q i a` with `q` final
  moves on `#` to the literal `ℓ(0,i,a)`.  (The NFA copies carry their depth `t`, so the filter
  is acyclic whatever `N` is; this is the "layered" case of README.md.)
* trie phase: `ℓ(e,i,b) →^{0,1} ℓ(e+1,i,b)` and `ℓ(e,i,b) →^{q_i} o_b`;
  `λ e →^c λ (e+1)` and `λ e →^c reg(e+1, e, c)`; `λ e →^K o₀`; `λ e →^{κ_{e'}} o_{[e'=e]}`;
  `reg(e,j,c) →^{0,1} reg(e+1,j,c)` and `reg(e,j,c) →^{ρ_j} o_c` (all trie moves need `e < D`).

Colours: every vertex has colour `none` (= g), the sink `o_b` has colour `some b`.

The vertex type uses natural-number depths, so it is formally infinite; only vertices of depth
`≤ m` (prefix) or `≤ D` (trie) are reachable (`reach_pre`, `reach_str`), i.e. the reachable part
is the finite filter of the paper. `PFDMDec` depends only on the specification `F.toSpec`.
-/

namespace ThmB

open Pfdm Pfdm.Filter SubcubeHit

set_option linter.unusedSectionVars false
set_option linter.deprecated false

structure NFA (Q : Type) where
  init : Set Q
  δ : Q → Option Bool → Set Q
  fin : Set Q

variable {Q : Type} (N : NFA Q) (m D : ℕ)

def NFA.step (S : Set Q) (x : Option Bool) : Set Q := {q' | ∃ q ∈ S, q' ∈ N.δ q x}

/-- states reachable from an initial state on `w` -/
def NFA.run (w : List (Option Bool)) : Set Q := w.foldl N.step N.init

lemma NFA.run_snoc (w : List (Option Bool)) (x : Option Bool) :
    N.run (w ++ [x]) = N.step (N.run w) x := by
  simp [NFA.run, List.foldl_append]

def NFA.AccL (w : List (Option Bool)) : Prop := ∃ q ∈ N.run w, q ∈ N.fin

/-- `p ∈ 𝓕`: the pattern `p` of length `m` is accepted. -/
def Acc (p : Fin m → Option Bool) : Prop := N.AccL (List.ofFn p)

inductive Obs (m D : ℕ)
  | s (x : Option Bool)
  | hash
  | K
  | q (i : Fin m)
  | rho (j : Fin D)
  | kap (e : Fin (D + 1))

inductive Vx (Q : Type) (m D : ℕ)
  | clk (t : ℕ)
  | z (t : ℕ) (q : Q)
  | tok (t : ℕ) (q : Q) (i : Fin m) (a : Bool)
  | lam (e : ℕ)
  | lit (e : ℕ) (i : Fin m) (b : Bool)
  | reg (e : ℕ) (j : Fin D) (c : Bool)
  | sink (b : Bool)

open Obs Vx

inductive Step : Vx Q m D → Obs m D → Vx Q m D → Prop
  | clk_s {t : ℕ} (x : Option Bool) : t < m → Step (clk t) (s x) (clk (t + 1))
  | clk_hash : Step (clk m) hash (lam 0)
  | clk_K {t : ℕ} : t ≤ m → Step (clk t) K (sink true)
  | z_s {t : ℕ} {q q' : Q} (x : Option Bool) : t < m → q' ∈ N.δ q x →
      Step (z t q) (s x) (z (t + 1) q')
  | z_tok {t : ℕ} {q q' : Q} (a : Bool) (ht : t < m) : q' ∈ N.δ q (some a) →
      Step (z t q) (s (some a)) (tok (t + 1) q' ⟨t, ht⟩ a)
  | tok_s {t : ℕ} {q q' : Q} {i : Fin m} {a : Bool} (x : Option Bool) : t < m →
      q' ∈ N.δ q x → Step (tok t q i a) (s x) (tok (t + 1) q' i a)
  | tok_hash {q : Q} {i : Fin m} {a : Bool} : q ∈ N.fin → Step (tok m q i a) hash (lit 0 i a)
  | lit_s {e : ℕ} {i : Fin m} {b : Bool} (c : Bool) : e < D →
      Step (lit e i b) (s (some c)) (lit (e + 1) i b)
  | lit_q {e : ℕ} {i : Fin m} {b : Bool} : Step (lit e i b) (q i) (sink b)
  | lam_s {e : ℕ} (c : Bool) : e < D → Step (lam e) (s (some c)) (lam (e + 1))
  | lam_reg {e : ℕ} (c : Bool) (he : e < D) : Step (lam e) (s (some c)) (reg (e + 1) ⟨e, he⟩ c)
  | lam_K {e : ℕ} : Step (lam e) K (sink false)
  | lam_kap {e : ℕ} (e' : Fin (D + 1)) : Step (lam e) (kap e') (sink (decide (e'.val = e)))
  | reg_s {e : ℕ} {j : Fin D} {c : Bool} (c' : Bool) : e < D →
      Step (reg e j c) (s (some c')) (reg (e + 1) j c)
  | reg_rho {e : ℕ} {j : Fin D} {c : Bool} : Step (reg e j c) (rho j) (sink c)

def col : Vx Q m D → Option Bool
  | sink b => some b
  | _ => none

/-- The filter `F_N`. -/
def FB : Filter (Vx Q m D) (Obs m D) (Option Bool) where
  V0 := {u | u = clk 0 ∨ ∃ q ∈ N.init, u = z 0 q}
  τ u w := {y | Step N m D u y w}
  c u := {col m D u}
  c_nonempty u := ⟨_, rfl⟩

variable {N m D}

lemma mem_reach_snoc (w : List (Obs m D)) (y : Obs m D) (u : Vx Q m D) :
    u ∈ (FB N m D).reach (w ++ [y]) ↔ ∃ v ∈ (FB N m D).reach w, Step N m D v y u := by
  rw [reach_concat]; rfl

/-- The prefix cell `S(w)`, `|w| = t`. -/
def PrefC (t : ℕ) (S : Set Q) (w : List (Option Bool)) (u : Vx Q m D) : Prop :=
  u = clk t ∨ (∃ q ∈ S, u = z t q) ∨
    (∃ q ∈ S, ∃ (i : Fin m) (a : Bool), w[i.val]? = some (some a) ∧ u = tok t q i a)

def pre (w : List (Option Bool)) : List (Obs m D) := w.map Obs.s

/-- **Prefix cells.** -/
theorem reach_pre : ∀ (w : List (Option Bool)), w.length ≤ m → ∀ u : Vx Q m D,
    u ∈ (FB N m D).reach (pre w) ↔ PrefC w.length (N.run w) w u := by
  intro w
  induction w using List.reverseRecOn with
  | nil =>
    intro _ u
    simp only [pre, List.map_nil, reach_nil, PrefC, List.length_nil, NFA.run, List.foldl_nil,
      List.getElem?_nil]
    simp [FB]
  | append_singleton w x ih =>
    intro hlen u
    have hw : w.length < m := by simp at hlen; omega
    have ih' := ih hw.le
    simp only [pre, List.map_append, List.map_cons, List.map_nil] at ih' ⊢
    rw [mem_reach_snoc]
    simp only [List.length_append, List.length_cons, List.length_nil, NFA.run_snoc]
    constructor
    · rintro ⟨v, hv, hst⟩
      rcases (ih' v).1 hv with rfl | ⟨q, hq, rfl⟩ | ⟨q, hq, i, a, hi, rfl⟩
      · cases hst; left; rfl
      · cases hst with
        | z_s _ _ hq' => right; left; exact ⟨_, ⟨q, hq, hq'⟩, rfl⟩
        | z_tok a ht hq' =>
          right; right
          refine ⟨_, ⟨q, hq, hq'⟩, _, a, ?_, rfl⟩
          simp
      · cases hst with
        | tok_s _ _ hq' =>
          right; right
          have hi' : i.val < w.length := by
            by_contra hc; push_neg at hc
            rw [List.getElem?_eq_none hc] at hi; exact absurd hi (by simp)
          refine ⟨_, ⟨q, hq, hq'⟩, i, a, ?_, rfl⟩
          rw [List.getElem?_append_left hi']; exact hi
    · rintro (rfl | ⟨q', ⟨q, hq, hq'⟩, rfl⟩ | ⟨q', ⟨q, hq, hq'⟩, i, a, hi, rfl⟩)
      · exact ⟨_, (ih' _).2 (Or.inl rfl), Step.clk_s x hw⟩
      · exact ⟨_, (ih' _).2 (Or.inr (Or.inl ⟨q, hq, rfl⟩)), Step.z_s x hw hq'⟩
      · by_cases hi' : i.val < w.length
        · rw [List.getElem?_append_left hi'] at hi
          exact ⟨_, (ih' _).2 (Or.inr (Or.inr ⟨q, hq, i, a, hi, rfl⟩)), Step.tok_s x hw hq'⟩
        · have hi2 : i.val = w.length := by
            by_contra hc
            have : w.length + 1 ≤ i.val := by omega
            rw [List.getElem?_eq_none (by simp; omega)] at hi; exact absurd hi (by simp)
          rw [hi2] at hi
          simp at hi
          subst hi
          have hieq : i = ⟨w.length, hw⟩ := Fin.ext hi2
          subst hieq
          exact ⟨_, (ih' _).2 (Or.inr (Or.inl ⟨q, hq, rfl⟩)), Step.z_tok a hw hq'⟩

/-- The trie string `p # v`. -/
def str (p : Fin m → Option Bool) (v : List Bool) : List (Obs m D) :=
  pre (List.ofFn p) ++ [hash] ++ v.map (fun c => Obs.s (some c))

/-- The trie cell `S(p # v)`. -/
def TrieC (p : Fin m → Option Bool) (v : List Bool) (u : Vx Q m D) : Prop :=
  u = lam v.length ∨ (∃ (i : Fin m) (b : Bool), Acc N m p ∧ p i = some b ∧ u = lit v.length i b) ∨
    (∃ (j : Fin D) (c : Bool), v[j.val]? = some c ∧ u = reg v.length j c)

/-- **Trie cells.** -/
theorem reach_str (p : Fin m → Option Bool) : ∀ (v : List Bool), v.length ≤ D →
    ∀ u : Vx Q m D, u ∈ (FB N m D).reach (str p v) ↔ TrieC (N := N) p v u := by
  intro v
  induction v using List.reverseRecOn with
  | nil =>
    intro _ u
    simp only [str, List.map_nil, List.append_nil]
    rw [mem_reach_snoc]
    have hpre := reach_pre (N := N) (m := m) (D := D) (List.ofFn p) (by simp)
    simp only [List.length_ofFn] at hpre
    simp only [TrieC, List.length_nil, List.getElem?_nil, reduceCtorEq, false_and, exists_false, exists_const,
      or_false]
    constructor
    · rintro ⟨v, hv, hst⟩
      rcases (hpre v).1 hv with rfl | ⟨q, hq, rfl⟩ | ⟨q, hq, i, a, hi, rfl⟩
      · cases hst; left; rfl
      · cases hst
      · cases hst with
        | tok_hash hf =>
          right
          refine ⟨i, a, ⟨q, hq, hf⟩, ?_, rfl⟩
          simpa using hi
    · rintro (rfl | ⟨i, b, ⟨q, hq, hf⟩, hpi, rfl⟩)
      · exact ⟨_, (hpre _).2 (Or.inl rfl), Step.clk_hash⟩
      · refine ⟨_, (hpre _).2 (Or.inr (Or.inr ⟨q, hq, i, b, by simpa using hpi, rfl⟩)),
          Step.tok_hash hf⟩
  | append_singleton v c ih =>
    intro hlen u
    have hv : v.length < D := by simp at hlen; omega
    have ih' := ih hv.le
    have hstr : str (D := D) p (v ++ [c]) = str p v ++ [Obs.s (some c)] := by
      simp [str]
    rw [hstr, mem_reach_snoc]
    simp only [TrieC, List.length_append, List.length_cons, List.length_nil]
    constructor
    · rintro ⟨w, hw, hst⟩
      rcases (ih' w).1 hw with rfl | ⟨i, b, ha, hpi, rfl⟩ | ⟨j, c', hj, rfl⟩
      · cases hst with
        | lam_s _ _ => left; rfl
        | lam_reg _ he => right; right; exact ⟨_, c, by simp, rfl⟩
      · cases hst with
        | lit_s _ _ => right; left; exact ⟨i, b, ha, hpi, rfl⟩
      · cases hst with
        | reg_s _ _ =>
          right; right
          have hj' : j.val < v.length := by
            by_contra hc; push_neg at hc
            rw [List.getElem?_eq_none hc] at hj; exact absurd hj (by simp)
          refine ⟨j, c', ?_, rfl⟩
          rw [List.getElem?_append_left hj']; exact hj
    · rintro (rfl | ⟨i, b, ha, hpi, rfl⟩ | ⟨j, c', hj, rfl⟩)
      · exact ⟨_, (ih' _).2 (Or.inl rfl), Step.lam_s c hv⟩
      · exact ⟨_, (ih' _).2 (Or.inr (Or.inl ⟨i, b, ha, hpi, rfl⟩)), Step.lit_s c hv⟩
      · by_cases hj' : j.val < v.length
        · rw [List.getElem?_append_left hj'] at hj
          exact ⟨_, (ih' _).2 (Or.inr (Or.inr ⟨j, c', hj, rfl⟩)), Step.reg_s c hv⟩
        · have hj2 : j.val = v.length := by
            by_contra hc
            rw [List.getElem?_eq_none (by simp; omega)] at hj; exact absurd hj (by simp)
          rw [hj2] at hj
          simp at hj
          subst hj
          have hjeq : j = ⟨v.length, hv⟩ := Fin.ext hj2
          subst hjeq
          exact ⟨_, (ih' _).2 (Or.inl rfl), Step.lam_reg _ hv⟩

end ThmB

#print axioms ThmB.reach_pre
#print axioms ThmB.reach_str
