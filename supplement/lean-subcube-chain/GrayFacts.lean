import Gray

/-!
# Gray-code facts G1, G3, G4 used by the automaton of Lemma N.2

For the reflected Gray code `gray n` of `Gray.lean` (MSB first):
* **G1** `gray_parity` : the number of ones of `gray n x` is `≡ x (mod 2)`;
* **G3** `edge_form` / `edge_complete` : the edge pattern `sub(g(x), g(x+1))` (with `*` where the
  two words differ) is exactly a word of the form `u * tail`, `tail = ε` or `tail = 1 0^{k-1}`,
  with `|u| + 1 + |tail| = n`, and every such word is an edge pattern;
* **G4** in `edge_form` : the left endpoint `x` is odd iff the `*` is not in the last position.

These are the regular descriptions that let a polynomial-size automaton recognise the P4/P5
address parts and the parities (hence the active blocks) without evaluating `g`.
-/

namespace Gray

def tailL : ℕ → List (Option Bool)
  | 0 => []
  | k + 1 => some true :: List.replicate k (some false)

lemma tailL_length (k : ℕ) : (tailL k).length = k := by cases k <;> simp [tailL]

/-- The edge pattern `sub(g(x), g(x+1))`. -/
def edge (n x : ℕ) : Fin n → Option Bool :=
  fun i => if gray n x i = gray n (x + 1) i then some (gray n x i) else none

lemma gray_head (n x : ℕ) : gray (n + 1) x 0 = decide (2 ^ n ≤ x) := by
  simp [gray]

lemma gray_tail (n x : ℕ) : (fun i : Fin n => gray (n + 1) x i.succ) =
    gray n (if x < 2 ^ n then x else 2 ^ (n + 1) - 1 - x) := by
  funext i; simp [gray]

lemma gray_succ_apply (n x : ℕ) (i : Fin n) :
    gray (n + 1) x i.succ = gray n (if x < 2 ^ n then x else 2 ^ (n + 1) - 1 - x) i :=
  congrFun (gray_tail n x) i

lemma ofFn_gray_succ (n x : ℕ) : List.ofFn (gray (n + 1) x) =
    decide (2 ^ n ≤ x) :: List.ofFn (gray n (if x < 2 ^ n then x else 2 ^ (n + 1) - 1 - x)) := by
  rw [List.ofFn_succ, gray_head, gray_tail]

lemma gray_zero : ∀ n, gray n 0 = fun _ => false
  | 0 => funext (fun i => Fin.elim0 i)
  | n + 1 => by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · rw [gray_head]; simp
    · rw [gray_succ_apply, if_pos (by positivity), gray_zero n]

lemma ofFn_gray_last (n : ℕ) :
    (List.ofFn (gray n (2 ^ n - 1))).map some = tailL n := by
  cases n with
  | zero => rfl
  | succ n =>
    rw [ofFn_gray_succ]
    have hp : 2 ^ (n + 1) = 2 * 2 ^ n := by ring
    have : 0 < 2 ^ n := by positivity
    have h1 : 2 ^ n ≤ 2 ^ (n + 1) - 1 := by omega
    have h2 : ¬ 2 ^ (n + 1) - 1 < 2 ^ n := by omega
    rw [if_neg h2, show 2 ^ (n + 1) - 1 - (2 ^ (n + 1) - 1) = 0 by omega, gray_zero]
    simp [tailL, h1, List.ofFn_const]

/-- **G1.** -/
theorem gray_parity : ∀ n x, x < 2 ^ n → (List.ofFn (gray n x)).count true % 2 = x % 2
  | 0, x, hx => by simp at hx; subst hx; simp
  | n + 1, x, hx => by
    have hp : 2 ^ (n + 1) = 2 * 2 ^ n := by ring
    rw [ofFn_gray_succ]
    by_cases a : x < 2 ^ n
    · have h1 : ¬ 2 ^ n ≤ x := by omega
      rw [if_pos a]
      have := gray_parity n x a
      simp only [h1, decide_false, List.count_cons]
      simpa using this
    · have h1 : 2 ^ n ≤ x := by omega
      rw [if_neg a]
      have := gray_parity n (2 ^ (n + 1) - 1 - x) (by omega)
      simp only [h1, decide_true, List.count_cons_self]
      omega

lemma edge_succ_apply (n x : ℕ) (i : Fin n) : edge (n + 1) x i.succ =
    if gray n (if x < 2 ^ n then x else 2 ^ (n + 1) - 1 - x) i =
       gray n (if x + 1 < 2 ^ n then x + 1 else 2 ^ (n + 1) - 1 - (x + 1)) i
    then some (gray n (if x < 2 ^ n then x else 2 ^ (n + 1) - 1 - x) i) else none := by
  simp only [edge, gray_succ_apply]

lemma edge_zero (n x : ℕ) : edge (n + 1) x 0 =
    if decide (2 ^ n ≤ x) = decide (2 ^ n ≤ x + 1) then some (decide (2 ^ n ≤ x)) else none := by
  simp only [edge, gray_head]

lemma edge_succ_low (n x : ℕ) (h : x + 1 < 2 ^ n) :
    List.ofFn (edge (n + 1) x) = some false :: List.ofFn (edge n x) := by
  rw [List.ofFn_succ, edge_zero]
  have h1 : ¬ 2 ^ n ≤ x := by omega
  have h2 : ¬ 2 ^ n ≤ x + 1 := by omega
  congr 1
  · simp [h1, h2]
  · congr 1; funext i
    rw [edge_succ_apply, if_pos (show x < 2 ^ n by omega), if_pos h]; rfl

lemma edge_succ_mid (n : ℕ) :
    List.ofFn (edge (n + 1) (2 ^ n - 1)) = none :: tailL n := by
  have hpos : 0 < 2 ^ n := by positivity
  have hp : 2 ^ (n + 1) = 2 * 2 ^ n := by ring
  rw [List.ofFn_succ, edge_zero]
  have h1 : ¬ 2 ^ n ≤ 2 ^ n - 1 := by omega
  have h2 : 2 ^ n ≤ 2 ^ n - 1 + 1 := by omega
  congr 1
  · simp [h1, h2]
  · rw [← ofFn_gray_last n, List.map_ofFn]
    congr 1; funext i
    rw [edge_succ_apply, if_pos (show 2 ^ n - 1 < 2 ^ n by omega),
      if_neg (show ¬ 2 ^ n - 1 + 1 < 2 ^ n by omega),
      show 2 ^ (n + 1) - 1 - (2 ^ n - 1 + 1) = 2 ^ n - 1 by omega, if_pos rfl]
    rfl

lemma edge_succ_high (n x : ℕ) (hx : 2 ^ n ≤ x) (h : x + 1 < 2 ^ (n + 1)) :
    List.ofFn (edge (n + 1) x) = some true :: List.ofFn (edge n (2 ^ (n + 1) - 2 - x)) := by
  have hp : 2 ^ (n + 1) = 2 * 2 ^ n := by ring
  rw [List.ofFn_succ, edge_zero]
  have h2 : 2 ^ n ≤ x + 1 := by omega
  congr 1
  · simp [hx, h2]
  · congr 1; funext i
    rw [edge_succ_apply, if_neg (show ¬ x < 2 ^ n by omega),
      if_neg (show ¬ x + 1 < 2 ^ n by omega),
      show 2 ^ (n + 1) - 1 - x = 2 ^ (n + 1) - 2 - x + 1 by omega,
      show 2 ^ (n + 1) - 1 - (x + 1) = 2 ^ (n + 1) - 2 - x by omega]
    simp only [edge]
    by_cases hc : gray n (2 ^ (n + 1) - 2 - x + 1) i = gray n (2 ^ (n + 1) - 2 - x) i
    · rw [if_pos hc, if_pos hc.symm, hc]
    · rw [if_neg hc, if_neg (Ne.symm hc)]

/-- **G3 (form) and G4.** -/
theorem edge_form : ∀ n x, x + 1 < 2 ^ n → ∃ u : List Bool, u.length < n ∧
    List.ofFn (edge n x) = u.map some ++ none :: tailL (n - 1 - u.length) ∧
    (x % 2 = 1 ↔ u.length + 1 < n)
  | 0, x, h => by simp at h
  | n + 1, x, h => by
    have hp : 2 ^ (n + 1) = 2 * 2 ^ n := by ring
    have hpos : 0 < 2 ^ n := by positivity
    by_cases a : x + 1 < 2 ^ n
    · obtain ⟨u, hu, he, hpar⟩ := edge_form n x a
      refine ⟨false :: u, by simp; omega, ?_, ?_⟩
      · rw [edge_succ_low n x a, he]
        simp only [List.length_cons, List.map_cons, List.cons_append]
        rw [show n + 1 - 1 - (u.length + 1) = n - 1 - u.length by omega]
      · simp only [List.length_cons]; rw [hpar]; omega
    · by_cases b : x + 1 = 2 ^ n
      · have hx : x = 2 ^ n - 1 := by omega
        subst hx
        refine ⟨[], by simp, ?_, ?_⟩
        · rw [edge_succ_mid]; simp
        · simp only [List.length_nil, zero_add]
          cases n with
          | zero => simp
          | succ n =>
            have : 2 ^ (n + 1) % 2 = 0 := by simp [pow_succ]
            omega
      · have hx : 2 ^ n ≤ x := by omega
        obtain ⟨u, hu, he, hpar⟩ := edge_form n (2 ^ (n + 1) - 2 - x) (by omega)
        refine ⟨true :: u, by simp; omega, ?_, ?_⟩
        · rw [edge_succ_high n x hx h, he]
          simp only [List.length_cons, List.map_cons, List.cons_append]
          rw [show n + 1 - 1 - (u.length + 1) = n - 1 - u.length by omega]
        · simp only [List.length_cons]
          rw [← show (u.length + 1 < n) ↔ (u.length + 1 + 1 < n + 1) by omega, ← hpar]
          cases n with
          | zero => omega
          | succ n =>
            have : 2 ^ (n + 1 + 1) % 2 = 0 := by simp [pow_succ]
            omega

/-- **G3 (completeness).** Every word `u * tail` is an edge pattern. -/
theorem edge_complete : ∀ n (u : List Bool), u.length < n → ∃ x, x + 1 < 2 ^ n ∧
    List.ofFn (edge n x) = u.map some ++ none :: tailL (n - 1 - u.length)
  | 0, u, h => by simp at h
  | n + 1, [], _ => by
    refine ⟨2 ^ n - 1, ?_, ?_⟩
    · have : 2 ^ (n + 1) = 2 * 2 ^ n := by ring
      have : 0 < 2 ^ n := by positivity
      omega
    · rw [edge_succ_mid]; simp
  | n + 1, false :: u, h => by
    obtain ⟨x, hx, he⟩ := edge_complete n u (by simp at h; omega)
    refine ⟨x, ?_, ?_⟩
    · have : 2 ^ (n + 1) = 2 * 2 ^ n := by ring
      omega
    · rw [edge_succ_low n x hx, he]
      simp only [List.length_cons, List.map_cons, List.cons_append]
      rw [show n + 1 - 1 - (u.length + 1) = n - 1 - u.length by omega]
  | n + 1, true :: u, h => by
    obtain ⟨r, hr, he⟩ := edge_complete n u (by simp at h; omega)
    have hp : 2 ^ (n + 1) = 2 * 2 ^ n := by ring
    refine ⟨2 ^ (n + 1) - 2 - r, by omega, ?_⟩
    rw [edge_succ_high n _ (by omega) (by omega),
      show 2 ^ (n + 1) - 2 - (2 ^ (n + 1) - 2 - r) = r by omega, he]
    simp only [List.length_cons, List.map_cons, List.cons_append]
    rw [show n + 1 - 1 - (u.length + 1) = n - 1 - u.length by omega]

end Gray

#print axioms Gray.gray_parity
#print axioms Gray.edge_form
#print axioms Gray.edge_complete
