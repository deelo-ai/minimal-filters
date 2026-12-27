import GrayFacts

/-!
# Gray-code edge patterns in index form

`shp s bits` is the word `u * 1 0 0 …` with `u = bits 0 … bits (s-1)`: position `i < s` carries
`bits i`, position `s` carries `*`, position `s+1` carries `1`, later positions carry `0`.
From G3/G4 (`edge_form`, `edge_complete`) we get:

* `edge_shp` : every edge pattern `sub(g(x), g(x+1))` is `shp s bits` for some `s < n`, and
  `x` is odd iff `s + 1 < n`;
* `edge_shp_complete` : every `shp s bits` with `s < n` is an edge pattern;
* `shp_none_iff` : the `*` of `shp s bits` is exactly at position `s`.
-/

namespace Gray

def shapeLetter (s i : ℕ) : Option Bool :=
  if i = s then none else if i = s + 1 then some true else some false

def shp (s : ℕ) (bits : ℕ → Bool) (i : ℕ) : Option Bool :=
  if i < s then some (bits i) else shapeLetter s i

lemma shp_none_iff (s : ℕ) (bits : ℕ → Bool) (i : ℕ) : shp s bits i = none ↔ i = s := by
  unfold shp shapeLetter
  by_cases h1 : i < s
  · simp [h1]; omega
  · by_cases h2 : i = s
    · simp [h1, h2]
    · by_cases h3 : i = s + 1 <;> simp [h1, h2, h3]

lemma getElem?_shape (u : List Bool) (k i : ℕ) (hi : i < u.length + 1 + k) :
    (u.map some ++ none :: tailL k)[i]? = some (shp u.length (fun j => u.getD j false) i) := by
  by_cases h1 : i < u.length
  · rw [List.getElem?_append_left (by simpa using h1)]
    simp [shp, h1, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1]
  · rw [List.getElem?_append_right (by simp; omega)]
    simp only [List.length_map]
    by_cases h2 : i = u.length
    · subst h2; simp [shp, shapeLetter]
    · obtain ⟨j, hj⟩ : ∃ j, i - u.length = j + 1 := ⟨i - u.length - 1, by omega⟩
      rw [hj, List.getElem?_cons_succ]
      obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
      simp only [tailL]
      cases j with
      | zero =>
        have : i = u.length + 1 := by omega
        simp [shp, shapeLetter, this]
      | succ j =>
        rw [List.getElem?_cons_succ, List.getElem?_replicate]
        have hjk : j < k' := by omega
        simp only [hjk, if_true, shp, shapeLetter]
        rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]

lemma ofFn_eq_shape {n : ℕ} (f : Fin n → Option Bool) (u : List Bool) (k : ℕ)
    (h : List.ofFn f = u.map some ++ none :: tailL k) (i : Fin n) :
    f i = shp u.length (fun j => u.getD j false) i := by
  have hlen := congrArg List.length h
  simp only [List.length_ofFn, List.length_append, List.length_map, List.length_cons,
    tailL_length] at hlen
  have h1 := congrArg (·[i.val]?) h
  rw [List.getElem?_ofFn, getElem?_shape u k i.val (by omega)] at h1
  simpa [i.2] using h1

/-- **G3/G4 in index form.** -/
theorem edge_shp (n x : ℕ) (h : x + 1 < 2 ^ n) :
    ∃ s < n, ∃ bits : ℕ → Bool, (∀ i : Fin n, edge n x i = shp s bits i) ∧
      (x % 2 = 1 ↔ s + 1 < n) := by
  obtain ⟨u, hu, he, hpar⟩ := edge_form n x h
  exact ⟨u.length, hu, fun j => u.getD j false, ofFn_eq_shape _ u _ he, hpar⟩

/-- **G3 completeness in index form.** -/
theorem edge_shp_complete (n s : ℕ) (hs : s < n) (bits : ℕ → Bool) :
    ∃ x, x + 1 < 2 ^ n ∧ ∀ i : Fin n, edge n x i = shp s bits i := by
  let u : List Bool := (List.range s).map bits
  have hu : u.length = s := by simp [u]
  obtain ⟨x, hx, he⟩ := edge_complete n u (by omega)
  refine ⟨x, hx, fun i => ?_⟩
  rw [ofFn_eq_shape _ u _ he i, hu]
  unfold shp
  by_cases hi : i.val < s
  · simp [hi, u, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi]
  · simp [hi]

theorem shp_unique {s s' : ℕ} {bits bits' : ℕ → Bool} (n : ℕ) (hs : s < n)
    (h : ∀ i : Fin n, shp s bits i = shp s' bits' i) : s = s' := by
  have := h ⟨s, hs⟩
  simp only at this
  have h1 : shp s bits s = none := (shp_none_iff s bits s).2 rfl
  rw [h1] at this
  exact ((shp_none_iff s' bits' s).1 this.symm)

end Gray

#print axioms Gray.edge_shp
#print axioms Gray.edge_shp_complete
