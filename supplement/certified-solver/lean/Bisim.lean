import Mathlib
/-! Lemma 7 (bisimulation quotient), the fact the certificate checker relies on when a
certificate carries a partition: reach in the quotient is the image of reach, so colours,
the language and the set of simulators coincide. Self-contained (same definitions as LazyCert). -/
namespace LazyBisim
variable {V Y C B : Type*}
structure Filt (V Y C : Type*) where
  step : V → Y → Set V
  init : Set V
  col  : V → Set C
def post (F : Filt V Y C) (S : Set V) (a : Y) : Set V := {w | ∃ v ∈ S, w ∈ F.step v a}
def reach (F : Filt V Y C) (s : List Y) : Set V := s.foldl (post F) F.init
def Cs (F : Filt V Y C) (S : Set V) : Set C := {o | ∃ v ∈ S, o ∈ F.col v}
structure CsDFA (Q Y C : Type*) where
  δ : Q → Y → Q
  q0 : Q
  out : Q → C
def run {Q : Type*} (M : CsDFA Q Y C) (q : Q) (w : List Y) : Q := w.foldl M.δ q
def Simulates {Q : Type*} (F : Filt V Y C) (M : CsDFA Q Y C) : Prop :=
  ∀ s : List Y, (reach F s).Nonempty → M.out (run M M.q0 s) ∈ Cs F (reach F s)

/-- The hypothesis of Lemma 7 for a block map `p`. -/
structure IsBisim (F : Filt V Y C) (p : V → B) : Prop where
  col_eq  : ∀ u u', p u = p u' → F.col u = F.col u'
  succ_eq : ∀ u u' a, p u = p u' → p '' F.step u a = p '' F.step u' a

def quot (F : Filt V Y C) (p : V → B) : Filt B Y C where
  step b a := {b' | ∃ u w, p u = b ∧ w ∈ F.step u a ∧ p w = b'}
  init := p '' F.init
  col b := {o | ∃ u, p u = b ∧ o ∈ F.col u}

variable (F : Filt V Y C) (p : V → B)

lemma post_quot (h : IsBisim F p) (S : Set V) (a : Y) :
    post (quot F p) (p '' S) a = p '' post F S a := by
  ext b'
  constructor
  · rintro ⟨b, ⟨v, hv, rfl⟩, u, w, hu, hw, rfl⟩
    have : p w ∈ p '' F.step v a := by
      rw [← h.succ_eq u v a hu]; exact ⟨w, hw, rfl⟩
    obtain ⟨w', hw', hpw⟩ := this
    exact ⟨w', ⟨v, hv, hw'⟩, hpw⟩
  · rintro ⟨w, ⟨v, hv, hw⟩, rfl⟩
    exact ⟨p v, ⟨v, hv, rfl⟩, v, w, rfl, hw, rfl⟩

theorem reach_quot (h : IsBisim F p) (s : List Y) :
    reach (quot F p) s = p '' reach F s := by
  induction s using List.reverseRecOn with
  | nil => rfl
  | append_singleton t a ih =>
    simp only [reach, List.foldl_append, List.foldl_cons, List.foldl_nil] at ih ⊢
    rw [ih, post_quot F p h]

lemma Cs_quot (h : IsBisim F p) (S : Set V) : Cs (quot F p) (p '' S) = Cs F S := by
  ext o
  constructor
  · rintro ⟨b, ⟨v, hv, rfl⟩, u, hu, ho⟩
    exact ⟨v, hv, by rw [← h.col_eq u v hu]; exact ho⟩
  · rintro ⟨v, hv, ho⟩
    exact ⟨p v, ⟨v, hv, rfl⟩, v, rfl, ho⟩

theorem simulates_quot_iff (h : IsBisim F p) {Q : Type*} (M : CsDFA Q Y C) :
    Simulates (quot F p) M ↔ Simulates F M := by
  unfold Simulates
  constructor
  · intro hq s hs
    have := hq s (by rw [reach_quot F p h]; exact hs.image p)
    rwa [reach_quot F p h, Cs_quot F p h] at this
  · intro hf s hs
    rw [reach_quot F p h] at hs ⊢
    rw [Cs_quot F p h]
    exact hf s (Set.Nonempty.of_image hs)
end LazyBisim
#print axioms LazyBisim.simulates_quot_iff
