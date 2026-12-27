import Pfdm.Filter

/-!
# SSO observations (track semR1, section 3)

`F' : Pfdm.Filter V Y C` arbitrary, union semantics (`Filter.out`).
SSO (string single-output, ZS22b Def. 4): `out s` is a subsingleton for every `s ∈ L(F')`.

* `coexist` (B1): two vertices reached by a common string `s` and then by a common
  continuation `x` carry equal colours (each colour of one equals each colour of the other).
* `reach_subsingleton_of_disjoint` (B2 core): if distinct vertices have disjoint colour sets,
  every reached set has at most one element.
* `succ_unique_of_disjoint` (B2): hence every reachable vertex has at most one `y`-successor,
  i.e. the reachable part is tracing-deterministic.
-/

namespace Pfdm
namespace SSOBar

open Filter

variable {V Y C : Type*} (F' : Filter V Y C)

def SSO : Prop := ∀ s, s ∈ F'.L → (F'.out s).Subsingleton

variable {F'}

theorem coexist (hsso : SSO F') {s x : List Y} {u v u' v' : V}
    (hu : u ∈ F'.reach s) (hv : v ∈ F'.reach s)
    (hu' : F'.Reaches u x u') (hv' : F'.Reaches v x v')
    {a b : C} (ha : a ∈ F'.c u') (hb : b ∈ F'.c v') : a = b := by
  have hu2 : u' ∈ F'.reach (s ++ x) := by rw [reach_append]; exact ⟨u, hu, hu'⟩
  have hv2 : v' ∈ F'.reach (s ++ x) := by rw [reach_append]; exact ⟨v, hv, hv'⟩
  exact hsso (s ++ x) ⟨u', hu2⟩ ⟨u', hu2, ha⟩ ⟨v', hv2, hb⟩

theorem reach_subsingleton_of_disjoint (hsso : SSO F')
    (hdisj : ∀ u v, u ≠ v → Disjoint (F'.c u) (F'.c v)) (s : List Y) :
    (F'.reach s).Subsingleton := by
  intro u hu v hv
  by_contra hne
  obtain ⟨a, ha⟩ := F'.c_nonempty u
  obtain ⟨b, hb⟩ := F'.c_nonempty v
  have hab : a = b := hsso s ⟨u, hu⟩ ⟨u, hu, ha⟩ ⟨v, hv, hb⟩
  subst hab
  exact Set.disjoint_left.mp (hdisj u v hne) ha hb

theorem succ_unique_of_disjoint (hsso : SSO F')
    (hdisj : ∀ u v, u ≠ v → Disjoint (F'.c u) (F'.c v)) {s : List Y} {v w₁ w₂ : V} {y : Y}
    (hv : v ∈ F'.reach s) (h₁ : y ∈ F'.τ v w₁) (h₂ : y ∈ F'.τ v w₂) : w₁ = w₂ := by
  have hr := reach_subsingleton_of_disjoint hsso hdisj (s ++ [y])
  rw [reach_concat] at hr
  exact hr ⟨v, hv, h₁⟩ ⟨v, hv, h₂⟩

end SSOBar
end Pfdm

#print axioms Pfdm.SSOBar.coexist
#print axioms Pfdm.SSOBar.reach_subsingleton_of_disjoint
#print axioms Pfdm.SSOBar.succ_unique_of_disjoint
