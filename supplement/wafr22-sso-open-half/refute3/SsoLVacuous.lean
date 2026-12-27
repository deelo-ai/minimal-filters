import Pfdm.Filter
/-! Refuter 3: under R1, if every spec output set on S.L is a subsingleton (singleton-coloured
input DFA), then EVERY R1 simulator is automatically sso_L. So fm(df->sso_L) = fm(df->smo)
on such inputs, in particular on all Theorem-A instances. -/
namespace Pfdm
open Filter
variable {V Y C : Type*}
theorem ssoL_of_singleton_spec {F' : Filter V Y C} {S : Spec Y C}
    (hsim : F'.Simulates S) (hsing : ∀ s ∈ S.L, (S.out s).Subsingleton) :
    ∀ s ∈ S.L, (F'.out s).Subsingleton := by
  intro s hs a ha b hb
  exact hsing s hs (hsim.2 s hs ha) (hsim.2 s hs hb)
end Pfdm
#print axioms Pfdm.ssoL_of_singleton_spec
