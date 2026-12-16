import SmallDiameterColoring.C65OrdinaryComputedBounds20
import SmallDiameterColoring.C65OrdinaryStraightBounds20
import SmallDiameterColoring.C65OrdinaryPreliminary20

namespace SmallDiameterColoring.D3C65.Ordinary20
open Exec Preliminary18 SIM14 SIM14.Propagation
set_option maxRecDepth 12000
set_option maxHeartbeats 2000000

def preliminaryTrialCoefficient20 : Nat := (preliminaryTrialProgram20.length+1)*
  ((10:Nat)^96*(parameterProgram20.length+1)^2+straightConstant20 straightProgram20)+
  3*preliminaryTrialProgram20.length+100

attribute [local irreducible] computedSelectorTime20 straightTime20 preliminaryTrialTime20
  straightConstant20 preliminaryTrialCoefficient20 parameterProgram20 straightProgram20 preliminaryTrialProgram20

theorem preliminary_trial_time_polynomial20 (n L edges m : Nat)
    (hL : L≤3*n) (he : edges≤n*n) (hm : m≤n) :
    preliminaryTrialTime20 n L edges m≤preliminaryTrialCoefficient20*(n+20)^40 := by
  have selected := computed_selector_time_polynomial20 parameterProgram20 n L edges m hL he hm
  have straight : straightTime20 straightProgram20 n L≤straightConstant20 straightProgram20*(n+20)^40 := by
    apply (straight_time_polynomial20 straightProgram20 n L hL).trans
    apply Nat.mul_le_mul_left
    exact (Nat.pow_le_pow_left (by omega : n+5≤n+20) 14).trans (Nat.pow_le_pow_right (by omega) (by decide : 14≤40))
  have one : 1≤(n+20)^40 := Nat.one_le_pow _ _ (by omega)
  have overhead := Nat.mul_le_mul_left (3*preliminaryTrialProgram20.length+100) one
  have sum := Nat.add_le_add selected straight
  rw [←Nat.add_mul ((10:Nat)^96*(parameterProgram20.length+1)^2)
    (straightConstant20 straightProgram20) ((n+20)^40)] at sum
  have charged := Nat.add_le_add (Nat.mul_le_mul_left (preliminaryTrialProgram20.length+1) sum) overhead
  rw [←Nat.mul_assoc (preliminaryTrialProgram20.length+1)
    ((10:Nat)^96*(parameterProgram20.length+1)^2+straightConstant20 straightProgram20) ((n+20)^40)] at charged
  rw [←Nat.add_mul ((preliminaryTrialProgram20.length+1)*
    ((10:Nat)^96*(parameterProgram20.length+1)^2+straightConstant20 straightProgram20))
    (3*preliminaryTrialProgram20.length+100) ((n+20)^40)] at charged
  simpa only [preliminaryTrialTime20,preliminaryTrialCoefficient20,Nat.mul_one,Nat.add_assoc] using charged

theorem preliminary_trial_closed_polynomial_eval20 {n : Nat} (G : EGraph n) (s : State n)
    (hs : s.length≤3*n) (he : G.edges.length≤n*n) :
    BoundedRun preliminaryTrialProgram20 [edgesVal G,stateVal s,.nat n] preliminaryTrialBody20
      (preliminaryTrialValue20 G s) (preliminaryTrialCoefficient20*(n+20)^40) := by
  obtain ⟨t,run,bound⟩ := preliminary_trial_closed_eval20 G s hs he
  have measure : mu s≤n := by unfold mu;exact List.countP_le_length.trans (by simp)
  exact ⟨t,run,bound.trans (preliminary_trial_time_polynomial20 _ _ _ _ hs he measure)⟩

end SmallDiameterColoring.D3C65.Ordinary20
