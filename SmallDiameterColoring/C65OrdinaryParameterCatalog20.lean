import SmallDiameterColoring.C65OrdinaryComputedSelector20
import SmallDiameterColoring.C65OrdinarySamplingParameters20

namespace SmallDiameterColoring.D3C65.Ordinary20
open Exec Preliminary18 Parameters18 SIM14 SIM14.Propagation SIM14.Arithmetic SIM14.Parameters SamplingCost19
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000

def samplingParameterEntries20 : Program := [(9335,primeValueBody19),(9336,ellExpr20),
  (9337,qExpr20),(9340,cutoffExpr20),(9341,largeExpr20)]
def parameterProgram20 : Program := computedProgram20++samplingParameterEntries20

theorem parameter_program_length20 : parameterProgram20.length=242 := rfl

theorem parameter_selector_code20 : SelectorCode20 parameterProgram20 := by
  constructor
  · constructor <;> rfl
  · constructor <;> rfl
  all_goals rfl

theorem all_parameter_closed_eval20 (m : Nat) :
    BoundedRun parameterProgram20 [.nat m] ellExpr20 (.nat (ell18 m)) (ellTime20 parameterProgram20 m) ∧
    BoundedRun parameterProgram20 [.nat m] qExpr20 (.nat (q18 m)) (qTime20 parameterProgram20 m) ∧
    BoundedRun parameterProgram20 [.nat m] deltaExpr20 (.nat (delta18 m)) (deltaTime20 parameterProgram20 m) ∧
    BoundedRun parameterProgram20 [.nat m] longExpr20 (.nat (longThreshold18 m)) (longTime20 parameterProgram20 m) ∧
    BoundedRun parameterProgram20 [.nat m] primeExpr20 (.nat (primeValue18 m)) (primeTime20 parameterProgram20 m) ∧
    BoundedRun parameterProgram20 [.nat m] cutoffExpr20 (.nat (cutoff18 m)) (cutoffTime20 parameterProgram20 m) ∧
    BoundedRun parameterProgram20 [.nat m] largeExpr20 (boolVal (largeCheck18 m)) (largeTime20 parameterProgram20 m) := by
  exact ⟨ell_execution20 _ rfl m,q_execution20 _ rfl rfl rfl m,
    delta_execution20 _ rfl rfl rfl m,long_execution20 _ rfl rfl rfl m,
    prime_execution20 _ rfl rfl rfl rfl rfl rfl m,
    cutoff_execution20 _ rfl rfl rfl rfl rfl rfl rfl rfl rfl m,
    large_execution20 _ rfl rfl rfl m⟩

theorem parameterized_selector_closed_eval20 {n : Nat} (G : EGraph n) (s : State n)
    (hs : s.length≤3*n) (he : G.edges.length≤n*n) :
    BoundedRun parameterProgram20 [edgesVal G,stateVal s,.nat n] computedSelectorBody20
      (choiceOptionVal20 (select18 G s))
      (computedSelectorTime20 parameterProgram20 n s.length G.edges.length (mu s)) :=
  computed_selector_execution20 parameterProgram20 parameter_selector_code20 rfl rfl rfl rfl rfl rfl rfl G s hs he

end SmallDiameterColoring.D3C65.Ordinary20
