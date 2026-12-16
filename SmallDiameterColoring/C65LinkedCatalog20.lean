import SmallDiameterColoring.C65CatalogTransport20
import SmallDiameterColoring.D2Catalog15
import SmallDiameterColoring.RulesCatalog15
import SmallDiameterColoring.C65OrdinaryCanonicalRuntime19

namespace SmallDiameterColoring.SIM14.Catalog20
open Propagation D2Program15 Family15 Capacity15 Input15 SAT Exec Sampling
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

def d2Tail20 : Program := parameterEntries15++solverEntries15++reductionEntries15++
  leafEntries15++familyEntries15++capacityEntries15++[(299,fullFamilyBody15)]++
  orchestrationEntries15++[(357,inputBootBody15)]

theorem rules_prefix_d2_20 : d2Program15=rulesProgram15++d2Tail20 := by
  simp only [d2Program15,rulesProgram15,d2Tail20,List.append_assoc]

theorem rules_lookup_d2_20 : PreservesLookup20 rulesProgram15 d2Program15 := by
  rw [rules_prefix_d2_20]
  exact append_preserves_lookup20 _ _

theorem rules_eval_d2_20 {env : List Value} {e : Expr} {v : Value} {t : Nat}
    (run : Eval rulesProgram15 env e v t) :
    ∃u, Eval d2Program15 env e v u ∧ u≤168*t := by
  simpa only [d2_program_length15] using eval_transport20 rules_lookup_d2_20 run

theorem d2_eval_linked20 (extra : Program) {env : List Value} {e : Expr} {v : Value}
    {t : Nat} (run : Eval d2Program15 env e v t) :
    ∃u, Eval (d2Program15++extra) env e v u ∧ u≤(168+extra.length)*t := by
  simpa only [List.length_append,d2_program_length15,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]
    using eval_append20 extra run

/-- Concrete application: every already certified ordinary terminal can be
    linked into the D3 catalog, with the actual lookup surcharge paid. -/
theorem leaf_linked_execution20 (input : SmallDiameterColoring.D3C65.Ordinary19.CanonicalInput19)
    (extra : Program) :
    ∃t, Eval (d2Program15++extra)
      [edgesVal input.problem.graph,stateVal input.problem.state,.nat input.problem.vertices]
      leafBody15 (terminalOptionVal15 (leafFirstOrderC input.problem.graph input.problem.state).1) t ∧
      t≤(168+extra.length)*SmallDiameterColoring.D3C65.Ordinary19.leafMachineConstant19*(input.problem.vertices+10)^32*
        (3^(mu input.problem.state)+1)^2 := by
  obtain ⟨t,run,bound⟩:=SmallDiameterColoring.D3C65.Ordinary19.canonical_leaf_eval19 input
  obtain ⟨u,ev,cost⟩:=d2_eval_linked20 extra run
  refine ⟨u,ev,cost.trans ?_⟩
  calc
    (168+extra.length)*t≤(168+extra.length)*
      (SmallDiameterColoring.D3C65.Ordinary19.leafMachineConstant19*(input.problem.vertices+10)^32*
        (3^(mu input.problem.state)+1)^2) := Nat.mul_le_mul_left _ bound
    _=_ := by ring

end SmallDiameterColoring.SIM14.Catalog20
