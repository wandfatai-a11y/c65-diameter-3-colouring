import SmallDiameterColoring.C65OrdinaryCanonical19
import SmallDiameterColoring.RulesCatalog15
import SmallDiameterColoring.D2Catalog15

namespace SmallDiameterColoring.D3C65.Ordinary19
open Exec D3 Sampling SIM14 SIM14.Propagation SIM14.SAT
set_option maxRecDepth 10000
set_option maxHeartbeats 3000000

theorem canonical_b2_eval19 (input : CanonicalInput19) (v : Fin input.problem.vertices) :
    ∃ticks, Eval rulesProgram15
      [edgesVal input.problem.graph,stateVal input.problem.state,.nat v.val,.nat input.problem.vertices]
      b2ChildrenBody15 (statesVal15 (Preliminary18.straightChildren18 input.problem.graph input.problem.state (.b2 v))) ticks ∧
      ticks≤100000000000000*(rulesProgram15.length+1)*(input.problem.vertices+5)^12 := by
  obtain ⟨t,ht,hT⟩ := b2Children_source_execution15 rulesProgram15 rules_code15 input.problem.graph input.problem.state
    input.canonical.1 input.canonical.2 v
  exact ⟨t,by simpa only [b2ChildrenC_value,Preliminary18.straightChildren18] using ht,
    hT.trans (b2ChildrenTime_polynomial15 rulesProgram15 input.problem.vertices)⟩

theorem reachable_b2_eval19 {initial : Solver18.Problem18} (hp : Solver18.Admissible18 initial)
    (canonical : Canonical19 initial) {fuel : Nat} {p : Solver18.Problem18}
    (reachable : Solver18.Reachable18 initial fuel p) (v : Fin p.vertices) :
    ∃ticks, Eval rulesProgram15 [edgesVal p.graph,stateVal p.state,.nat v.val,.nat p.vertices] b2ChildrenBody15
      (statesVal15 (Preliminary18.straightChildren18 p.graph p.state (.b2 v))) ticks ∧
      ticks≤100000000000000*(rulesProgram15.length+1)*(p.vertices+5)^12 :=
  canonical_b2_eval19 ⟨p,reachable_canonical19 hp canonical reachable⟩ v

theorem terminal_budget_polynomial19 (n : Nat) : TwoSAT.terminalBudget n≤1000000000*(n+10)^9 := by
  unfold TwoSAT.terminalBudget TwoSAT.fullStage TwoSAT.widthBound
  ring_nf
  omega

theorem leaf_budget_polynomial19 (n : Nat) : leafBudget n≤1000000000*(n+10)^9 := by
  unfold leafBudget leafTrialBudget polynomial roundBudget generation TwoSAT.terminalBudget TwoSAT.fullStage TwoSAT.widthBound
  ring_nf
  omega

theorem canonical_terminal_count19 (input : CanonicalInput19) :
    (terminalFirstOrderC input.problem.graph input.problem.state).2≤1000000000*(input.problem.vertices+10)^9 := by
  rw [terminalFirstOrderC_exact]
  exact (TwoSAT.terminalDataC_polynomial input.problem.graph input.problem.state input.canonical.1 input.canonical.2).trans
    (terminal_budget_polynomial19 _)

theorem canonical_terminal_value19 (input : CanonicalInput19) :
    (terminalFirstOrderC input.problem.graph input.problem.state).1.map (fun a => TwoSAT.eraseColoring a.query)=
      TwoSAT.terminal input.problem.graph input.problem.state := by
  rw [terminalFirstOrderC_exact]
  exact TwoSAT.terminalDataC_value _ _

def terminalMachineConstant19 : Nat := 1000000000*(reductionProgram15.length+1)*(1000000000+1)^2

theorem canonical_terminal_eval19 (input : CanonicalInput19) :
    ∃ticks, Eval reductionProgram15 [edgesVal input.problem.graph,stateVal input.problem.state,.nat input.problem.vertices]
      terminalBody15 (terminalOptionVal15 (terminalFirstOrderC input.problem.graph input.problem.state).1) ticks ∧
      ticks≤terminalMachineConstant19*(input.problem.vertices+10)^26 := by
  obtain ⟨t,ht,hT⟩ := closed_terminal_execution15 input.problem.graph input.problem.state input.canonical.1
  have count := canonical_terminal_count19 input
  have positive : 1≤(input.problem.vertices+10)^9 := by
    have h : 0<(input.problem.vertices+10)^9 := by positivity
    omega
  have plus : (terminalFirstOrderC input.problem.graph input.problem.state).2+1≤
      (1000000000+1)*(input.problem.vertices+10)^9 := by nlinarith
  have square := Nat.pow_le_pow_left plus 2
  have paid := hT.trans (Nat.mul_le_mul_left (1000000000*(reductionProgram15.length+1)*(input.problem.vertices+10)^8) square)
  refine ⟨t,ht,?_⟩
  calc
    t≤(1000000000*(reductionProgram15.length+1)*(input.problem.vertices+10)^8)*
      ((1000000000+1)*(input.problem.vertices+10)^9)^2 := paid
    _=terminalMachineConstant19*(input.problem.vertices+10)^26 := by unfold terminalMachineConstant19; ring

theorem canonical_leaf_count19 (input : CanonicalInput19) :
    (leafFirstOrderC input.problem.graph input.problem.state).2≤
      1000000000*(input.problem.vertices+10)^9*3^(mu input.problem.state) := by
  rw [leafFirstOrderC_exact]
  exact (leafSolveDataC_bound input.problem.graph input.problem.state input.canonical.1 input.canonical.2).trans
    (Nat.mul_le_mul_right _ (leaf_budget_polynomial19 _))

theorem canonical_leaf_value19 (input : CanonicalInput19) :
    (leafFirstOrderC input.problem.graph input.problem.state).1.map (fun a => TwoSAT.eraseColoring a.query)=
      leafSolve input.problem.graph input.problem.state := by
  rw [leafFirstOrderC_exact]
  exact leafSolveDataC_value _ _

def leafMachineConstant19 : Nat := 1000000000000*(D2Program15.d2Program15.length+1)*(1000000000+1)^2

theorem canonical_leaf_eval19 (input : CanonicalInput19) :
    ∃ticks, Eval D2Program15.d2Program15
      [edgesVal input.problem.graph,stateVal input.problem.state,.nat input.problem.vertices] leafBody15
      (terminalOptionVal15 (leafFirstOrderC input.problem.graph input.problem.state).1) ticks ∧
      ticks≤leafMachineConstant19*(input.problem.vertices+10)^32*(3^(mu input.problem.state)+1)^2 := by
  obtain ⟨t,ht,hT⟩ := leaf_polynomial_execution15 D2Program15.d2Program15
    D2Program15.d2_catalog_code15.branch.full.leafCode input.problem.graph input.problem.state input.canonical.1 input.canonical.2
  have count := canonical_leaf_count19 input
  have positive : 1≤(input.problem.vertices+10)^9 := by
    have h : 0<(input.problem.vertices+10)^9 := by positivity
    omega
  have plus : (leafFirstOrderC input.problem.graph input.problem.state).2+1≤
      (1000000000+1)*(input.problem.vertices+10)^9*(3^(mu input.problem.state)+1) := by nlinarith
  have square := Nat.pow_le_pow_left plus 2
  have paid := hT.trans (Nat.mul_le_mul_left (1000000000000*(D2Program15.d2Program15.length+1)*(input.problem.vertices+10)^14) square)
  refine ⟨t,ht,?_⟩
  calc
    t≤(1000000000000*(D2Program15.d2Program15.length+1)*(input.problem.vertices+10)^14)*
      ((1000000000+1)*(input.problem.vertices+10)^9*(3^(mu input.problem.state)+1))^2 := paid
    _=leafMachineConstant19*(input.problem.vertices+10)^32*(3^(mu input.problem.state)+1)^2 := by
      unfold leafMachineConstant19
      ring

theorem reachable_leaf_eval19 {initial : Solver18.Problem18} (hp : Solver18.Admissible18 initial)
    (canonical : Canonical19 initial) {fuel : Nat} {p : Solver18.Problem18}
    (reachable : Solver18.Reachable18 initial fuel p) :
    ∃ticks, Eval D2Program15.d2Program15 [edgesVal p.graph,stateVal p.state,.nat p.vertices] leafBody15
      (terminalOptionVal15 (leafFirstOrderC p.graph p.state).1) ticks ∧
      ticks≤leafMachineConstant19*(p.vertices+10)^32*(3^(mu p.state)+1)^2 :=
  canonical_leaf_eval19 ⟨p,reachable_canonical19 hp canonical reachable⟩

end SmallDiameterColoring.D3C65.Ordinary19
