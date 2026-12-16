import SmallDiameterColoring.C65LinkedCatalog20
import SmallDiameterColoring.NodeChildBounds15

namespace SmallDiameterColoring.D3C65.Ordinary20
open Exec Sampling Ordinary19 SIM14 SIM14.Propagation SIM14.SAT SIM14.Catalog20 SIM14.D2Program15
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

def leafOutputBody20 : Expr := .letE (.call 190 [.var 0,.var 1,.var 2])
  (.ite (.isnil (.var 0)) .nil
    (.letE (.call 185 [.fst (.var 0),.var 3]) (.pair (.var 0) .nil)))
def leafOutputProgram20 : Program := d2Program15++[(9870,leafOutputBody20)]
def colorOptionVal20 : Option (List Color) → Value
  | none => .nil | some xs => .pair (listVal (xs.map colorVal15)) .nil

def leafMaterializeCoefficient20 : Nat := 10000000000*(d2Program15.length+1)
def leafOutputCoefficient20 : Nat := 169*leafMachineConstant19+169*leafMaterializeCoefficient20+
  2*leafOutputProgram20.length+100

theorem leaf_materialize_eval20 {n : Nat} (answer : TwoSAT.TerminalColorData n) (hs : answer.state.length≤3*n) :
    BoundedRun d2Program15 [terminalVal15 answer,.nat n] materializeBody15
      (listVal ((materializeDataC answer).1.map colorVal15)) (leafMaterializeCoefficient20*(n+10)^10) := by
  obtain ⟨t,run,cost⟩ := materialize_source_execution15 d2Program15 d2_catalog_code15.branch.full.leafCode.reduction answer hs
  have materialized : (materializeDataC answer).2≤n*(10*n+17)+3 := by
    rw [materializeDataC_exact]
    exact (TwoSAT.materializeC_spec answer.query (10*n+13) (by
      intro u
      have bound := TwoSAT.TerminalColorData.query_bound answer u
      omega)).2
  have factor := materializeFactor_polynomial15 d2Program15 n
  have paid := cost.trans (Nat.mul_le_mul factor materialized)
  have num : (100000000*(d2Program15.length+1)*(n+10)^8)*(n*(10*n+17)+3)≤
      leafMaterializeCoefficient20*(n+10)^10 := by
    unfold leafMaterializeCoefficient20
    generalize d2Program15.length=N
    ring_nf
    omega
  exact ⟨t,run,paid.trans num⟩

theorem leaf_materialized_source20 (input : CanonicalInput19) :
    (leafFirstOrderC input.problem.graph input.problem.state).1.map (fun a => (materializeDataC a).1)=
      (leafSolve input.problem.graph input.problem.state).map (fun f => (List.finRange input.problem.vertices).map f) := by
  rw [←canonical_leaf_value19 input,Option.map_map]
  congr 1
  funext a
  rw [materializeDataC_exact]
  exact (TwoSAT.materializeC_spec a.query (3*a.state.length+input.problem.vertices+13)
    (fun u => TwoSAT.TerminalColorData.query_bound a u)).1

theorem leaf_output_data_eval20 (input : CanonicalInput19) :
    BoundedRun leafOutputProgram20
      [edgesVal input.problem.graph,stateVal input.problem.state,.nat input.problem.vertices] leafOutputBody20
      (colorOptionVal20 ((leafFirstOrderC input.problem.graph input.problem.state).1.map (fun a => (materializeDataC a).1)))
      (leafOutputCoefficient20*(input.problem.vertices+10)^32*(3^(mu input.problem.state)+1)^2) := by
  let P := leafOutputProgram20
  let n := input.problem.vertices
  let G := input.problem.graph
  let s := input.problem.state
  obtain ⟨t,run,bound⟩ := canonical_leaf_eval19 input
  obtain ⟨u,linked,charged⟩ := eval_append20 [(9870,leafOutputBody20)] run
  have args : Evals P [edgesVal G,stateVal s,.nat n] [.var 0,.var 1,.var 2]
      [edgesVal G,stateVal s,.nat n] 10 :=
    Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl) (Evals.nil _)))
  have call := Eval.call args (rfl : lookup P 190=some leafBody15) linked
  have firstPaid : u≤169*(leafMachineConstant19*(n+10)^32*(3^(mu s)+1)^2) := by
    have h := charged.trans (Nat.mul_le_mul_left (P.length+1) bound)
    exact h
  have colorsPositive : 1≤(3^(mu s)+1)^2 :=
    Nat.one_le_pow 2 (3^(mu s)+1) (Nat.succ_le_succ (Nat.zero_le _))
  have high : 1≤(n+10)^32*(3^(mu s)+1)^2 :=
    Nat.mul_le_mul (Nat.one_le_pow 32 (n+10) (by omega)) colorsPositive
  have p10 : (n+10)^10≤(n+10)^32*(3^(mu s)+1)^2 := by
    apply (Nat.pow_le_pow_right (by omega : 1≤n+10) (by decide : 10≤32)).trans
    exact Nat.le_mul_of_pos_right _ colorsPositive
  cases found : (leafFirstOrderC G s).1 with
  | none =>
    rw [found] at call
    let env := [Value.nil,edgesVal G,stateVal s,.nat n]
    have test : Eval P env (.isnil (.var 0)) (.nat 1) 2 := Eval.isnil_nil (Eval.var rfl)
    have finish := Eval.ite_pos
      (no := Expr.letE (.call 185 [.fst (.var 0),.var 3]) (.pair (.var 0) .nil))
      (by decide : (1:Nat)≠0) test (Eval.nil env)
    refine ⟨10+u+P.length+1+(2+1+(1:Nat).size+1)+1,?_,?_⟩
    · simpa only [leafOutputBody20,found,Option.map_none,colorOptionVal20] using Eval.letE call finish
    · simp only [Nat.size_one]
      unfold leafOutputCoefficient20
      change _≤(169*leafMachineConstant19+169*leafMaterializeCoefficient20+2*P.length+100)*(n+10)^32*(3^(mu s)+1)^2
      nlinarith
  | some answer =>
    rw [found] at call
    have answerLength : answer.state.length≤3*n :=
      (leafFirstOrderC_answer_sublist15 G s answer found).length_le.trans input.canonical.1
    obtain ⟨tm,em,bm⟩ := leaf_materialize_eval20 answer answerLength
    obtain ⟨um,materialize,matCharged⟩ := eval_append20 [(9870,leafOutputBody20)] em
    let env := [terminalOptionVal15 (some answer),edgesVal G,stateVal s,.nat n]
    have ma : Evals P env [.fst (.var 0),.var 3] [terminalVal15 answer,.nat n] 9 :=
      Evals.cons (Eval.fst (Eval.var rfl)) (Evals.cons (Eval.var rfl) (Evals.nil _))
    have matCall := Eval.call ma (rfl : lookup P 185=some materializeBody15) materialize
    let colors := listVal ((materializeDataC answer).1.map colorVal15)
    have output : Eval P (colors::env) (.pair (.var 0) .nil) (.pair colors .nil) 3 := Eval.pair (Eval.var rfl) (Eval.nil _)
    have test : Eval P env (.isnil (.var 0)) (.nat 0) 2 := Eval.isnil_pair (Eval.var rfl)
    have finish := Eval.ite_zero (yes := Expr.nil) test (Eval.letE matCall output)
    refine ⟨10+u+P.length+1+(2+(9+um+P.length+1+3+1)+1)+1,?_,?_⟩
    · simpa only [leafOutputBody20,found,Option.map_some,colorOptionVal20] using Eval.letE call finish
    · have paid : um≤169*(leafMaterializeCoefficient20*(n+10)^10) :=
        matCharged.trans (Nat.mul_le_mul_left (P.length+1) bm)
      have matBound := Nat.mul_le_mul_left (169*leafMaterializeCoefficient20) p10
      unfold leafOutputCoefficient20
      change _≤(169*leafMachineConstant19+169*leafMaterializeCoefficient20+2*P.length+100)*(n+10)^32*(3^(mu s)+1)^2
      nlinarith

theorem leaf_output_closed_eval20 (input : CanonicalInput19) :
    BoundedRun leafOutputProgram20
      [edgesVal input.problem.graph,stateVal input.problem.state,.nat input.problem.vertices] leafOutputBody20
      (colorOptionVal20 ((leafSolve input.problem.graph input.problem.state).map
        (fun f => (List.finRange input.problem.vertices).map f)))
      (leafOutputCoefficient20*(input.problem.vertices+10)^32*(3^(mu input.problem.state)+1)^2) := by
  simpa only [leaf_materialized_source20] using leaf_output_data_eval20 input

end SmallDiameterColoring.D3C65.Ordinary20
