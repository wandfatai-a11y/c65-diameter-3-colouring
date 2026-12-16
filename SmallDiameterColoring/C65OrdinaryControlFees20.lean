import SmallDiameterColoring.C65OrdinaryControlScan20
import SmallDiameterColoring.C65OrdinaryLeafOutput20

namespace SmallDiameterColoring.D3C65.OrdinaryControl20
open Exec SIM14 SIM14.Propagation SIM14.Family15 SIM14.Catalog20 Solver18 Reconstruction20 SamplingRAM20 Ordinary19
set_option maxRecDepth 12000
set_option maxHeartbeats 1000000

def leafFee20 (P : Program) (p : Problem18) : Nat :=
  (P.length+1)*(Ordinary20.leafOutputCoefficient20*(p.vertices+10)^32*(3^p.measure+1)^2)

theorem leaf_answer_encoding20 {n : Nat} (a : Option (Coloring n)) :
    Ordinary20.colorOptionVal20 (a.map (fun f=>(List.finRange n).map f))=answerVal20 a := by
  cases a with
  | none =>rfl
  | some f =>simp only [Ordinary20.colorOptionVal20,Option.map,answerVal20,coloringWords20,colorWords20,
      SIM14.SAT.colorVal15,List.map_map,Function.comp_def]

theorem control_leaf_execution20 (P : Program)
    (code:PreservesLookup20 Ordinary20.leafOutputProgram20 P) (p : Problem18) (hc:Canonical19 p) :
    BoundedRun P [edgesVal p.graph,stateVal p.state,.nat p.vertices] Ordinary20.leafOutputBody20
      (answerVal20 (Sampling.leafSolve p.graph p.state)) (leafFee20 P p) := by
  obtain ⟨t,run,paid⟩:=Ordinary20.leaf_output_closed_eval20 ⟨p,hc⟩
  obtain ⟨u,translated,hu⟩:=eval_transport20 code run
  rw [leaf_answer_encoding20] at translated
  exact ⟨u,translated,hu.trans (Nat.mul_le_mul_left _ paid)⟩

def rejectFee20 (P : Program) (p : Problem18) : Nat :=
  rejectFactor20 P p.vertices*(SamplingCost19.reject19 p.state).2

def solveOverhead20 (P : Program) (fuel : Nat) : Nat :=
  4*P.length+scalarCost .eq fuel 0+scalarCost .sub fuel 1+200

/-- Additive operational envelope. Leaf enumeration is charged only at actual
terminal calls; in particular it is not added at each expanding large node. -/
def solvePrice20 (P : Program) (nodeTariff : Problem18→Nat) : Nat→Problem18→Nat
  | 0,p =>leafFee20 P p+solveOverhead20 P 0
  | k+1,p =>rejectFee20 P p+nodeTariff p+solveOverhead20 P (k+1)+
    (match nativeExpansion20 p with
    | none =>leafFee20 P p
    | some bs =>scanPrice20 P p.vertices (fun b=>solvePrice20 P nodeTariff k b.toBranch.child) bs)

theorem solve_zero_price20 (L C eq sub : Nat) :
    (5+eq)+(10+L+C+1)+2≤L+(4*C+eq+sub+200) := by omega

theorem solve_none_price20 (R N L C eq sub : Nat) :
    (5+eq)+((8+R+C+1)+(1+((13+N+C+1)+(2+(16+L+C+1)+2)+1)+1)+1)+1≤
      R+N+(4*C+eq+sub+200)+L := by omega

theorem solve_some_price20 (R N S C eq sub : Nat) :
    (5+eq)+((8+R+C+1)+(1+((13+N+C+1)+(2+((8+sub)+(7+S+C+1)+1)+1)+1)+1)+1)+1≤
      R+N+(4*C+eq+sub+200)+S := by omega

end SmallDiameterColoring.D3C65.OrdinaryControl20
