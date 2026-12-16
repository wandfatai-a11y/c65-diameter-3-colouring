import SmallDiameterColoring.C65SamplingWeights20
import SmallDiameterColoring.C65GeometrySelected20

namespace SmallDiameterColoring.D3C65.SamplingRAM20
open Exec D3 SIM14 SIM14.Propagation SIM14.Family15 SamplingCost19 GeometryRAM20
set_option maxHeartbeats 3000000
set_option maxRecDepth 12000

def weightedPathsBody20 : Expr := .letE (.call 9823 [.var 0,.var 1,.var 2])
  (.letE (.call 9420 [.var 3]) (.call 9422 [.var 1,exprList [.var 2,.var 3,.var 4,.var 0]]))

def preparationFactor20 (P : Program) (n L e : Nat) : Nat := pathsRAMBudget20 P n L e+
  factorialFactor20 P+loopFactor P (weightFactor20 P n)+3*P.length+100

theorem weighted_paths_eval20 {n : Nat} (P : Program) (code:PathsCode20 P)
    (h9823:lookup P 9823=some selectedPathsBody20) (h9420:lookup P 9420=some factorialBody20)
    (h9421:lookup P 9421=some weightRowBody20) (h9422:lookup P 9422=some weightScan20)
    (G : EGraph n) (s : State n) (hs:s.length≤3*n) (he:G.edges.length≤n*n) :
    BoundedRun P [edgesVal G,stateVal s,.nat n] weightedPathsBody20 (rowsVal20 (weightedPaths19 G s).1)
      (preparationFactor20 P n s.length G.edges.length*(weightedPaths19 G s).2) := by
  let paths:=selectedPaths19 G s
  let D:=factorialC19 n
  let weights:=Costed.mapM (weightRow20 G s D.1) paths.1
  let env0:=[edgesVal G,stateVal s,Value.nat n]
  let env1:=listVal (paths.1.map routeVal20)::env0
  let env2:=Value.nat D.1::env1
  obtain ⟨tp,hp,hP⟩:=selected_paths_eval20 P code G s hs he
  have ap:Evals P env0 [.var 0,.var 1,.var 2] [edgesVal G,stateVal s,.nat n] 10 :=
    Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl) (Evals.nil _)))
  have pathsRun:=Eval.call ap h9823 hp
  obtain ⟨td,hd,hD⟩:=factorial_eval20 P h9420 n
  have ad:Evals P env1 [.var 3] [.nat n] 6 := Evals.cons (Eval.var rfl) (Evals.nil _)
  have factorialRun:=Eval.call ad h9420 hd
  obtain ⟨tw,hw,hW⟩:=weight_rows_eval20 P code.h0 code.h14 code.h20 code.h21 code.h22 code.h100 code.h101
    h9421 h9422 G s hs he D.1 paths.1
  have aw:Evals P env2 [.var 1,exprList [.var 2,.var 3,.var 4,.var 0]]
      [listVal (paths.1.map routeVal20),weightCtx20 G s D.1] 23 :=
    Evals.cons (Eval.var rfl) (Evals.cons (Eval.pair (Eval.var rfl) (Eval.pair (Eval.var rfl)
      (Eval.pair (Eval.var rfl) (Eval.pair (Eval.var rfl) (Eval.nil _))))) (Evals.nil _))
  have weightsRun:=Eval.call aw h9422 hw
  refine ⟨10+tp+P.length+1+(6+td+P.length+1+(23+tw+P.length+1)+1)+1,?_,?_⟩
  · simpa only [weightedPathsBody20,weightedPaths19,weightRow20,paths,D,weights,env0,env1,env2] using
      Eval.letE pathsRun (Eval.letE factorialRun weightsRun)
  · change _≤preparationFactor20 P n s.length G.edges.length*(paths.2+D.2+weights.2+2)
    change td≤factorialFactor20 P*D.2 at hD
    change tw≤loopFactor P (weightFactor20 P n)*weights.2 at hW
    unfold preparationFactor20
    nlinarith

def preparationEntries20 : Program := [(9423,weightedPathsBody20)]
def preparationProgram20 : Program := weightProgram20++geometryEntries20++preparationEntries20

theorem preparation_code20 : PathsCode20 preparationProgram20 := by
  constructor
  · constructor
    · constructor <;> rfl
    all_goals rfl
  all_goals rfl

theorem weighted_paths_closed_eval20 {n : Nat} (G : EGraph n) (s : State n)
    (hs:s.length≤3*n) (he:G.edges.length≤n*n) :
    BoundedRun preparationProgram20 [edgesVal G,stateVal s,.nat n] weightedPathsBody20 (rowsVal20 (weightedPaths19 G s).1)
      (preparationFactor20 preparationProgram20 n s.length G.edges.length*(weightedPaths19 G s).2) :=
  weighted_paths_eval20 preparationProgram20 preparation_code20 rfl rfl rfl rfl G s hs he

end SmallDiameterColoring.D3C65.SamplingRAM20
