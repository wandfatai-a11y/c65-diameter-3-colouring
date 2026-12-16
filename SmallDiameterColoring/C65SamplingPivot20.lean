import SmallDiameterColoring.C65SamplingArgmax20

namespace SmallDiameterColoring.D3C65.SamplingRAM20
open Exec D3 SIM14 SIM14.Propagation SIM14.Family15 SamplingCost19
open SmallDiameterColoring.C65.Geometry17
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

def pivotArgmax20 : Expr := argmaxBody20 9490 9462
def pivotBody20 : Expr := .letE (.call 9403 [.var 0,.var 2]) (.call 9490 [.nil,.var 0,.var 2])
def pivotFactor20 (P : Program) (n : Nat) : Nat :=
  ternariesFactor20 P n+argmaxFactor20 P (sourceFactor20 P)+2*P.length+30

theorem pivot_eval20 {n : Nat} (P : Program) (code:SampleCode20 P)
    (h9410:lookup P 9410=some sumRowsBody20) (h9460:lookup P 9460=some sourceTestBody20)
    (h9461:lookup P 9461=some sourceScan20) (h9462:lookup P 9462=some sourceRowsBody20)
    (h9490:lookup P 9490=some pivotArgmax20) (initial : State n) (rows : List (Route n×Nat)) :
    BoundedRun P [stateVal initial,rowsVal20 rows,.nat n] pivotBody20
      (optionEnc20 (fun v:Fin n=>Value.nat v.val) (pivotRows19 initial rows).1)
      (pivotFactor20 P n*(pivotRows19 initial rows).2) := by
  let vertices:=ternaries19 initial
  let selected:=argmaxScan19 (fun v:Fin n=>sourceRows19 v rows) none vertices.1
  let env0:=[stateVal initial,rowsVal20 rows,Value.nat n]
  let env1:=vertexListVal vertices.1::env0
  obtain ⟨tv,hv,hV⟩:=ternaries_eval20 P code.h0 code.h100 code.h101 code.h9400 code.h9401 code.h9402 initial
  have av:Evals P env0 [.var 0,.var 2] [stateVal initial,.nat n] 7 :=
    Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl) (Evals.nil _))
  have ternaries:=Eval.call av code.h9403 hv
  obtain ⟨ta,ha,hA⟩:=argmax_eval20 P 9490 9462 sourceRowsBody20 h9490 h9462
    (fun v:Fin n=>Value.nat v.val) (fun v=>sourceRows19 v rows) (rowsVal20 rows) (sourceFactor20 P)
    (fun v=>source_rows_eval20 P h9410 h9460 h9461 v rows) none vertices.1
  have aa:Evals P env1 [.nil,.var 0,.var 2]
      [optionEnc20 (fun v:Fin n=>Value.nat v.val) none,vertexListVal vertices.1,rowsVal20 rows] 9 :=
    Evals.cons (Eval.nil _) (Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl) (Evals.nil _)))
  have argmax:=Eval.call aa h9490 ha
  refine ⟨7+tv+P.length+1+(9+ta+P.length+1)+1,?_,?_⟩
  · simpa only [pivotBody20,pivotRows19,vertices,selected,env0,env1,vertexListVal] using Eval.letE ternaries argmax
  · unfold pivotRows19 pivotFactor20
    dsimp only [vertices] at *
    nlinarith

def pivotEntries20 : Program := [(9490,pivotArgmax20),(9491,pivotBody20)]
def pivotProgram20 : Program := liveProgram20++pivotEntries20

theorem pivot_code20 : SampleCode20 pivotProgram20 :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

/-- The score callback is the actual finite-list source-load code, not an oracle. -/
theorem pivot_closed_eval20 {n : Nat} (initial : State n) (rows : List (Route n×Nat)) :
    BoundedRun pivotProgram20 [stateVal initial,rowsVal20 rows,.nat n] pivotBody20
      (optionEnc20 (fun v:Fin n=>Value.nat v.val) (pivotRows19 initial rows).1)
      (pivotFactor20 pivotProgram20 n*(pivotRows19 initial rows).2) :=
  pivot_eval20 pivotProgram20 pivot_code20 rfl rfl rfl rfl rfl initial rows

end SmallDiameterColoring.D3C65.SamplingRAM20
