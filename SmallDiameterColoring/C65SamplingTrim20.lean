import SmallDiameterColoring.C65SamplingRows20

namespace SmallDiameterColoring.D3C65.SamplingRAM20
open Exec D3 SIM14 SIM14.Propagation SIM14.Family15 SamplingCost19
open SmallDiameterColoring.C65.Geometry17
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

def cutoffCtx20 {n : Nat} (rows : List (Route n×Nat)) (p threshold : Nat) : Value :=
  listVal [rowsVal20 rows,.nat p,.nat threshold]

def cutoffRowBody20 : Expr :=
  .letE (.call 9413 [.fst (.fst (.var 0)),listField 1 0])
    (.letE (.call 9413 [.fst (.snd (.snd (.snd (.fst (.var 1))))),listField 2 0])
      (.letE (.bin .mul (.var 1) (listField 3 1))
        (.letE (.bin .mul (.var 1) (listField 4 1))
          (.letE (.bin .le (.var 1) (listField 5 2))
            (.letE (.bin .le (.var 1) (listField 6 2)) (andExpr (.var 1) (.var 0)))))))

def cutoffFactor20 (P : Program) : Nat := endpointFactor20 P+1000

theorem cutoff_row_eval20 {n : Nat} (P : Program)
    (h9410:lookup P 9410=some sumRowsBody20) (h9411:lookup P 9411=some endpointTestBody20)
    (h9412:lookup P 9412=some endpointScan20) (h9413:lookup P 9413=some endpointRowsBody20)
    (p threshold : Nat) (rows : List (Route n×Nat)) (row : Route n×Nat) :
    BoundedRun P [rowVal20 row,cutoffCtx20 rows p threshold] cutoffRowBody20
      (boolVal (cutoffRow19 p threshold rows row).1) (cutoffFactor20 P*(cutoffRow19 p threshold rows row).2) := by
  let l:=(endpointRows19 row.1.v rows).1
  let r:=(endpointRows19 row.1.w rows).1
  let x:=l*p
  let y:=r*p
  let a:=decide (x≤threshold)
  let b:=decide (y≤threshold)
  let env0:=[rowVal20 row,cutoffCtx20 rows p threshold]
  let env1:=Value.nat l::env0
  let env2:=Value.nat r::env1
  let env3:=Value.nat x::env2
  let env4:=Value.nat y::env3
  let env5:=boolVal a::env4
  let env6:=boolVal b::env5
  obtain ⟨tl,hl,hL⟩:=endpoint_rows_eval20 P h9410 h9411 h9412 row.1.v rows
  have al:Evals P env0 [.fst (.fst (.var 0)),listField 1 0] [.nat row.1.v.val,rowsVal20 rows] 9 :=
    Evals.cons (Eval.fst (Eval.fst (Eval.var rfl))) (Evals.cons (Eval.fst (Eval.var rfl)) (Evals.nil _))
  have left:=Eval.call al h9413 hl
  obtain ⟨tr,hr,hR⟩:=endpoint_rows_eval20 P h9410 h9411 h9412 row.1.w rows
  have ar:Evals P env1 [.fst (.snd (.snd (.snd (.fst (.var 1))))),listField 2 0]
      [.nat row.1.w.val,rowsVal20 rows] 14 :=
    Evals.cons (Eval.fst (Eval.snd (Eval.snd (Eval.snd (Eval.fst (Eval.var rfl))))))
      (Evals.cons (Eval.fst (Eval.var rfl)) (Evals.nil _))
  have right:=Eval.call ar h9413 hr
  have prodL:Eval P env2 (.bin .mul (.var 1) (listField 3 1)) (.nat x) (8+scalarCost .mul l p) :=
    Eval.bin .mul (Eval.var rfl) (Eval.fst (Eval.snd (Eval.var rfl)))
  have prodR:Eval P env3 (.bin .mul (.var 1) (listField 4 1)) (.nat y) (9+scalarCost .mul r p) :=
    Eval.bin .mul (Eval.var rfl) (Eval.fst (Eval.snd (Eval.var rfl)))
  have compL:Eval P env4 (.bin .le (.var 1) (listField 5 2)) (boolVal a) (11+scalarCost .le x threshold) := by
    simpa [a,evalOp,boolVal] using Eval.bin .le (Eval.var (p:=P) (env:=env4) (i:=1) rfl)
      (Eval.fst (Eval.snd (Eval.snd (Eval.var (p:=P) (env:=env4) (i:=5) rfl))))
  have compR:Eval P env5 (.bin .le (.var 1) (listField 6 2)) (boolVal b) (12+scalarCost .le y threshold) := by
    simpa [b,evalOp,boolVal] using Eval.bin .le (Eval.var (p:=P) (env:=env5) (i:=1) rfl)
      (Eval.fst (Eval.snd (Eval.snd (Eval.var (p:=P) (env:=env5) (i:=6) rfl))))
  have va:BoundedRun P env6 (.var 1) (boolVal a) 2 := ⟨_,Eval.var rfl,le_rfl⟩
  have vb:BoundedRun P env6 (.var 0) (boolVal b) 1 := ⟨_,Eval.var rfl,le_rfl⟩
  obtain ⟨tc,hc,hC⟩:=and_eval20 va vb
  refine ⟨(9+tl+P.length+1)+((14+tr+P.length+1)+((8+scalarCost .mul l p)+
    ((9+scalarCost .mul r p)+((11+scalarCost .le x threshold)+((12+scalarCost .le y threshold)+tc+1)+1)+1)+1)+1)+1,?_,?_⟩
  · simpa only [cutoffRowBody20,cutoffRow19,mul19,natOp19,le19,evalOp,l,r,x,y,a,b,env0,env1,env2,env3,env4,env5,env6] using
      Eval.letE left (Eval.letE right (Eval.letE prodL (Eval.letE prodR (Eval.letE compL (Eval.letE compR hc)))))
  · unfold cutoffFactor20 cutoffRow19
    dsimp only [mul19,natOp19,le19,evalOp,l,r,x,y] at *
    unfold endpointFactor20 loopFactor sumFactor20 at *
    nlinarith

def trimScan20 : Expr := filterLoopBody 9415 9414
def trimRowsBody20 : Expr := .call 9415 [.var 0,exprList [.var 0,.var 1,.var 2]]
def trimFactor20 (P : Program) : Nat := loopFactor P (cutoffFactor20 P)+P.length+30

theorem trim_rows_eval20 {n : Nat} (P : Program)
    (h9410:lookup P 9410=some sumRowsBody20) (h9411:lookup P 9411=some endpointTestBody20)
    (h9412:lookup P 9412=some endpointScan20) (h9413:lookup P 9413=some endpointRowsBody20)
    (h9414:lookup P 9414=some cutoffRowBody20) (h9415:lookup P 9415=some trimScan20)
    (p threshold : Nat) (rows : List (Route n×Nat)) :
    BoundedRun P [rowsVal20 rows,.nat p,.nat threshold] trimRowsBody20
      (rowsVal20 (Costed.filterM (cutoffRow19 p threshold rows) rows).1)
      (trimFactor20 P*(Costed.filterM (cutoffRow19 p threshold rows) rows).2) := by
  obtain ⟨tf,hf,hF⟩:=filter_loop_execution P 9415 9414 cutoffRowBody20 h9415 h9414 rowVal20
    (cutoffRow19 p threshold rows) rows (cutoffCtx20 rows p threshold) (cutoffFactor20 P)
    (by intro row hr;exact cutoff_row_eval20 P h9410 h9411 h9412 h9413 p threshold rows row)
  have args:Evals P [rowsVal20 rows,.nat p,.nat threshold] [.var 0,exprList [.var 0,.var 1,.var 2]]
      [rowsVal20 rows,cutoffCtx20 rows p threshold] 14 :=
    Evals.cons (Eval.var rfl) (Evals.cons (Eval.pair (Eval.var rfl) (Eval.pair (Eval.var rfl)
      (Eval.pair (Eval.var rfl) (Eval.nil _)))) (Evals.nil _))
  have positive:1≤(Costed.filterM (cutoffRow19 p threshold rows) rows).2 := by
    cases rows <;> simp only [Costed.filterM,Costed.filterMapM] <;> omega
  refine ⟨14+tf+P.length+1,Eval.call args h9415 hf,?_⟩
  unfold trimFactor20
  nlinarith

def trimEntries20 : Program := [(9414,cutoffRowBody20),(9415,trimScan20),(9416,trimRowsBody20)]
def trimProgram20 : Program := rowProgram20++trimEntries20

theorem trim_rows_closed_eval20 {n : Nat} (p threshold : Nat) (rows : List (Route n×Nat)) :
    BoundedRun trimProgram20 [rowsVal20 rows,.nat p,.nat threshold] trimRowsBody20
      (rowsVal20 (Costed.filterM (cutoffRow19 p threshold rows) rows).1)
      (trimFactor20 trimProgram20*(Costed.filterM (cutoffRow19 p threshold rows) rows).2) :=
  trim_rows_eval20 trimProgram20 rfl rfl rfl rfl rfl rfl p threshold rows

end SmallDiameterColoring.D3C65.SamplingRAM20
