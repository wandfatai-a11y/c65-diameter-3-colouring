import SmallDiameterColoring.C65SamplingArithmetic20
import SmallDiameterColoring.C65DegreeReuse20

namespace SmallDiameterColoring.D3C65.SamplingRAM20
open Exec D3 SIM14 SIM14.Propagation SIM14.Family15 SamplingCost19 GeometryRAM20
open SmallDiameterColoring.C65.Geometry17
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

def weightCtx20 {n : Nat} (G : EGraph n) (s : State n) (D : Nat) : Value :=
  listVal [edgesVal G,stateVal s,.nat n,.nat D]

def weightRow20 {n : Nat} (G : EGraph n) (s : State n) (D : Nat) (r : Route n) : Costed.Run (Route n×Nat) :=
  let d:=degree19 G s r.a
  let w:=div19 D d.1
  ((r,w.1),d.2+w.2+1)

def weightRowBody20 : Expr :=
  .letE (.call 22 [listField 1 0,listField 1 1,listField 0 1,listField 1 2])
    (.pair (.var 1) (.bin .div (listField 2 3) (.var 0)))

def weightFactor20 (P : Program) (n : Nat) : Nat := degreeFactor20 P n+P.length+100

theorem weight_row_eval20 {n : Nat} (P : Program)
    (h0:lookup P 0=some memPairBody) (h14:lookup P 14=some muScanBody)
    (h20:lookup P 20=some ternaryBody15) (h21:lookup P 21=some degreeScanBody15)
    (h22:lookup P 22=some degreeBody15) (h100:lookup P 100=some Arithmetic.appendBody)
    (h101:lookup P 101=some Arithmetic.rangeBody)
    (G : EGraph n) (s : State n) (hs:s.length≤3*n) (he:G.edges.length≤n*n) (D : Nat) (r : Route n) :
    BoundedRun P [routeVal20 r,weightCtx20 G s D] weightRowBody20 (rowVal20 (weightRow20 G s D r).1)
      (weightFactor20 P n*(weightRow20 G s D r).2) := by
  let d:=(degree19 G s r.a).1
  let w:=D/d
  let env0:=[routeVal20 r,weightCtx20 G s D]
  let env1:=Value.nat d::env0
  obtain ⟨td,hd,hD⟩:=degree_counter_eval20 P h0 h14 h20 h21 h100 h101 G s hs he r.a
  have args:Evals P env0 [listField 1 0,listField 1 1,listField 0 1,listField 1 2]
      [edgesVal G,stateVal s,.nat r.a.val,.nat n] 20 :=
    Evals.cons (Eval.fst (Eval.var rfl))
      (Evals.cons (Eval.fst (Eval.snd (Eval.var rfl)))
        (Evals.cons (Eval.fst (Eval.snd (Eval.var rfl)))
          (Evals.cons (Eval.fst (Eval.snd (Eval.snd (Eval.var rfl)))) (Evals.nil _))))
  have degree:=Eval.call args h22 hd
  have quotient:Eval P env1 (.bin .div (listField 2 3) (.var 0)) (.nat w) (8+scalarCost .div D d) :=
    Eval.bin .div (Eval.fst (Eval.snd (Eval.snd (Eval.snd (Eval.var rfl))))) (Eval.var rfl)
  have row:=Eval.pair (Eval.var (p:=P) (env:=env1) (i:=1) rfl) quotient
  refine ⟨(20+td+P.length+1)+(2+(8+scalarCost .div D d)+1)+1,?_,?_⟩
  · simpa only [weightRowBody20,weightRow20,div19,natOp19,evalOp,rowVal20,d,w,env0,env1] using Eval.letE degree row
  · unfold weightRow20 weightFactor20
    dsimp only [div19,natOp19,d]
    nlinarith

def weightScan20 : Expr := mapLoopBody 9422 9421

theorem weight_rows_eval20 {n : Nat} (P : Program)
    (h0:lookup P 0=some memPairBody) (h14:lookup P 14=some muScanBody)
    (h20:lookup P 20=some ternaryBody15) (h21:lookup P 21=some degreeScanBody15)
    (h22:lookup P 22=some degreeBody15) (h100:lookup P 100=some Arithmetic.appendBody)
    (h101:lookup P 101=some Arithmetic.rangeBody)
    (h9421:lookup P 9421=some weightRowBody20) (h9422:lookup P 9422=some weightScan20)
    (G : EGraph n) (s : State n) (hs:s.length≤3*n) (he:G.edges.length≤n*n) (D : Nat) (routes : List (Route n)) :
    BoundedRun P [listVal (routes.map routeVal20),weightCtx20 G s D] weightScan20
      (rowsVal20 (Costed.mapM (weightRow20 G s D) routes).1)
      (loopFactor P (weightFactor20 P n)*(Costed.mapM (weightRow20 G s D) routes).2) :=
  map_loop_execution P 9422 9421 weightRowBody20 h9422 h9421 routeVal20 rowVal20 (weightRow20 G s D) routes
    (weightCtx20 G s D) (weightFactor20 P n)
    (by intro r hr;exact weight_row_eval20 P h0 h14 h20 h21 h22 h100 h101 G s hs he D r)

def weightEntries20 : Program := [(9421,weightRowBody20),(9422,weightScan20)]
def weightProgram20 : Program := arithmeticProgram20++weightEntries20

theorem weight_rows_closed_eval20 {n : Nat} (G : EGraph n) (s : State n) (hs:s.length≤3*n)
    (he:G.edges.length≤n*n) (D : Nat) (routes : List (Route n)) :
    BoundedRun weightProgram20 [listVal (routes.map routeVal20),weightCtx20 G s D] weightScan20
      (rowsVal20 (Costed.mapM (weightRow20 G s D) routes).1)
      (loopFactor weightProgram20 (weightFactor20 weightProgram20 n)*(Costed.mapM (weightRow20 G s D) routes).2) :=
  weight_rows_eval20 weightProgram20 rfl rfl rfl rfl rfl rfl rfl rfl rfl G s hs he D routes

end SmallDiameterColoring.D3C65.SamplingRAM20
