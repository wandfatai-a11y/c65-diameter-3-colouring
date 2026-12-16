import SmallDiameterColoring.C65GeometryQueries20
import SmallDiameterColoring.CandidateLoops15

namespace SmallDiameterColoring.D3C65.GeometryRAM20
open Exec D3 SIM14 SIM14.Propagation SIM14.Arithmetic SIM14.Family15 SamplingCost19
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

def pairMakeBody20 : Expr := .pair (.var 1) (.var 0)
def pairMapBody20 : Expr := mapLoopBody 9803 9802
def pairRowBody20 : Expr := .call 9803 [.var 1,.var 0]
def pairFlatBody20 : Expr := flatLoopBody 9805 9804
def allPairsBody20 : Expr := .letE (.call 101 [.var 0]) (.call 9805 [.var 0,.var 0])

def pairRowFactor20 (P : Program) : Nat := loopFactor P 4+P.length+20
def pairFactor20 (P : Program) : Nat := loopFactor P (pairRowFactor20 P)+P.length+100

theorem pair_row_eval20 {n : Nat} (P : Program)
    (h9802 : lookup P 9802=some pairMakeBody20) (h9803 : lookup P 9803=some pairMapBody20)
    (u : Fin n) (vs : List (Fin n)) :
    BoundedRun P [.nat u.val,listVal ((vs.map Fin.val).map Value.nat)] pairRowBody20
      (pairsVal ((Costed.mapM (fun v : Fin n => ((u,v),1)) vs).1.map indexPair))
      (pairRowFactor20 P*(Costed.mapM (fun v : Fin n => ((u,v),1)) vs).2) := by
  have each : ∀v∈vs, BoundedRun P [.nat v.val,.nat u.val] pairMakeBody20
      (pairVal (indexPair (u,v))) (4*(1:Nat)) := by
    intro v hv
    exact ⟨4,Eval.pair (Eval.var rfl) (Eval.var rfl),le_rfl⟩
  obtain ⟨t,ev,bt⟩:=map_loop_execution P 9803 9802 pairMakeBody20 h9803 h9802
    (fun v : Fin n => Value.nat v.val) (fun e : Fin n×Fin n => pairVal (indexPair e))
    (fun v : Fin n => ((u,v),1)) vs (.nat u.val) 4 each
  have args : Evals P [.nat u.val,listVal ((vs.map Fin.val).map Value.nat)]
      [.var 1,.var 0] [listVal ((vs.map Fin.val).map Value.nat),.nat u.val] 6 :=
    Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl) (Evals.nil _))
  have positive : 1≤(Costed.mapM (fun v : Fin n => ((u,v),1)) vs).2 := by
    cases vs <;> simp only [Costed.mapM] <;> omega
  refine ⟨6+t+P.length+1,?_,?_⟩
  · have run:=Eval.call args h9803 (by simpa only [pairsVal,List.map_map,Function.comp_def] using ev)
    simpa only [pairRowBody20,pairsVal,List.map_map,Function.comp_def] using run
  · unfold pairRowFactor20
    nlinarith

theorem all_pairs_eval20 {n : Nat} (P : Program)
    (h100 : lookup P 100=some appendBody) (h101 : lookup P 101=some rangeBody)
    (h9802 : lookup P 9802=some pairMakeBody20) (h9803 : lookup P 9803=some pairMapBody20)
    (h9804 : lookup P 9804=some pairRowBody20) (h9805 : lookup P 9805=some pairFlatBody20) :
    BoundedRun P [.nat n] allPairsBody20 (pairsVal ((allPairs19 n).1.map indexPair))
      (rangeTime P n+pairFactor20 P*(allPairs19 n).2+2*P.length+20) := by
  let vs:=List.finRange n
  let f:=fun u : Fin n => Costed.mapM (fun v : Fin n => ((u,v),1)) vs
  obtain ⟨t,ev,bt⟩:=flat_loop_execution P 9805 9804 pairRowBody20 h9805 h9804 h100
    (fun v : Fin n => Value.nat v.val) (fun e : Fin n×Fin n => pairVal (indexPair e)) f vs
    (listVal ((vs.map Fin.val).map Value.nat)) (pairRowFactor20 P)
    (by intro u hu;simpa only [f,vs,pairsVal,List.map_map,Function.comp_def] using pair_row_eval20 P h9802 h9803 u vs)
  have same : (Costed.flatMapM f vs).1=(allPairs19 n).1 := by rfl
  have hcost : (Costed.flatMapM f vs).2≤(allPairs19 n).2 := by
    dsimp only [allPairs19,rangeFin19,f,vs];omega
  have range:=range_body_execution P h100 h101 n
  have argsR : Evals P [.nat n] [.var 0] [.nat n] 3 := Evals.cons (Eval.var rfl) (Evals.nil _)
  let env:=listVal ((vs.map Fin.val).map Value.nat)::[Value.nat n]
  have args : Evals P env [.var 0,.var 0]
      [listVal ((vs.map Fin.val).map Value.nat),listVal ((vs.map Fin.val).map Value.nat)] 5 :=
    Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl) (Evals.nil _))
  have flat : Eval P [listVal ((vs.map Fin.val).map Value.nat),listVal ((vs.map Fin.val).map Value.nat)] pairFlatBody20 (pairsVal ((allPairs19 n).1.map indexPair)) t := by
    simpa only [pairsVal,List.map_map,Function.comp_def,same] using ev
  refine ⟨3+rangeTime P n+P.length+1+(5+t+P.length+1)+1,?_,?_⟩
  · have range' : Eval P [.nat n] rangeBody (listVal ((vs.map Fin.val).map Value.nat)) (rangeTime P n) := by
      simpa only [vs,List.map_coe_finRange] using range
    exact Eval.letE (Eval.call argsR h101 range') (Eval.call args h9805 flat)
  · have bound:=bt.trans (Nat.mul_le_mul_left _ hcost)
    unfold pairFactor20
    nlinarith

end SmallDiameterColoring.D3C65.GeometryRAM20
