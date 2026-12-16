import SmallDiameterColoring.C65GeometryOrientation20
import SmallDiameterColoring.C65SamplingSample20

namespace SmallDiameterColoring.D3C65.GeometryRAM20
open Exec D3 SIM14 SIM14.Propagation SIM14.Arithmetic SIM14.Family15 SamplingCost19 SamplingRAM20
open SmallDiameterColoring.C65.Geometry17
set_option maxRecDepth 12000
set_option maxHeartbeats 3000000

def selectedMapBody20 : Expr := mapLoopBody 9822 9821

def selectedPathsBody20 : Expr := .letE (.call 9818 [.var 0,.var 1,.var 2])
  (.call 9822 [.var 0,.pair (.var 1) (.pair (.var 2) (.var 3))])

def pathsRAMBudget20 (P : Program) (n L e : Nat) : Nat :=
  canonicalRAMBudget20 P n L e+loopFactor P (orientedRAMBudget20 P n L e)*
    (n*n*(orientedBudget19 n L e+3)+1)+2*P.length+50

structure PathsCode20 (P : Program) : Prop extends OrientationCode20 P where
  h9815 : lookup P 9815=some exactThreeBody20
  h9816 : lookup P 9816=some canonicalTestBody20
  h9817 : lookup P 9817=some canonicalFilterBody20
  h9818 : lookup P 9818=some canonicalBody20
  h9821 : lookup P 9821=some orientedBody20
  h9822 : lookup P 9822=some selectedMapBody20

theorem selected_paths_eval20 {n : Nat} (P : Program) (code : PathsCode20 P)
    (G : EGraph n) (s : State n) (hs : s.length≤3*n) (he : G.edges.length≤n*n) :
    BoundedRun P [edgesVal G,stateVal s,.nat n] selectedPathsBody20
      (listVal ((selectedPaths19 G s).1.map routeVal20)) (pathsRAMBudget20 P n s.length G.edges.length) := by
  let xs:=(canonical19 G s).1
  have each : ∀e∈xs, BoundedRun P [pairVal (indexPair e),graphContext20 G s] orientedBody20
      (routeVal20 (oriented19 G s e).1) (orientedRAMBudget20 P n s.length G.edges.length*(oriented19 G s e).2) := by
    intro e member
    obtain ⟨t,ev,bt⟩:=oriented_eval20 P code.toOrientationCode20 G s hs he e.1 e.2
    have positive : 1≤(oriented19 G s e).2 := by dsimp only [oriented19];omega
    exact ⟨t,ev,bt.trans (by nlinarith)⟩
  obtain ⟨tm,em,bm⟩:=map_loop_execution P 9822 9821 orientedBody20 code.h9822 code.h9821
    (fun e : Fin n×Fin n => pairVal (indexPair e)) routeVal20 (oriented19 G s) xs (graphContext20 G s)
    (orientedRAMBudget20 P n s.length G.edges.length) each
  have bound:=Costed.mapM_bound (oriented19 G s) xs (orientedBudget19 n s.length G.edges.length)
    (by intro e member;exact oriented_bound19 G s e)
  have count : xs.length≤n*n := by
    dsimp only [xs]
    rw [canonical_value19,canonicalPairs]
    exact (List.length_filter_le _ _).trans (allPairs_length n).le
  have limit:=bound.trans (Nat.add_le_add_right (Nat.mul_le_mul_right _ count) 1)
  have mbound:=bm.trans (Nat.mul_le_mul_left _ limit)
  obtain ⟨tc,ec,bc⟩:=canonical_eval20 P code.toGeometryCode20 code.h9815 code.h9816 code.h9817 G s
  let env0:=[edgesVal G,stateVal s,.nat n]
  let env1:=pairsVal (xs.map indexPair)::env0
  have ac:Evals P env0 [.var 0,.var 1,.var 2] [edgesVal G,stateVal s,.nat n] 10 :=
    Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl) (Evals.nil _)))
  have am:Evals P env1 [.var 0,.pair (.var 1) (.pair (.var 2) (.var 3))]
      [pairsVal (xs.map indexPair),graphContext20 G s] 15 :=
    Evals.cons (Eval.var rfl) (Evals.cons (Eval.pair (Eval.var rfl)
      (Eval.pair (Eval.var rfl) (Eval.var rfl))) (Evals.nil _))
  have maprun : Eval P [pairsVal (xs.map indexPair),graphContext20 G s] selectedMapBody20
      (listVal ((selectedPaths19 G s).1.map routeVal20)) tm := by
    simpa only [selectedMapBody20,selectedPaths19,xs,pairsVal,List.map_map,Function.comp_def] using em
  refine ⟨10+tc+P.length+1+(15+tm+P.length+1)+1,?_,?_⟩
  · exact Eval.letE (Eval.call ac code.h9818 ec) (Eval.call am code.h9822 maprun)
  · unfold pathsRAMBudget20
    nlinarith

def geometryEntries20 : Program :=
  [(9800,edgeBody20),(9801,interiorBody20),(9802,pairMakeBody20),(9803,pairMapBody20),
   (9804,pairRowBody20),(9805,pairFlatBody20),(9806,allPairsBody20),
   (9810,radiusWitnessBody20),(9811,radiusFilterBody20),(9812,radiusBody20),
   (9813,interiorAdapterBody20),(9814,interiorFilterBody20),(9815,exactThreeBody20),
   (9816,canonicalTestBody20),(9817,canonicalFilterBody20),(9818,canonicalBody20),
   (9819,rawChoiceBody20),(9821,orientedBody20),(9822,selectedMapBody20),(9823,selectedPathsBody20)]

def geometryProgram20 : Program := samplingProgram20++geometryEntries20

theorem geometry_program_length20 : geometryProgram20.length=192 := by rfl

theorem geometry_code20 : PathsCode20 geometryProgram20 := by
  constructor
  · constructor
    · constructor <;> rfl
    all_goals rfl
  all_goals rfl

theorem selected_paths_closed_eval20 {n : Nat} (G : EGraph n) (s : State n)
    (hs : s.length≤3*n) (he : G.edges.length≤n*n) :
    BoundedRun geometryProgram20 [edgesVal G,stateVal s,.nat n] selectedPathsBody20
      (listVal ((selectedPaths G s).map routeVal20)) (pathsRAMBudget20 geometryProgram20 n s.length G.edges.length) := by
  simpa only [selected_paths_value19] using selected_paths_eval20 geometryProgram20 geometry_code20 G s hs he

end SmallDiameterColoring.D3C65.GeometryRAM20
