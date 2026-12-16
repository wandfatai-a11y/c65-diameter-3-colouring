import SmallDiameterColoring.C65OrdinaryControlData20
import SmallDiameterColoring.C65SamplingControl20

namespace SmallDiameterColoring.D3C65.OrdinaryControl20
open Exec D3 SIM14 SIM14.Propagation SIM14.Family15 Solver18 SamplingRAM20
set_option maxRecDepth 12000
set_option maxHeartbeats 1000000

def sameFrameCtx20 (p : Problem18) : Value :=.pair (edgesVal p.graph) (.nat p.vertices)

def packStateBody20 : Expr := .pair (exprList [.snd (.var 1),.fst (.var 1),.var 0]) (.pair (.lit 0) .nil)
def packStatesBody20 : Expr :=mapLoopBody 9501 9500

def sameBranchesVal20 (p : Problem18) (states : List (State p.vertices)) : Value :=
  listVal (states.map (fun s=>(NativeBranch20.same p s).value))

theorem pack_state_execution20 (P : Program) (p : Problem18) (s : State p.vertices) :
    Eval P [stateVal s,sameFrameCtx20 p] packStateBody20 (NativeBranch20.same p s).value 15 := by
  simpa only [packStateBody20,sameFrameCtx20,NativeBranch20.value,NativeBranch20.frameVal,
    NativeBranch20.child,problemVal20,exprList,listVal,Nat.size_zero,Nat.reduceAdd] using
    Eval.pair (Eval.pair (Eval.snd (Eval.var (p:=P) (i:=1) rfl))
      (Eval.pair (Eval.fst (Eval.var (p:=P) (i:=1) rfl))
        (Eval.pair (Eval.var (p:=P) (i:=0) rfl) (Eval.nil _)))) (Eval.pair (Eval.lit _ 0) (Eval.nil _))

theorem pack_mapper_cost20 {α : Type} (xs : List α) :
    (Costed.mapM (fun x=>(x,1)) xs).2=4*xs.length+1 := by
  induction xs with
  | nil =>rfl
  | cons x xs ih =>simp only [Costed.mapM,List.length_cons] at *;omega

theorem pack_states_execution20 (P : Program) (h9500:lookup P 9500=some packStateBody20)
    (h9501:lookup P 9501=some packStatesBody20) (p : Problem18) (states : List (State p.vertices)) :
    BoundedRun P [statesVal15 states,sameFrameCtx20 p] packStatesBody20
      (sameBranchesVal20 p states) (loopFactor P 15*(4*states.length+1)) := by
  obtain ⟨t,run,paid⟩:=map_loop_execution P 9501 9500 packStateBody20 h9501 h9500 stateVal
    (fun s=>(NativeBranch20.same p s).value) (fun s=>(s,1)) states (sameFrameCtx20 p) 15
    (by intro s hs;exact ⟨15,pack_state_execution20 P p s,le_rfl⟩)
  refine ⟨t,?_,?_⟩
  · simpa only [packStatesBody20,statesVal15,sameBranchesVal20,Costed.mapM_value,List.map_map,Function.comp_def,List.map_id_fun] using run
  · simpa only [pack_mapper_cost20] using paid

def packEntries20 : Program :=[(9500,packStateBody20),(9501,packStatesBody20)]
def packProgram20 : Program :=SIM14.D2Program15.d2Program15++packEntries20

theorem pack_states_closed_execution20 (p : Problem18) (states : List (State p.vertices)) :
    BoundedRun packProgram20 [statesVal15 states,sameFrameCtx20 p] packStatesBody20
      (sameBranchesVal20 p states) (loopFactor packProgram20 15*(4*states.length+1)) :=
  pack_states_execution20 packProgram20 rfl rfl p states

end SmallDiameterColoring.D3C65.OrdinaryControl20
