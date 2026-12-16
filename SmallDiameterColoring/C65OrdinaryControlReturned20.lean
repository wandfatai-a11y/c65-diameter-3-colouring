import SmallDiameterColoring.C65OrdinaryControlSource20

namespace SmallDiameterColoring.D3C65.OrdinaryControl20
open Exec SIM14 SIM14.Propagation SIM14.Family15 SIM14.Catalog20 Solver18 Reconstruction20 SamplingRAM20
set_option maxRecDepth 12000
set_option maxHeartbeats 1000000

def applyReturnedBody20 : Expr :=.ite (.isnil (.var 0)) .nil
  (.pair (.call 9504 [.var 1,.fst (.var 0)]) .nil)

def returnedFee20 (P : Program) (n : Nat) : Nat :=frameFee20 P n+2*P.length+100

theorem apply_returned_execution20 (P : Program)
    (code:PreservesLookup20 reconstructionProgram20 P) (h9853:lookup P 9853=some liftBody20)
    (h9504:lookup P 9504=some applyFrameBody20) {p : Problem18} (b : NativeBranch20 p)
    (answer : Option (Coloring b.toBranch.child.vertices)) :
    BoundedRun P [answerVal20 answer,b.frameVal] applyReturnedBody20
      (answerVal20 (answer.map b.toBranch.lift)) (returnedFee20 P p.vertices) := by
  cases answer with
  | none =>
    have run:=Eval.ite_pos (p:=P)
      (no:=Expr.pair (.call 9504 [.var 1,.fst (.var 0)]) .nil) (by decide:(1:Nat)≠0)
      (Eval.isnil_nil (Eval.var (env:=[Value.nil,b.frameVal]) (i:=0) rfl)) (Eval.nil _)
    refine ⟨5,?_,?_⟩
    · simpa only [applyReturnedBody20,answerVal20,Option.map,Nat.size_one,Nat.reduceAdd] using run
    · unfold returnedFee20;omega
  | some f =>
    let env:=[answerVal20 (some f),b.frameVal]
    have frameRun:=native_frame_execution20 P code h9853 b f
    have args:Evals P env [.var 1,.fst (.var 0)] [b.frameVal,colorWords20 (coloringWords20 f)] 7 :=
      Evals.cons (Eval.var rfl) (Evals.cons (Eval.fst (Eval.var rfl)) (Evals.nil _))
    have called:=call_run20 args h9504 frameRun
    obtain ⟨t,ev,paid⟩:=called
    have test:Eval P env (.isnil (.var 0)) (.nat 0) 2 :=Eval.isnil_pair (Eval.var rfl)
    have run:=Eval.ite_zero (yes:=.nil) test (Eval.pair ev (Eval.nil _))
    refine ⟨2+(t+1+1)+1,?_,?_⟩
    · simpa only [applyReturnedBody20,answerVal20,Option.map,env] using run
    · unfold returnedFee20
      omega

def returnedEntries20 : Program :=[(9508,applyReturnedBody20)]
def returnedProgram20 : Program :=frameProgram20++returnedEntries20

theorem apply_returned_closed_execution20 {p : Problem18} (b : NativeBranch20 p)
    (answer : Option (Coloring b.toBranch.child.vertices)) :
    BoundedRun returnedProgram20 [answerVal20 answer,b.frameVal] applyReturnedBody20
      (answerVal20 (answer.map b.toBranch.lift)) (returnedFee20 returnedProgram20 p.vertices) := by
  apply apply_returned_execution20 _ _ rfl rfl
  intro label body h
  exact append_preserves_lookup20 frameProgram20 returnedEntries20 label body
    (append_preserves_lookup20 reconstructionProgram20 frameEntries20 label body h)

end SmallDiameterColoring.D3C65.OrdinaryControl20
