import SmallDiameterColoring.C65OrdinaryControlPack20

namespace SmallDiameterColoring.D3C65.OrdinaryControl20
open Exec SIM14 SIM14.Propagation SIM14.Family15 SIM14.Catalog20 Solver18 Reconstruction20
set_option maxRecDepth 12000
set_option maxHeartbeats 1000000

/-- [frame,child color words]. Tag zero is identity; tag one invokes the closed
owner reconstruction routine on a finite color list. -/
def applyFrameBody20 : Expr := .ite (.fst (.var 0))
  (.call 9853 [listField 0 1,listField 0 2,.var 1,listField 0 3]) (.var 1)

def frameFee20 (P : Program) (n : Nat) : Nat :=
  (P.length+1)*liftTime20 reconstructionProgram20 n+P.length+100

theorem native_frame_execution20 (P : Program)
    (code:PreservesLookup20 reconstructionProgram20 P) (h9853:lookup P 9853=some liftBody20)
    {p : Problem18} (b : NativeBranch20 p) (f : Coloring b.toBranch.child.vertices) :
    BoundedRun P [b.frameVal,colorWords20 (coloringWords20 f)] applyFrameBody20
      (colorWords20 (coloringWords20 (b.toBranch.lift f))) (frameFee20 P p.vertices) := by
  cases b with
  | same p s =>
    have tag:Eval P [listVal [.nat 0],colorWords20 (coloringWords20 f)] (.fst (.var 0)) (.nat 0) 2 :=
      Eval.fst (Eval.var rfl)
    have output:Eval P [listVal [.nat 0],colorWords20 (coloringWords20 f)] (.var 1)
        (colorWords20 (coloringWords20 f)) 2 :=Eval.var rfl
    refine ⟨5,?_,?_⟩
    · simpa only [applyFrameBody20,NativeBranch20.frameVal,NativeBranch20.toBranch,sameBranch18,Function.id_def]
        using Eval.ite_zero (yes:=.call 9853 [listField 0 1,listField 0 2,.var 1,listField 0 3]) tag output
    · unfold frameFee20;omega
  | @merge k G s v z hne =>
    let env:=[listVal [.nat 1,.nat v.val,.nat z.val,.nat (k+1)],colorWords20 (coloringWords20 f)]
    obtain ⟨t,run,paid⟩:=lift_materialized_execution20 v z hne (coloringWords20 f)
    obtain ⟨u,transported,hU⟩:=eval_transport20 code run
    rw [lifted_words_source20 v z hne f] at transported
    have args:Evals P env [listField 0 1,listField 0 2,.var 1,listField 0 3]
        [.nat v.val,.nat z.val,colorWords20 (coloringWords20 f),.nat (k+1)] 19 :=
      Evals.cons (Eval.fst (Eval.snd (Eval.var rfl)))
        (Evals.cons (Eval.fst (Eval.snd (Eval.snd (Eval.var rfl))))
          (Evals.cons (Eval.var rfl)
            (Evals.cons (Eval.fst (Eval.snd (Eval.snd (Eval.snd (Eval.var rfl))))) (Evals.nil _))))
    have called:=Eval.call args h9853 transported
    have tag:Eval P env (.fst (.var 0)) (.nat 1) 2 :=Eval.fst (Eval.var rfl)
    refine ⟨2+(19+u+P.length+1)+2,?_,?_⟩
    · simpa only [applyFrameBody20,NativeBranch20.frameVal,NativeBranch20.toBranch,Nat.size_one,Nat.reduceAdd,env]
        using Eval.ite_pos (no:=.var 1) (by decide:(1:Nat)≠0) tag called
    · have total:=hU.trans (Nat.mul_le_mul_left _ paid)
      change 2+(19+u+P.length+1)+2≤(P.length+1)*liftTime20 reconstructionProgram20 (k+1)+P.length+100
      omega

def frameEntries20 : Program :=[(9504,applyFrameBody20)]
def frameProgram20 : Program :=reconstructionProgram20++frameEntries20

theorem native_frame_closed_execution20 {p : Problem18} (b : NativeBranch20 p)
    (f : Coloring b.toBranch.child.vertices) :
    BoundedRun frameProgram20 [b.frameVal,colorWords20 (coloringWords20 f)] applyFrameBody20
      (colorWords20 (coloringWords20 (b.toBranch.lift f))) (frameFee20 frameProgram20 p.vertices) :=
  native_frame_execution20 frameProgram20 (append_preserves_lookup20 _ _) rfl b f

end SmallDiameterColoring.D3C65.OrdinaryControl20
