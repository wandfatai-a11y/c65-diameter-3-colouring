import SmallDiameterColoring.C65GainReconstruction21

namespace SmallDiameterColoring.D3C65.Gain.Control21
open Exec SIM14 SIM14.Propagation SIM14.Catalog20 Reconstruction20 Physical20 Solver18
set_option maxRecDepth 12000
set_option maxHeartbeats 1800000

def frameField21 (v : Nat) : Nat → Expr
  | 0 => .fst (.var v)
  | k+1 => .fst ((List.replicate (k+1) ()).foldl (fun e _ => .snd e) (.var v))

-- Tag zero copies the finite child color list. Tag one reconstructs every
-- parent color with the stored indices and three stored palette words.
def applyGainFrameBody21 : Expr := .ite (.fst (.var 0))
  (.call 13003 [frameField21 0 1,frameField21 0 2,frameField21 0 4,.var 1,frameField21 0 3]) (.var 1)

def gainFrameFee21 (P : Program) (n : Nat) : Nat :=
  (P.length+1)*(1000000000000000*(gainReconstructionProgram21.length+1)*(n+10)^8)+P.length+200

theorem native_gain_frame_execution21 (P : Program)
    (code:PreservesLookup20 gainReconstructionProgram21 P)
    (h13003:lookup P 13003=some gainLiftBody21)
    {p : Problem18} (b : NativeBranch21 p) (f : Coloring b.toBranch.child.vertices) :
    BoundedRun P [b.frameVal,colorWords20 (coloringWords20 f)] applyGainFrameBody21
      (colorWords20 (coloringWords20 (b.toBranch.lift f))) (gainFrameFee21 P p.vertices) := by
  cases b with
  | same p I =>
    have tag:Eval P [listVal [.nat 0],colorWords20 (coloringWords20 f)] (.fst (.var 0)) (.nat 0) 2 :=
      Eval.fst (Eval.var rfl)
    have output:Eval P [listVal [.nat 0],colorWords20 (coloringWords20 f)] (.var 1)
      (colorWords20 (coloringWords20 f)) 2 := Eval.var rfl
    refine ⟨5,?_,?_⟩
    · simpa only [applyGainFrameBody21,NativeBranch21.frameVal,NativeBranch21.toBranch,sameBranch18,Function.id_def]
        using Eval.ite_zero
          (yes:=.call 13003 [frameField21 0 1,frameField21 0 2,frameField21 0 4,.var 1,frameField21 0 3]) tag output
    · unfold gainFrameFee21;omega
  | @merge k I x y ne h =>
    let words:=paletteWords21 h
    let env:=[listVal [.nat 1,.nat x.val,.nat y.val,.nat (k+1),tripleValue20 (tripleOf20 h)],
      colorWords20 (coloringWords20 f)]
    obtain ⟨t,run,paid⟩:=gain_merge_reconstruction_execution21 x y ne words f
    obtain ⟨u,transported,hU⟩:=eval_transport20 code run
    have triple:paletteTriple20 words=tripleOf20 h := palette_triple_source20 words
    rw [triple] at transported
    have args:Evals P env [frameField21 0 1,frameField21 0 2,frameField21 0 4,.var 1,frameField21 0 3]
      [.nat x.val,.nat y.val,tripleValue20 (tripleOf20 h),colorWords20 (coloringWords20 f),.nat (k+1)] 26 := by
      exact Evals.cons (Eval.fst (Eval.snd (Eval.var rfl)))
        (Evals.cons (Eval.fst (Eval.snd (Eval.snd (Eval.var rfl))))
          (Evals.cons (Eval.fst (Eval.snd (Eval.snd (Eval.snd (Eval.snd (Eval.var rfl))))))
            (Evals.cons (Eval.var rfl)
              (Evals.cons (Eval.fst (Eval.snd (Eval.snd (Eval.snd (Eval.var rfl))))) (Evals.nil _)))))
    have called:=Eval.call args h13003 transported
    have tag:Eval P env (.fst (.var 0)) (.nat 1) 2 := Eval.fst (Eval.var rfl)
    refine ⟨2+(26+u+P.length+1)+2,?_,?_⟩
    · simpa only [applyGainFrameBody21,NativeBranch21.frameVal,NativeBranch21.toBranch,
        Nat.size_one,Nat.reduceAdd,env,words,paletteWords21] using
          Eval.ite_pos (no:=.var 1) (by decide:(1:Nat)≠0) tag called
    · have total:=hU.trans (Nat.mul_le_mul_left _ paid)
      change 2+(26+u+P.length+1)+2≤gainFrameFee21 P (k+1)
      unfold gainFrameFee21
      omega

def gainFrameEntries21 : Program := [(13004,applyGainFrameBody21)]
def gainFrameProgram21 : Program := gainReconstructionProgram21++gainFrameEntries21

theorem native_gain_frame_closed_execution21 {p : Problem18} (b : NativeBranch21 p)
    (f : Coloring b.toBranch.child.vertices) :
    BoundedRun gainFrameProgram21 [b.frameVal,colorWords20 (coloringWords20 f)] applyGainFrameBody21
      (colorWords20 (coloringWords20 (b.toBranch.lift f))) (gainFrameFee21 gainFrameProgram21 p.vertices) :=
  native_gain_frame_execution21 gainFrameProgram21 (append_preserves_lookup20 _ _) rfl b f

end SmallDiameterColoring.D3C65.Gain.Control21
