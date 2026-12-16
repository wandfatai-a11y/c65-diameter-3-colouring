import SmallDiameterColoring.C65GainControllerPrograms21

namespace SmallDiameterColoring.D3C65.Gain.Control21
open Exec SIM14 SIM14.Propagation SIM14.Catalog20 Solver18 Reconstruction20
set_option maxRecDepth 12000
set_option maxHeartbeats 1600000

def gainReturnedFee21 (P : Program) (n : Nat) : Nat :=
  (P.length+1)*gainFrameFee21 gainFrameProgram21 n+P.length+20

theorem gain_returned_execution21 (P : Program)
    (code : PreservesLookup20 gainFrameProgram21 P)
    (h13004 : lookup P 13004=some applyGainFrameBody21)
    {p : Problem18} (b : NativeBranch21 p) (f : Coloring b.toBranch.child.vertices) :
    BoundedRun P [answerVal21 (some f),b.frameVal] gainReturnedBody21
      (answerVal21 (some (b.toBranch.lift f))) (gainReturnedFee21 P p.vertices) := by
  obtain ⟨t,ev,paid⟩:=native_gain_frame_closed_execution21 b f
  obtain ⟨u,ev',paid'⟩:=eval_transport20 code ev
  let env:=[answerVal21 (some f),b.frameVal]
  have args:Evals P env [.var 1,.fst (.var 0)] [b.frameVal,colorWords20 (coloringWords20 f)] 7 :=
    Evals.cons (Eval.var rfl) (Evals.cons (Eval.fst (Eval.var rfl)) (Evals.nil _))
  have called:=Eval.call args h13004 ev'
  have wrap:Eval P (colorWords20 (coloringWords20 (b.toBranch.lift f))::env)
      (.pair (.var 0) .nil) (answerVal21 (some (b.toBranch.lift f))) 3 :=
    Eval.pair (Eval.var rfl) (Eval.nil _)
  have run:=Eval.letE called wrap
  refine ⟨_,run,?_⟩
  have bound:=paid'.trans (Nat.mul_le_mul_left (P.length+1) paid)
  change _≤(P.length+1)*gainFrameFee21 gainFrameProgram21 p.vertices+P.length+20
  omega

def gainScanFee21 (P : Program) (n : Nat) : Nat :=gainReturnedFee21 P n+2*P.length+100

def gainScanPrice21 (P : Program) (n : Nat) {p : Problem18} (childPrice : NativeBranch21 p→Nat)
    (bs : List (NativeBranch21 p)) : Nat :=(bs.map childPrice).sum+(bs.length+1)*gainScanFee21 P n

end SmallDiameterColoring.D3C65.Gain.Control21
