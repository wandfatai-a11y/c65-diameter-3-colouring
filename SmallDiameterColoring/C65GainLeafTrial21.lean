import SmallDiameterColoring.C65GainSampleChild21
import SmallDiameterColoring.C65GainReconstruction21

namespace SmallDiameterColoring.D3C65.Gain.Control21
open Exec SIM14 SIM14.Propagation SIM14.Family15 SIM14.SAT SIM14.Catalog20
open Physical19 Physical20 Phase18
set_option maxRecDepth 12000
set_option maxHeartbeats 2200000

def gainColorsOption21 : Option (List Color) → Value
  | none => .nil
  | some xs => .pair (listVal (xs.map colorVal15)) .nil

def gainLeafContext21 {n : Nat} (s : Flat19 n) (seeds : List (Fin n)) : Value :=
  .pair (.nat n) (.pair (stateVal s.domains) (.pair (pairsVal s.tables)
    (listVal (seeds.map fun v=>.nat v.val))))

def gainLeafTrial21 {n : Nat} (s : Flat19 n) (seeds : List (Fin n)) (a : Sampling.ColoringData n) : Option (List Color) :=
  guardedOutput20 (sampleChildFlat21 s seeds a)

-- [guess,context]. The trial performs its pins, full closure, rejection test,
-- 2-SAT reduction/solution and complete finite-color materialization.
def gainLeafTrialBody21 : Expr :=
  .letE (.call 13005 [.fst (.var 1),.fst (.snd (.var 1)),.fst (.snd (.snd (.var 1))),
    .snd (.snd (.snd (.var 1))),.var 0])
    (.call 9616 [.fst (.var 2),.fst (.var 0),.snd (.var 0)])

def gainLeafTrialEntries21 : Program := [(13006,gainLeafTrialBody21)]
def gainLeafTrialProgram21 : Program := sampleGainProgram21++gainLeafTrialEntries21

theorem trial_preserves_terminal21 : PreservesLookup20 gainFinalProgram20 gainLeafTrialProgram21 := by
  intro label body found
  exact append_preserves_lookup20 sampleGainProgram21 gainLeafTrialEntries21 label body
    (sample_gain_preserves_terminal21 label body found)

def gainLeafTrialFee21 {n : Nat} (s : Flat19 n) (seeds : List (Fin n)) (a : Sampling.ColoringData n) : Nat :=
  (gainLeafTrialProgram21.length+1)*(sampleGainFee21 s seeds a+gainFinalCoefficient20*(n+10)^26)+
    2*gainLeafTrialProgram21.length+100

theorem gain_leaf_trial_execution21 {n : Nat} (s : Flat19 n) (seeds : List (Fin n))
    (a : Sampling.ColoringData n) (guess:a.GuessOnly)
    (hl:s.domains.length≤3*n) (ht:s.tables.length≤9*n*n)
    (bound:∀z∈s.tables,z.1≤3*n+3 ∧ z.2≤3*n+3) :
    BoundedRun gainLeafTrialProgram21 [guessVal a,gainLeafContext21 s seeds] gainLeafTrialBody21
      (gainColorsOption21 (gainLeafTrial21 s seeds a)) (gainLeafTrialFee21 s seeds a) := by
  let P:=gainLeafTrialProgram21
  let child:=sampleChildFlat21 s seeds a
  let env0:=[guessVal a,gainLeafContext21 s seeds]
  let env1:=flatValue20 child::env0
  obtain ⟨tp,pinned,pinCost⟩:=sample_gain_execution21 s seeds a guess hl ht bound
  obtain ⟨up,ep,bp⟩:=eval_append20 gainLeafTrialEntries21 pinned
  have pinArgs:Evals P env0 [.fst (.var 1),.fst (.snd (.var 1)),.fst (.snd (.snd (.var 1))),
      .snd (.snd (.snd (.var 1))),.var 0]
      [.nat n,stateVal s.domains,pairsVal s.tables,listVal (seeds.map fun v=>.nat v.val),guessVal a] 24 :=
    Evals.cons (Eval.fst (Eval.var rfl)) (Evals.cons (Eval.fst (Eval.snd (Eval.var rfl)))
      (Evals.cons (Eval.fst (Eval.snd (Eval.snd (Eval.var rfl))))
        (Evals.cons (Eval.snd (Eval.snd (Eval.snd (Eval.var rfl)))) (Evals.cons (Eval.var rfl) (Evals.nil _)))))
  have shape:=sample_child_shape21 s seeds a
  obtain ⟨tt,terminal,terminalCost⟩:=gain_guarded_terminal_execution20 child
    (shape.1.length_le.trans hl) (by simpa only [child,shape.2] using ht)
    (by simpa only [child,shape.2] using bound)
  obtain ⟨ut,et,bt⟩:=eval_transport20 trial_preserves_terminal21 terminal
  have terminalArgs:Evals P env1 [.fst (.var 2),.fst (.var 0),.snd (.var 0)]
      [.nat n,stateVal child.domains,pairsVal child.tables] 12 :=
    Evals.cons (Eval.fst (Eval.var rfl))
      (Evals.cons (Eval.fst (Eval.var rfl)) (Evals.cons (Eval.snd (Eval.var rfl)) (Evals.nil _)))
  have run:=Eval.letE (Eval.call pinArgs (show lookup P 13005=some sampleGainBody21 from rfl) ep)
    (Eval.call terminalArgs (show lookup P 9616=some gainGuardedBody20 from rfl) et)
  have paidPin:=bp.trans (Nat.mul_le_mul_left (P.length+1) pinCost)
  have paidTerminal:=bt.trans (Nat.mul_le_mul_left (P.length+1) terminalCost)
  refine ⟨(24+up+P.length+1)+(12+ut+P.length+1)+1,?_,?_⟩
  · simpa only [gainLeafTrialBody21,gainLeafTrial21,gainColorsOption21,env0,env1,child] using run
  · unfold gainLeafTrialFee21
    change up≤(P.length+1)*sampleGainFee21 s seeds a at paidPin
    change ut≤(P.length+1)*(gainFinalCoefficient20*(n+10)^26) at paidTerminal
    change (24+up+P.length+1)+(12+ut+P.length+1)+1≤
      (P.length+1)*(sampleGainFee21 s seeds a+gainFinalCoefficient20*(n+10)^26)+2*P.length+100
    rw [Nat.mul_add]
    omega

def gainLeafTrialCoefficient21 : Nat :=
  (gainLeafTrialProgram21.length+1)*(10^25*(sampleGainProgram21.length+1)+gainFinalCoefficient20)+
    2*gainLeafTrialProgram21.length+100

theorem gain_leaf_trial_polynomial21 {n : Nat} (s : Flat19 n) (seeds : List (Fin n))
    (a : Sampling.ColoringData n) (hl:s.domains.length≤3*n) (hv:seeds.length≤n) (hd:a.depth≤n) :
    gainLeafTrialFee21 s seeds a≤gainLeafTrialCoefficient21*(n+10)^26 := by
  have sample:=sample_gain_polynomial21 s seeds a hl hv hd
  have power:(n+10)^10≤(n+10)^26:=Nat.pow_le_pow_right (by omega) (by decide)
  have sampleHigh:=sample.trans (Nat.mul_le_mul_left _ power)
  have one:1≤(n+10)^26:=Nat.one_le_pow _ _ (by omega)
  unfold gainLeafTrialFee21 gainLeafTrialCoefficient21
  nlinarith

end SmallDiameterColoring.D3C65.Gain.Control21
