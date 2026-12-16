import SmallDiameterColoring.C65GainSamplingForestSource21

namespace SmallDiameterColoring.D3C65.Gain.SamplingRAM21
open Exec D3 SIM14 SIM14.Propagation SIM14.Arithmetic SIM14.Family15 SIM14.Catalog20
open SamplingCost19 SamplingRAM20 Physical19 Physical20 Control21
open SmallDiameterColoring.C65.Geometry17
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000

def phaseGainContext21 {n : Nat} (initial : Flat19 n) (rows : List (Route n×Nat)) (seeds : List (Fin n)) (fuel : Nat) : Value :=
  listVal [.nat n,stateVal initial.domains,pairsVal initial.tables,rowsVal20 rows,vertexListVal seeds,.nat fuel]

def phaseGainBody21 : Expr := .letE (.call 13005 [listField 1 0,listField 1 1,listField 1 2,listField 1 4,.var 0])
  (.call 12001 [listField 2 2,listField 2 1,.fst (.var 0),listField 2 3,listField 2 0,listField 2 5])

def phaseGainPrice21 {n : Nat} (P : Program) (initial : Flat19 n) (rows : List (Route n×Nat)) (seeds : List (Fin n))
    (fuel : Nat) (a : Sampling.ColoringData n) : Nat :=
  (P.length+1)*(sampleGainFee21 initial seeds a+
    growGainPrice21 growGainProgram21 initial rows fuel (sampleChildFlat21 initial seeds a).domains)+2*P.length+100

theorem phase_gain_execution21 {n : Nat} (P : Program)
    (sampleCode : PreservesLookup20 sampleGainProgram21 P) (growCode : PreservesLookup20 growGainProgram21 P)
    (initial : Flat19 n) (hi : initial.domains.length≤3*n) (ht : initial.tables.length≤9*n*n)
    (hb : ∀z∈initial.tables,z.1≤3*n+3 ∧ z.2≤3*n+3) (rows : List (Route n×Nat)) (seeds : List (Fin n))
    (fuel : Nat) (hf : fuel≤n+1) (a : Sampling.ColoringData n) (ha : a.GuessOnly) :
    BoundedRun P [guessVal a,phaseGainContext21 initial rows seeds fuel] phaseGainBody21
      (treeVal20 (phaseGain21 initial rows seeds fuel a)) (phaseGainPrice21 P initial rows seeds fuel a) := by
  let pinned:=sampleChildFlat21 initial seeds a
  let env0:=[guessVal a,phaseGainContext21 initial rows seeds fuel]
  let env1:=flatValue20 pinned::env0
  obtain ⟨ts,es,bs⟩:=sample_gain_execution21 initial seeds a ha hi ht hb
  obtain ⟨us,es',bus⟩:=eval_transport20 sampleCode es
  have sampleCost:=bus.trans (Nat.mul_le_mul_left (P.length+1) bs)
  have sampleArgs : Evals P env0 [listField 1 0,listField 1 1,listField 1 2,listField 1 4,.var 0]
      [.nat n,stateVal initial.domains,pairsVal initial.tables,vertexListVal seeds,guessVal a] 26 :=
    Evals.cons (Eval.fst (Eval.var rfl)) <|
      Evals.cons (Eval.fst (Eval.snd (Eval.var rfl))) <|
      Evals.cons (Eval.fst (Eval.snd (Eval.snd (Eval.var rfl)))) <|
      Evals.cons (Eval.fst (Eval.snd (Eval.snd (Eval.snd (Eval.snd (Eval.var rfl)))))) <|
      Evals.cons (Eval.var rfl) <| Evals.nil _
  have sampleRun:=Eval.call sampleArgs (sampleCode _ _ (show lookup sampleGainProgram21 13005=some sampleGainBody21 from rfl)) es'
  have shape:=(sample_child_shape21 initial seeds a).1
  have cap : pinned.domains.length≤3*n:=shape.length_le.trans hi
  have restrict : Restricts (sem pinned.domains) (sem initial.domains) := by intro u c member;exact shape.subset member
  obtain ⟨tg,eg,bg⟩:=grow_gain_closed_execution21 initial hi ht hb rows fuel hf pinned.domains cap restrict
  obtain ⟨ug,eg',bug⟩:=eval_transport20 growCode eg
  have growCost:=bug.trans (Nat.mul_le_mul_left (P.length+1) bg)
  have growArgs : Evals P env1 [listField 2 2,listField 2 1,.fst (.var 0),listField 2 3,listField 2 0,listField 2 5]
      [pairsVal initial.tables,stateVal initial.domains,stateVal pinned.domains,rowsVal20 rows,.nat n,.nat fuel] 40 :=
    Evals.cons (Eval.fst (Eval.snd (Eval.snd (Eval.var rfl)))) <|
      Evals.cons (Eval.fst (Eval.snd (Eval.var rfl))) <|
      Evals.cons (Eval.fst (Eval.var rfl)) <|
      Evals.cons (Eval.fst (Eval.snd (Eval.snd (Eval.snd (Eval.var rfl))))) <|
      Evals.cons (Eval.fst (Eval.var rfl)) <|
      Evals.cons (Eval.fst (Eval.snd (Eval.snd (Eval.snd (Eval.snd (Eval.snd (Eval.var rfl))))))) <| Evals.nil _
  have growRun:=Eval.call growArgs (growCode _ _ (show lookup growGainProgram21 12001=some growGainBody21 from rfl)) eg'
  refine ⟨(26+us+P.length+1)+(40+ug+P.length+1)+1,?_,?_⟩
  · simpa only [phaseGainBody21,phaseGain21,pinned,env0,env1] using Eval.letE sampleRun growRun
  · unfold phaseGainPrice21
    dsimp only [pinned] at *
    nlinarith only [sampleCost,growCost]

end SmallDiameterColoring.D3C65.Gain.SamplingRAM21
