import SmallDiameterColoring.C65GainSamplingPhase21
import SmallDiameterColoring.C65GainCatalogBridge21

namespace SmallDiameterColoring.D3C65.Gain.SamplingRAM21
open Exec D3 SIM14 SIM14.Propagation SIM14.Arithmetic SIM14.Family15 SIM14.Catalog20
open SamplingCost19 SamplingRAM20 Physical19 Physical20 Control21
open SmallDiameterColoring.C65.Geometry17
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000

def phaseGainRun21 {n : Nat} (P : Program) (initial : Flat19 n) (rows : List (Route n×Nat))
    (seeds : List (Fin n)) (fuel : Nat) (a : Sampling.ColoringData n) : Costed.Run (Controller18.PhaseTree18 n) :=
  (phaseGain21 initial rows seeds fuel a,phaseGainPrice21 P initial rows seeds fuel a)

def forestGainMapBody21 : Expr := mapLoopBody 12003 12002

def forestGainBody21 : Expr := .letE (.call 251 [.var 4])
  (.call 12003 [.var 0,exprList [.var 1,.var 2,.var 3,.var 4,.var 5,.var 6]])

def forestGainEntries21 : Program := [(12002,phaseGainBody21),(12003,forestGainMapBody21),(12004,forestGainBody21)]

def forestGainProgram21 : Program := growGainProgram21++sampleGainEntries21++forestGainEntries21

structure ForestGainCode21 (P : Program) : Prop where
  sample : PreservesLookup20 sampleGainProgram21 P
  grow : PreservesLookup20 growGainProgram21 P
  h100 : lookup P 100=some appendBody
  h251 : lookup P 251=some coloringsBody
  h252 : lookup P 252=some expandBody
  h253 : lookup P 253=some expandAllBody
  h12002 : lookup P 12002=some phaseGainBody21
  h12003 : lookup P 12003=some forestGainMapBody21

theorem forest_gain_grow_preservation21 : PreservesLookup20 growGainProgram21 forestGainProgram21 := by
  intro label body found
  exact append_preserves_lookup20 (growGainProgram21++sampleGainEntries21) forestGainEntries21 label body
    (append_preserves_lookup20 growGainProgram21 sampleGainEntries21 label body found)

theorem forest_gain_sample_preservation21 : PreservesLookup20 sampleGainProgram21 forestGainProgram21 := by
  apply sample_gain_lookup_preservation21 _ _ rfl rfl rfl rfl
  intro label body found
  exact forest_gain_grow_preservation21 label body
    (grow_gain_code21.select.gain label body (gain_choose_preserves_terminal21 label body found))

theorem forest_gain_code21 : ForestGainCode21 forestGainProgram21 :=
  ⟨forest_gain_sample_preservation21,forest_gain_grow_preservation21,rfl,rfl,rfl,rfl,rfl,rfl⟩

def forestGainPrice21 {n : Nat} (P : Program) (initial : Flat19 n) (rows : List (Route n×Nat))
    (seeds : List (Fin n)) (fuel : Nat) : Nat :=
  coloringsTime P seeds.length+
    loopFactor P 1*(Costed.mapM (phaseGainRun21 P initial rows seeds fuel) (Sampling.coloringsDataC seeds).1).2+
    2*P.length+100

/-- Actual generation of all assignments, pin/closure, both recursive attempts,
rejected roots and tree materialization in one operational catalog. -/
theorem forest_gain_execution21 {n : Nat} (P : Program) (code : ForestGainCode21 P)
    (initial : Flat19 n) (hi : initial.domains.length≤3*n) (ht : initial.tables.length≤9*n*n)
    (hb : ∀z∈initial.tables,z.1≤3*n+3 ∧ z.2≤3*n+3) (rows : List (Route n×Nat))
    (seeds : List (Fin n)) (fuel : Nat) (hf : fuel≤n+1) :
    BoundedRun P [.nat n,stateVal initial.domains,pairsVal initial.tables,rowsVal20 rows,vertexListVal seeds,.nat fuel]
      forestGainBody21 (listVal ((forestGain21 initial rows seeds fuel).map treeVal20))
      (forestGainPrice21 P initial rows seeds fuel) := by
  let guesses:=Sampling.coloringsDataC seeds
  let trees:=Costed.mapM (phaseGainRun21 P initial rows seeds fuel) guesses.1
  let env0:=[Value.nat n,stateVal initial.domains,pairsVal initial.tables,rowsVal20 rows,vertexListVal seeds,Value.nat fuel]
  let env1:=guessesVal guesses.1::env0
  have generated:=colorings_body_execution P code.h100 code.h251 code.h252 code.h253 seeds
  have ag : Evals P env0 [.var 4] [vertexListVal seeds] 7:=Evals.cons (Eval.var rfl) (Evals.nil _)
  have generatedCall:=Eval.call ag code.h251 generated
  obtain ⟨tm,em,bm⟩:=map_loop_execution P 12003 12002 phaseGainBody21 code.h12003 code.h12002
    guessVal treeVal20 (phaseGainRun21 P initial rows seeds fuel) guesses.1 (phaseGainContext21 initial rows seeds fuel) 1
    (by
      intro a ha
      simpa only [phaseGainRun21,Nat.one_mul] using phase_gain_execution21 P code.sample code.grow
        initial hi ht hb rows seeds fuel hf a (Sampling.coloringsDataC_depth seeds a ha).1)
  have am : Evals P env1 [.var 0,exprList [.var 1,.var 2,.var 3,.var 4,.var 5,.var 6]]
      [guessesVal guesses.1,phaseGainContext21 initial rows seeds fuel] 38 :=
    Evals.cons (Eval.var rfl) (Evals.cons (Eval.pair (Eval.var rfl) (Eval.pair (Eval.var rfl)
      (Eval.pair (Eval.var rfl) (Eval.pair (Eval.var rfl) (Eval.pair (Eval.var rfl)
        (Eval.pair (Eval.var rfl) (Eval.nil _))))))) (Evals.nil _))
  have mapped:=Eval.call am code.h12003 em
  refine ⟨(7+coloringsTime P seeds.length+P.length+1)+(38+tm+P.length+1)+1,?_,?_⟩
  · simpa only [forestGainBody21,forestGain21,Costed.mapM_value,phaseGainRun21,guesses,trees,
      env0,env1,guessesVal,vertexListVal] using Eval.letE generatedCall mapped
  · unfold forestGainPrice21
    dsimp only [guesses,trees] at *
    omega

theorem forest_gain_closed_execution21 {n : Nat} (initial : Flat19 n) (hi : initial.domains.length≤3*n)
    (ht : initial.tables.length≤9*n*n) (hb : ∀z∈initial.tables,z.1≤3*n+3 ∧ z.2≤3*n+3)
    (rows : List (Route n×Nat)) (seeds : List (Fin n)) (fuel : Nat) (hf : fuel≤n+1) :
    BoundedRun forestGainProgram21 [.nat n,stateVal initial.domains,pairsVal initial.tables,rowsVal20 rows,vertexListVal seeds,.nat fuel]
      forestGainBody21 (listVal ((forestGain21 initial rows seeds fuel).map treeVal20))
      (forestGainPrice21 forestGainProgram21 initial rows seeds fuel) :=
  forest_gain_execution21 forestGainProgram21 forest_gain_code21 initial hi ht hb rows seeds fuel hf

end SmallDiameterColoring.D3C65.Gain.SamplingRAM21
