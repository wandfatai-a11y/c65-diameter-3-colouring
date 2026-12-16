import SmallDiameterColoring.C65SamplingGrowCatalog20

namespace SmallDiameterColoring.D3C65.SamplingRAM20
open Exec D3 SIM14 SIM14.Propagation SIM14.Family15 SamplingCost19 Catalog20
open SmallDiameterColoring.C65.Geometry17
set_option maxHeartbeats 4000000
set_option maxRecDepth 12000

def phaseCtx20 {n : Nat} (G : EGraph n) (initial : State n) (rows : List (Route n×Nat))
    (seeds : List (Fin n)) (fuel : Nat) : Value :=
  listVal [edgesVal G,stateVal initial,rowsVal20 rows,vertexListVal seeds,.nat n,.nat fuel]

def phaseBody20 : Expr := .letE (.call 256 [listField 1 0,listField 1 1,listField 1 3,.var 0,listField 1 4])
  (.call 9493 [listField 2 0,listField 2 1,.var 0,listField 2 2,listField 2 4,listField 2 5])

def phaseFactor20 (P : Program) (n : Nat) : Nat := growFactor20 P n+2*P.length+100

theorem pin_data_linked20 {n : Nat} (P : Program) (d2:PreservesLookup20 D2Program15.d2Program15 P)
    (G : EGraph n) (initial : State n) (seeds : List (Fin n)) (a : Sampling.ColoringData n) (hg:a.GuessOnly) :
    BoundedRun P [edgesVal G,stateVal initial,vertexListVal seeds,guessVal a,.nat n] pinChildBody
      (stateVal (Ordinary19.pinChild19 G initial seeds a).1) ((P.length+1)*(Ordinary19.pinChild19 G initial seeds a).2) := by
  obtain ⟨t,ht,hT⟩:=Ordinary19.pin_child_eval19 G initial seeds a hg
  obtain ⟨u,hu,hU⟩:=eval_transport20 d2 ht
  exact ⟨u,hu,hU.trans (Nat.mul_le_mul_left _ hT)⟩

theorem phase_price20 (F C pin tree : Nat) (hF:C+1≤F) :
    (27+(C+1)*pin+C+1)+(40+F*tree+C+1)+1≤(F+2*C+100)*(pin+tree+1) := by nlinarith

theorem phase_eval20 {n : Nat} (P : Program) (code:GrowCode20 P)
    (d2:PreservesLookup20 D2Program15.d2Program15 P) (h256:lookup P 256=some pinChildBody)
    (G : EGraph n) (initial : State n) (hi:initial.length≤3*n) (he:G.edges.length≤n*n)
    (rows : List (Route n×Nat)) (seeds : List (Fin n)) (fuel : Nat) (hf:fuel≤n+1)
    (a : Sampling.ColoringData n) (hg:a.GuessOnly) :
    BoundedRun P [guessVal a,phaseCtx20 G initial rows seeds fuel] phaseBody20
      (treeVal20 (phaseDataC19 G initial rows seeds fuel a).1)
      (phaseFactor20 P n*(phaseDataC19 G initial rows seeds fuel a).2) := by
  let pin:=Ordinary19.pinChild19 G initial seeds a
  let tree:=growC19 G initial rows fuel pin.1
  let env0:=[guessVal a,phaseCtx20 G initial rows seeds fuel]
  let env1:=stateVal pin.1::env0
  have cap:pin.1.length≤3*n := by
    rw [Ordinary19.pin_child_value19]
    exact (Solver18.pin_child_length18 G initial seeds (TwoSAT.eraseColoring a.query)).trans hi
  have restricted:Restricts (sem pin.1) (sem initial) := by
    rw [Ordinary19.pin_child_value19]
    exact Exec.pinChild_restricts G initial seeds (TwoSAT.eraseColoring a.query)
  have pinRun:=pin_data_linked20 P d2 G initial seeds a hg
  have ap:Evals P env0 [listField 1 0,listField 1 1,listField 1 3,.var 0,listField 1 4]
      [edgesVal G,stateVal initial,vertexListVal seeds,guessVal a,.nat n] 27 :=
    Evals.cons (Eval.fst (Eval.var rfl)) (Evals.cons (Eval.fst (Eval.snd (Eval.var rfl)))
      (Evals.cons (Eval.fst (Eval.snd (Eval.snd (Eval.snd (Eval.var rfl)))))
        (Evals.cons (Eval.var rfl) (Evals.cons (Eval.fst (Eval.snd (Eval.snd (Eval.snd (Eval.snd (Eval.var rfl)))))) (Evals.nil _)))))
  have pinned:=call_run20 ap h256 pinRun
  have treeRun:=grow_eval20 P code G initial hi he rows fuel hf pin.1 cap restricted
  have atree:Evals P env1 [listField 2 0,listField 2 1,.var 0,listField 2 2,listField 2 4,listField 2 5]
      [edgesVal G,stateVal initial,stateVal pin.1,rowsVal20 rows,.nat n,.nat fuel] 40 :=
    Evals.cons (Eval.fst (Eval.var rfl)) (Evals.cons (Eval.fst (Eval.snd (Eval.var rfl)))
      (Evals.cons (Eval.var rfl) (Evals.cons (Eval.fst (Eval.snd (Eval.snd (Eval.var rfl))))
        (Evals.cons (Eval.fst (Eval.snd (Eval.snd (Eval.snd (Eval.snd (Eval.var rfl))))))
          (Evals.cons (Eval.fst (Eval.snd (Eval.snd (Eval.snd (Eval.snd (Eval.snd (Eval.var rfl))))))) (Evals.nil _))))))
  have grown:=call_run20 atree code.h9493 treeRun
  have run:=let_run20 pinned grown
  refine weaken_run20 (by simpa only [phaseBody20,phaseDataC19,pin,tree,env0,env1] using run) ?_
  exact phase_price20 (growFactor20 P n) P.length pin.2 tree.2 (by unfold growFactor20;omega)

def forestMapBody20 : Expr := mapLoopBody 9495 9494
def forestBody20 : Expr := .letE (.call 251 [.var 3])
  (.call 9495 [.var 0,exprList [.var 1,.var 2,.var 3,.var 4,.var 5,.var 6]])
def forestFactor20 (P : Program) (n : Nat) : Nat := (P.length+1)+loopFactor P (phaseFactor20 P n)+2*P.length+100

theorem forest_eval20 {n : Nat} (P : Program) (code:GrowCode20 P)
    (d2:PreservesLookup20 D2Program15.d2Program15 P) (h251:lookup P 251=some coloringsBody)
    (h256:lookup P 256=some pinChildBody) (h9494:lookup P 9494=some phaseBody20)
    (h9495:lookup P 9495=some forestMapBody20)
    (G : EGraph n) (initial : State n) (hi:initial.length≤3*n) (he:G.edges.length≤n*n)
    (rows : List (Route n×Nat)) (seeds : List (Fin n)) (fuel : Nat) (hf:fuel≤n+1) :
    BoundedRun P [edgesVal G,stateVal initial,rowsVal20 rows,vertexListVal seeds,.nat n,.nat fuel] forestBody20
      (listVal ((forestDataC19 G initial rows seeds fuel).1.map treeVal20))
      (forestFactor20 P n*(forestDataC19 G initial rows seeds fuel).2) := by
  let guesses:=Sampling.coloringsDataC seeds
  let trees:=Costed.mapM (phaseDataC19 G initial rows seeds fuel) guesses.1
  let env0:=[edgesVal G,stateVal initial,rowsVal20 rows,vertexListVal seeds,Value.nat n,Value.nat fuel]
  let env1:=guessesVal guesses.1::env0
  have source:=Ordinary19.generated_guesses_eval19 seeds
  obtain ⟨tg,eg,hG⟩:=eval_transport20 d2 source
  have ag:Evals P env0 [.var 3] [vertexListVal seeds] 6 := Evals.cons (Eval.var rfl) (Evals.nil _)
  have generated:=Eval.call ag h251 eg
  obtain ⟨tm,em,hM⟩:=map_loop_execution P 9495 9494 phaseBody20 h9495 h9494 guessVal treeVal20
    (phaseDataC19 G initial rows seeds fuel) guesses.1 (phaseCtx20 G initial rows seeds fuel) (phaseFactor20 P n)
    (by
      intro a ha
      exact phase_eval20 P code d2 h256 G initial hi he rows seeds fuel hf a
        (Sampling.coloringsDataC_depth seeds a ha).1)
  have am:Evals P env1 [.var 0,exprList [.var 1,.var 2,.var 3,.var 4,.var 5,.var 6]]
      [guessesVal guesses.1,phaseCtx20 G initial rows seeds fuel] 38 :=
    Evals.cons (Eval.var rfl) (Evals.cons (Eval.pair (Eval.var rfl) (Eval.pair (Eval.var rfl)
      (Eval.pair (Eval.var rfl) (Eval.pair (Eval.var rfl) (Eval.pair (Eval.var rfl)
        (Eval.pair (Eval.var rfl) (Eval.nil _))))))) (Evals.nil _))
  have mapped:=Eval.call am h9495 em
  refine ⟨6+tg+P.length+1+(38+tm+P.length+1)+1,?_,?_⟩
  · simpa only [forestBody20,forestDataC19,guesses,trees,env0,env1,guessesVal,vertexListVal] using Eval.letE generated mapped
  · unfold forestFactor20 forestDataC19
    dsimp only [guesses,trees] at *
    nlinarith

def forestEntries20 : Program := [(9494,phaseBody20),(9495,forestMapBody20),(9496,forestBody20)]
def forestProgram20 : Program := growProgram20++forestEntries20

theorem forest_d2_preserved20 : PreservesLookup20 D2Program15.d2Program15 forestProgram20 := by
  intro label body h
  exact append_preserves_lookup20 growProgram20 forestEntries20 label body (grow_d2_preserved20 label body h)

theorem forest_select_code20 : SelectCode20 forestProgram20 := by
  constructor
  · constructor <;> rfl
  · constructor <;> rfl
  all_goals rfl

theorem forest_grow_code20 : GrowCode20 forestProgram20 := by
  constructor
  · exact forest_select_code20
  · intro label body h;exact forest_d2_preserved20 label body (rules_lookup_d2_20 label body h)
  all_goals rfl

theorem forest_closed_eval20 {n : Nat} (G : EGraph n) (initial : State n) (hi:initial.length≤3*n)
    (he:G.edges.length≤n*n) (rows : List (Route n×Nat)) (seeds : List (Fin n)) (fuel : Nat) (hf:fuel≤n+1) :
    BoundedRun forestProgram20 [edgesVal G,stateVal initial,rowsVal20 rows,vertexListVal seeds,.nat n,.nat fuel] forestBody20
      (listVal ((forestDataC19 G initial rows seeds fuel).1.map treeVal20))
      (forestFactor20 forestProgram20 n*(forestDataC19 G initial rows seeds fuel).2) :=
  forest_eval20 forestProgram20 forest_grow_code20 forest_d2_preserved20 rfl rfl rfl rfl G initial hi he rows seeds fuel hf

end SmallDiameterColoring.D3C65.SamplingRAM20
