import SmallDiameterColoring.C65SamplingSelect20
import SmallDiameterColoring.C65GainChooseColorRAM20

namespace SmallDiameterColoring.D3C65.Gain.SamplingRAM21
open Exec D3 SIM14 SIM14.Propagation SIM14.Family15 SIM14.Catalog20
open SamplingCost19 SamplingRAM20 Physical19 Physical20
open SmallDiameterColoring.C65.Geometry17
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000

/-- Data specification of the Gain macro selector. Colour scoring uses the complete
forbidden tables, including all loops and parallel/additional constraints. -/
def selectGainRows21 {n : Nat} (initial : State n) (current : Flat19 n)
    (rows : List (Route n×Nat)) : Option (Fin n×Color) :=
  let live := liveRows19 current.domains rows
  let pivot := pivotRows19 initial live.1
  pivot.1.map fun v =>
    let targets := targetsRows19 current.domains v live.1
    (v,Phase18.chooseColor (decode19 current) v targets.1.toFinset)

def selectGainRowsBody21 : Expr :=
  .letE (.call 9465 [.var 2,.var 4])
    (.letE (.call 9491 [.var 2,.var 0,.var 1])
      (.ite (.isnil (.var 0)) .nil
        (.letE (.fst (.var 0))
          (.letE (.call 9454 [.var 5,.var 0,.var 2,.var 3])
            (.letE (.call 9657 [.var 4,.var 6,.var 7,.var 1,.var 0])
              (.pair (.pair (.var 2) (.var 0)) .nil))))))

def selectGainRowsProgram21 : Program :=
  gainChooseProgram20++pivotProgram20++targetsEntries20++[(12000,selectGainRowsBody21)]

structure SelectGainCode21 (P : Program) : Prop where
  sampling : SampleCode20 P
  h9410 : lookup P 9410=some sumRowsBody20
  h9450 : lookup P 9450=some targetTestBody20
  h9451 : lookup P 9451=some targetAnyBody20
  h9452 : lookup P 9452=some targetVertexBody20
  h9453 : lookup P 9453=some targetsScanBody20
  h9454 : lookup P 9454=some targetsRowsBody20
  h9460 : lookup P 9460=some sourceTestBody20
  h9461 : lookup P 9461=some sourceScan20
  h9462 : lookup P 9462=some sourceRowsBody20
  h9463 : lookup P 9463=some livePointBody20
  h9464 : lookup P 9464=some liveScan20
  h9465 : lookup P 9465=some liveRowsBody20
  h9490 : lookup P 9490=some pivotArgmax20
  h9491 : lookup P 9491=some pivotBody20
  h9657 : lookup P 9657=some gainChooseColorBody20
  gain : PreservesLookup20 gainChooseProgram20 P

def selectGainRowsPrice21 {n : Nat} (P : Program) (initial : State n)
    (current : Flat19 n) (rows : List (Route n×Nat)) : Nat :=
  let live := liveRows19 current.domains rows
  let pivot := pivotRows19 initial live.1
  liveFactor20 P n*live.2+pivotFactor20 P n*pivot.2+10*P.length+500+
    match pivot.1 with
    | none => 0
    | some v =>
      let targets := targetsRows19 current.domains v live.1
      targetsFactor20 P n*targets.2+(P.length+1)*gainChooseColorFee20 current targets.1.length

theorem select_gain_code21 : SelectGainCode21 selectGainRowsProgram21 := by
  constructor
  · constructor <;> rfl
  all_goals first | rfl | exact append_preserves_lookup20 _ _

/-- Every live test, score query, migrated target and all three propagated colour
trials execute in the common language. No source result or callback is an input. -/
theorem select_gain_rows_execution21 {n : Nat} (P : Program) (code : SelectGainCode21 P)
    (initial : State n) (current : Flat19 n) (rows : List (Route n×Nat))
    (hl : current.domains.length≤3*n) (ht : current.tables.length≤9*n*n)
    (hb : ∀z∈current.tables,z.1≤3*n+3 ∧ z.2≤3*n+3) :
    BoundedRun P [.nat n,stateVal initial,stateVal current.domains,pairsVal current.tables,rowsVal20 rows]
      selectGainRowsBody21 (optionEnc20 pivotColorVal20 (selectGainRows21 initial current rows))
      (selectGainRowsPrice21 P initial current rows) := by
  let live := liveRows19 current.domains rows
  let pivot := pivotRows19 initial live.1
  let env0 := [Value.nat n,stateVal initial,stateVal current.domains,pairsVal current.tables,rowsVal20 rows]
  let env1 := rowsVal20 live.1::env0
  let env2 := optionEnc20 (fun v : Fin n => Value.nat v.val) pivot.1::env1
  obtain ⟨tl,el,bl⟩ := live_rows_eval20 P code.sampling.h0 code.sampling.h9400 code.h9463 code.h9464 current.domains rows
  have al : Evals P env0 [.var 2,.var 4] [stateVal current.domains,rowsVal20 rows] 11 :=
    Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl) (Evals.nil _))
  have liveRun := Eval.call al code.h9465 el
  obtain ⟨tp,ep,bp⟩ := pivot_eval20 P code.sampling code.h9410 code.h9460 code.h9461 code.h9462 code.h9490 initial live.1
  have ap : Evals P env1 [.var 2,.var 0,.var 1] [stateVal initial,rowsVal20 live.1,.nat n] 10 :=
    Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl) (Evals.nil _)))
  have pivotRun := Eval.call ap code.h9491 ep
  cases choice : pivot.1 with
  | none =>
    have test : Eval P env2 (.isnil (.var 0)) (.nat 1) 2 :=
      Eval.isnil_nil (by simpa only [env2,choice,optionEnc20] using Eval.var (p:=P) (env:=env2) (i:=0) rfl)
    have finish := Eval.ite_pos
      (no:=.letE (.fst (.var 0)) (.letE (.call 9454 [.var 5,.var 0,.var 2,.var 3])
        (.letE (.call 9657 [.var 4,.var 6,.var 7,.var 1,.var 0]) (.pair (.pair (.var 2) (.var 0)) .nil))))
      (by decide : (1:Nat)≠0) test (Eval.nil _)
    refine ⟨(11+tl+P.length+1)+((10+tp+P.length+1)+5+1)+1,?_,?_⟩
    · simpa only [selectGainRowsBody21,selectGainRows21,live,pivot,choice,Option.map_none,optionEnc20,
        env0,env1,env2,Nat.size_one,Nat.reduceAdd] using Eval.letE liveRun (Eval.letE pivotRun finish)
    · unfold selectGainRowsPrice21
      dsimp only [live,pivot] at *
      rw [choice]
      omega
  | some v =>
    let targets := targetsRows19 current.domains v live.1
    let color := Phase18.chooseColor (decode19 current) v targets.1.toFinset
    let env3 := Value.nat v.val::env2
    let env4 := vertexListVal targets.1::env3
    let env5 := Value.nat color.val::env4
    have test : Eval P env2 (.isnil (.var 0)) (.nat 0) 2 :=
      Eval.isnil_pair (by simpa only [env2,choice,optionEnc20] using Eval.var (p:=P) (env:=env2) (i:=0) rfl)
    have unwrapped : Eval P env2 (.fst (.var 0)) (.nat v.val) 2 :=
      Eval.fst (by simpa only [env2,choice,optionEnc20] using Eval.var (p:=P) (env:=env2) (i:=0) rfl)
    obtain ⟨tt,et,bt⟩ := targets_rows_eval20 P code.sampling.h0 code.sampling.h100 code.sampling.h101 code.sampling.h9400
      code.h9450 code.h9451 code.h9452 code.h9453 current.domains v live.1
    have atarget : Evals P env3 [.var 5,.var 0,.var 2,.var 3]
        [stateVal current.domains,.nat v.val,rowsVal20 live.1,.nat n] 19 :=
      Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl)
        (Evals.cons (Eval.var rfl) (Evals.nil _))))
    have targetRun := Eval.call atarget code.h9454 et
    obtain ⟨tc0,ec0,bc0⟩ := gain_choose_color_execution20 current v targets.1 (targets_nodup19 _ _ _) hl ht hb
    obtain ⟨tc,ec,bc⟩ := eval_transport20 code.gain ec0
    have colorBound := bc.trans (Nat.mul_le_mul_left (P.length+1) bc0)
    have acolor : Evals P env4 [.var 4,.var 6,.var 7,.var 1,.var 0]
        [.nat n,stateVal current.domains,pairsVal current.tables,.nat v.val,vertexListVal targets.1] 29 := by
      simpa only [vertexListVal,natsVal,List.map_map,Function.comp_def] using
        Evals.cons (Eval.var (p:=P) (env:=env4) (i:=4) rfl) (Evals.cons (Eval.var (p:=P) (env:=env4) (i:=6) rfl)
          (Evals.cons (Eval.var (p:=P) (env:=env4) (i:=7) rfl) (Evals.cons (Eval.var (p:=P) (env:=env4) (i:=1) rfl)
            (Evals.cons (Eval.var (p:=P) (env:=env4) (i:=0) rfl) (Evals.nil _)))))
    have ec' : Eval P [.nat n,stateVal current.domains,pairsVal current.tables,.nat v.val,vertexListVal targets.1]
        gainChooseColorBody20 (.nat color.val) tc := by
      simpa only [color,vertexListVal,natsVal,List.map_map,Function.comp_def] using ec
    have colorRun := Eval.call acolor code.h9657 ec'
    have answer : Eval P env5 (.pair (.pair (.var 2) (.var 0)) .nil)
        (optionEnc20 pivotColorVal20 (some (v,color))) 7 :=
      Eval.pair (Eval.pair (Eval.var rfl) (Eval.var rfl)) (Eval.nil _)
    refine ⟨(11+tl+P.length+1)+((10+tp+P.length+1)+
      (2+(2+((19+tt+P.length+1)+((29+tc+P.length+1)+7+1)+1)+1)+1)+1)+1,?_,?_⟩
    · simpa only [selectGainRowsBody21,selectGainRows21,live,pivot,targets,color,choice,Option.map_some,
        env0,env1,env2,env3,env4,env5] using
        Eval.letE liveRun (Eval.letE pivotRun (Eval.ite_zero (yes:=.nil) test
          (Eval.letE unwrapped (Eval.letE targetRun (Eval.letE colorRun answer)))))
    · unfold selectGainRowsPrice21
      dsimp only [live,pivot] at *
      rw [choice]
      dsimp only [targets,live] at colorBound ⊢
      simp only [Nat.add_assoc]
      nlinarith only [bl,bp,bt,colorBound]

theorem select_gain_rows_closed_execution21 {n : Nat} (initial : State n) (current : Flat19 n)
    (rows : List (Route n×Nat)) (hl : current.domains.length≤3*n) (ht : current.tables.length≤9*n*n)
    (hb : ∀z∈current.tables,z.1≤3*n+3 ∧ z.2≤3*n+3) :
    BoundedRun selectGainRowsProgram21 [.nat n,stateVal initial,stateVal current.domains,pairsVal current.tables,rowsVal20 rows]
      selectGainRowsBody21 (optionEnc20 pivotColorVal20 (selectGainRows21 initial current rows))
      (selectGainRowsPrice21 selectGainRowsProgram21 initial current rows) :=
  select_gain_rows_execution21 selectGainRowsProgram21 select_gain_code21 initial current rows hl ht hb

end SmallDiameterColoring.D3C65.Gain.SamplingRAM21
