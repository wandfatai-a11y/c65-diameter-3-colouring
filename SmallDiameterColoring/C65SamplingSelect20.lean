import SmallDiameterColoring.C65SamplingPivot20
import SmallDiameterColoring.C65SamplingTargets20
import SmallDiameterColoring.C65OrdinaryColor20

namespace SmallDiameterColoring.D3C65.SamplingRAM20
open Exec D3 SIM14 SIM14.Propagation SIM14.Family15 SamplingCost19
open SmallDiameterColoring.C65.Geometry17
set_option maxHeartbeats 4000000
set_option maxRecDepth 12000

def pivotColorVal20 {n : Nat} (vc : Fin n×Color) : Value := .pair (.nat vc.1.val) (.nat vc.2.val)

def selectBody20 : Expr := .letE (.call 9465 [.var 2,.var 3])
  (.letE (.call 9491 [.var 2,.var 0,.var 5])
    (.ite (.isnil (.var 0)) .nil
      (.letE (.fst (.var 0))
        (.letE (.call 9454 [.var 5,.var 0,.var 2,.var 7])
          (.letE (.call 9316 [.var 4,.var 6,.var 1,.var 0,.var 8])
            (.pair (.pair (.var 2) (.var 0)) .nil))))))

structure SelectCode20 (P : Program) : Prop where
  sampling : SampleCode20 P
  serves : Ordinary20.ServesCode20 P
  h287 : lookup P 287=some lengthBody
  h9313 : lookup P 9313=some Ordinary20.targetServesBody20
  h9314 : lookup P 9314=some Ordinary20.targetFilterBody20
  h9315 : lookup P 9315=some Ordinary20.targetCountBody20
  h9316 : lookup P 9316=some Ordinary20.chooseColorBody20
  h9317 : lookup P 9317=some bestChecks15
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

def colorReserve20 (P : Program) (n : Nat) : Nat := 1000000000000000000*(P.length+1)*(n+5)^12
def selectFactor20 (P : Program) (n : Nat) : Nat :=
  liveFactor20 P n+pivotFactor20 P n+targetsFactor20 P n+colorReserve20 P n+4*P.length+200

theorem select_eval20 {n : Nat} (P : Program) (code:SelectCode20 P) (G : EGraph n)
    (initial current : State n) (hc:current.length≤3*n) (he:G.edges.length≤n*n) (rows : List (Route n×Nat)) :
    BoundedRun P [edgesVal G,stateVal initial,stateVal current,rowsVal20 rows,.nat n] selectBody20
      (optionEnc20 pivotColorVal20 (selectRows19 G initial current rows).1)
      (selectFactor20 P n*(selectRows19 G initial current rows).2) := by
  let live:=liveRows19 current rows
  let pivot:=pivotRows19 initial live.1
  let env0:=[edgesVal G,stateVal initial,stateVal current,rowsVal20 rows,Value.nat n]
  let env1:=rowsVal20 live.1::env0
  let env2:=optionEnc20 (fun v:Fin n=>Value.nat v.val) pivot.1::env1
  obtain ⟨tl,hl,hL⟩:=live_rows_eval20 P code.sampling.h0 code.sampling.h9400 code.h9463 code.h9464 current rows
  have al:Evals P env0 [.var 2,.var 3] [stateVal current,rowsVal20 rows] 10 :=
    Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl) (Evals.nil _))
  have liveRun:=Eval.call al code.h9465 hl
  obtain ⟨tp,hp,hP⟩:=pivot_eval20 P code.sampling code.h9410 code.h9460 code.h9461 code.h9462 code.h9490 initial live.1
  have ap:Evals P env1 [.var 2,.var 0,.var 5] [stateVal initial,rowsVal20 live.1,.nat n] 14 :=
    Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl) (Evals.nil _)))
  have pivotRun:=Eval.call ap code.h9491 hp
  cases choice:pivot.1 with
  | none =>
    have test:Eval P env2 (.isnil (.var 0)) (.nat 1) 2 :=
      Eval.isnil_nil (by simpa only [env2,choice,optionEnc20] using Eval.var (p:=P) (env:=env2) (i:=0) rfl)
    have finish:=Eval.ite_pos
      (no:=.letE (.fst (.var 0)) (.letE (.call 9454 [.var 5,.var 0,.var 2,.var 7])
        (.letE (.call 9316 [.var 4,.var 6,.var 1,.var 0,.var 8]) (.pair (.pair (.var 2) (.var 0)) .nil))))
      (by decide:(1:Nat)≠0) test (Eval.nil _)
    refine ⟨(10+tl+P.length+1)+((14+tp+P.length+1)+5+1)+1,?_,?_⟩
    · simpa only [selectBody20,selectRows19,live,pivot,choice,optionEnc20,env0,env1,env2,Nat.size_one,Nat.reduceAdd] using
        Eval.letE liveRun (Eval.letE pivotRun finish)
    · unfold selectRows19 selectFactor20
      dsimp only [live,pivot] at *
      rw [choice]
      dsimp only
      nlinarith
  | some v =>
    let targets:=targetsRows19 current v live.1
    let color:=chooseColor19 G current v targets.1
    let env3:=Value.nat v.val::env2
    let env4:=vertexListVal targets.1::env3
    let env5:=Value.nat color.1.val::env4
    have test:Eval P env2 (.isnil (.var 0)) (.nat 0) 2 :=
      Eval.isnil_pair (by simpa only [env2,choice,optionEnc20] using Eval.var (p:=P) (env:=env2) (i:=0) rfl)
    have unwrapped:Eval P env2 (.fst (.var 0)) (.nat v.val) 2 :=
      Eval.fst (by simpa only [env2,choice,optionEnc20] using Eval.var (p:=P) (env:=env2) (i:=0) rfl)
    obtain ⟨tt,ht,hT⟩:=targets_rows_eval20 P code.sampling.h0 code.sampling.h100 code.sampling.h101 code.sampling.h9400
      code.h9450 code.h9451 code.h9452 code.h9453 current v live.1
    have atarget:Evals P env3 [.var 5,.var 0,.var 2,.var 7] [stateVal current,.nat v.val,rowsVal20 live.1,.nat n] 23 :=
      Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl)
        (Evals.cons (Eval.var rfl) (Evals.nil _))))
    have targetRun:=Eval.call atarget code.h9454 ht
    have length:targets.1.length≤n := by
      simp only [targets,targetsRows19,Costed.filterM_value,rangeFin19]
      exact (List.length_filter_le _ _).trans (by simp)
    obtain ⟨tc,ec,hC⟩:=Ordinary20.choose_color_execution20 P code.serves code.h9313 code.h9314 code.h287
      code.h9315 code.h9317 G current hc he v targets.1 length
    have colorBound:tc≤colorReserve20 P n := hC.trans (Ordinary20.choose_color_time_polynomial20 P n _ _ hc length)
    have acolor:Evals P env4 [.var 4,.var 6,.var 1,.var 0,.var 8]
        [edgesVal G,stateVal current,.nat v.val,vertexListVal targets.1,.nat n] 30 :=
      Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl)
        (Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl) (Evals.nil _)))))
    have colorRun:=Eval.call acolor code.h9316 ec
    have answer:Eval P env5 (.pair (.pair (.var 2) (.var 0)) .nil)
        (optionEnc20 pivotColorVal20 (some (v,color.1))) 7 :=
      Eval.pair (Eval.pair (Eval.var rfl) (Eval.var rfl)) (Eval.nil _)
    refine ⟨(10+tl+P.length+1)+((14+tp+P.length+1)+
      (2+(2+((23+tt+P.length+1)+((30+tc+P.length+1)+7+1)+1)+1)+1)+1)+1,?_,?_⟩
    · simpa only [selectBody20,selectRows19,choice,live,pivot,targets,color,env0,env1,env2,env3,env4,env5] using
        Eval.letE liveRun (Eval.letE pivotRun (Eval.ite_zero (yes:=.nil) test
          (Eval.letE unwrapped (Eval.letE targetRun (Eval.letE colorRun answer)))))
    · unfold selectRows19 selectFactor20
      dsimp only [live,pivot] at *
      rw [choice]
      dsimp only
      nlinarith

def selectEntries20 : Program := [(9492,selectBody20)]
def selectProgram20 : Program := pivotProgram20++targetsEntries20++Ordinary20.colorProgram20++selectEntries20

theorem select_code20 : SelectCode20 selectProgram20 := by
  constructor
  · constructor <;> rfl
  · constructor <;> rfl
  all_goals rfl

theorem select_closed_eval20 {n : Nat} (G : EGraph n) (initial current : State n)
    (hc:current.length≤3*n) (he:G.edges.length≤n*n) (rows : List (Route n×Nat)) :
    BoundedRun selectProgram20 [edgesVal G,stateVal initial,stateVal current,rowsVal20 rows,.nat n] selectBody20
      (optionEnc20 pivotColorVal20 (selectRows19 G initial current rows).1)
      (selectFactor20 selectProgram20 n*(selectRows19 G initial current rows).2) :=
  select_eval20 selectProgram20 select_code20 G initial current hc he rows

end SmallDiameterColoring.D3C65.SamplingRAM20
