import SmallDiameterColoring.C65GainControllerReturned21
import SmallDiameterColoring.C65GainBranchRepresentation21

namespace SmallDiameterColoring.D3C65.Gain.Control21
open Exec SIM14 SIM14.Propagation SIM14.Family15 SIM14.Catalog20 Solver18 Reconstruction20 SamplingRAM20
set_option maxRecDepth 12000
set_option maxHeartbeats 1000000

theorem gain_scan_none_price21 (U T S F C len : Nat) (ht:T≤S+(len+1)*F) (hf:2*C+100≤F) :
    2+(2+(2+((18+U+C+1)+(2+(13+T+C+1)+2)+1)+1)+1)+1≤U+S+(len+1+1)*F := by nlinarith

theorem gain_scan_some_price21 (U S F C R len : Nat) (hf:R+2*C+100≤F) :
    2+(2+(2+((18+U+C+1)+(2+(8+R+C+1)+1)+1)+1)+1)+1≤U+S+(len+1+1)*F := by nlinarith

/-- Actual ordered findSome execution; callbacks are only the fixed recursive
label13106. Every tried child and every performed frame reconstruction is paid. -/
theorem gain_scan_execution21 (P : Program)
    (code:PreservesLookup20 gainFrameProgram21 P)
    (h13004:lookup P 13004=some applyGainFrameBody21) (h13106:lookup P 13106=some gainSolveBody21)
    (h13107:lookup P 13107=some gainScanBody21) (h13108:lookup P 13108=some gainReturnedBody21)
    (p : Problem18) (k : Nat) (childPrice : NativeBranch21 p→Nat) (bs : List (NativeBranch21 p))
    (vs : List Value) (represented : NativeCanonicalBranchesRep21 bs vs)
    (children:∀b∈bs,∀s : Physical19.Flat19 b.child.vertices,
      Physical19.decode19 s=b.child.data → CanonicalFlat21 s → BoundedRun P
        [.nat b.child.vertices,stateVal s.domains,pairsVal s.tables,.nat k]
        gainSolveBody21 (answerVal21 (solveNative21 k b.toBranch.child)) (childPrice b)) :
    BoundedRun P [listVal vs,.nat k] gainScanBody21
      (answerVal21 (bs.findSome? (fun b=>(solveNative21 k b.toBranch.child).map b.toBranch.lift)))
      (gainScanPrice21 P p.vertices childPrice bs) := by
  induction represented with
  | nil =>
    have test:Eval P [Value.nil,.nat k] (.isnil (.var 0)) (.nat 1) 2 :=Eval.isnil_nil (Eval.var rfl)
    have run:=Eval.ite_pos (p:=P)
      (no:=Expr.letE (.fst (.var 0)) (.letE (.fst (.var 0))
        (.letE (.call 13106 [frameField21 0 0,frameField21 0 1,frameField21 0 2,.var 3])
          (.ite (.isnil (.var 0)) (.call 13107 [.snd (.var 3),.var 4]) (.call 13108 [.var 0,.snd (.var 2)])))))
      (by decide:(1:Nat)≠0) test (Eval.nil _)
    refine ⟨5,?_,?_⟩
    · simpa only [gainScanBody21,List.map_nil,listVal,List.findSome?_nil,answerVal21,Nat.size_one,Nat.reduceAdd] using run
    · simp only [gainScanPrice21,List.map_nil,List.sum_nil,List.length_nil,Nat.zero_add,Nat.one_mul]
      unfold gainScanFee21;omega
  | @cons b v bs vs head tail ih =>
    obtain ⟨s,source,canonical,value⟩:=head
    subst v
    let a:=solveNative21 k b.toBranch.child
    let env0:=[listVal (.pair (physicalProblemVal21 s) b.frameVal::vs),Value.nat k]
    let env1:=(.pair (physicalProblemVal21 s) b.frameVal)::env0
    let env2:=physicalProblemVal21 s::env1
    let env3:=answerVal21 a::env2
    have nonempty:BoundedRun P env0 (.isnil (.var 0)) (.nat 0) 2 :=⟨_,Eval.isnil_pair (Eval.var rfl),le_rfl⟩
    have branch:BoundedRun P env0 (.fst (.var 0)) (.pair (physicalProblemVal21 s) b.frameVal) 2 :=⟨_,Eval.fst (Eval.var rfl),le_rfl⟩
    have problem:BoundedRun P env1 (.fst (.var 0)) (physicalProblemVal21 s) 2 :=⟨_,Eval.fst (Eval.var rfl),le_rfl⟩
    have args:Evals P env2 [frameField21 0 0,frameField21 0 1,frameField21 0 2,.var 3]
        [.nat b.child.vertices,stateVal s.domains,pairsVal s.tables,.nat k] 18 := by
      exact Evals.cons (Eval.fst (Eval.var rfl))
        (Evals.cons (Eval.fst (Eval.snd (Eval.var rfl)))
          (Evals.cons (Eval.fst (Eval.snd (Eval.snd (Eval.var rfl)))) (Evals.cons (Eval.var rfl) (Evals.nil _))))
    have called:=call_run20 args h13106 (children b (by simp) s source canonical)
    cases found:a with
    | none =>
      have test:BoundedRun P env3 (.isnil (.var 0)) (.nat 1) 2 :=
        ⟨_,Eval.isnil_nil (by simpa only [env3,found,answerVal21] using Eval.var (p:=P) (env:=env3) (i:=0) rfl),le_rfl⟩
      have tailRun:=ih (by intro x hx sx hs hc;exact children x (by simp [hx]) sx hs hc)
      have tailArgs:Evals P env3 [.snd (.var 3),.var 4] [listVal vs,.nat k] 13 :=
        Evals.cons (Eval.snd (Eval.var rfl)) (Evals.cons (Eval.var rfl) (Evals.nil _))
      have tailCalled:=call_run20 tailArgs h13107 tailRun
      have tested:=true_run20 (no:=.call 13108 [.var 0,.snd (.var 2)]) test tailCalled
      have run:=false_run20 (yes:=.nil) nonempty (let_run20 branch (let_run20 problem (let_run20 called tested)))
      have source:(b::bs).findSome? (fun b=>(solveNative21 k b.toBranch.child).map b.toBranch.lift)=
          bs.findSome? (fun b=>(solveNative21 k b.toBranch.child).map b.toBranch.lift) := by
        simp only [List.findSome?_cons,show solveNative21 k b.toBranch.child=none from found,Option.map]
      rw [source]
      refine weaken_run20 (by simpa only [gainScanBody21,env0,env1,env2,env3,a] using run) ?_
      simpa only [gainScanPrice21,List.map_cons,List.sum_cons,List.length_cons] using
        gain_scan_none_price21 (childPrice b) (gainScanPrice21 P p.vertices childPrice bs)
          (bs.map childPrice).sum (gainScanFee21 P p.vertices) P.length bs.length le_rfl
          (by unfold gainScanFee21;omega)
    | some f =>
      have test:BoundedRun P env3 (.isnil (.var 0)) (.nat 0) 2 :=
        ⟨_,Eval.isnil_pair (by simpa only [env3,found,answerVal21] using Eval.var (p:=P) (env:=env3) (i:=0) rfl),le_rfl⟩
      have returned:=gain_returned_execution21 P code h13004 b f
      have retArgs:Evals P env3 [.var 0,.snd (.var 2)] [answerVal21 (some f),b.frameVal] 8 := by
        exact Evals.cons (by simpa only [env3,found] using Eval.var (p:=P) (env:=env3) (i:=0) rfl)
          (Evals.cons (Eval.snd (Eval.var rfl)) (Evals.nil _))
      have retCalled:=call_run20 retArgs h13108 returned
      have tested:=false_run20 (yes:=.call 13107 [.snd (.var 3),.var 4]) test retCalled
      have run:=false_run20 (yes:=.nil) nonempty (let_run20 branch (let_run20 problem (let_run20 called tested)))
      have source:(b::bs).findSome? (fun b=>(solveNative21 k b.toBranch.child).map b.toBranch.lift)=some (b.toBranch.lift f) := by
        simp only [List.findSome?_cons,show solveNative21 k b.toBranch.child=some f from found,Option.map]
      rw [source]
      refine weaken_run20 (by simpa only [gainScanBody21,env0,env1,env2,env3,a,Option.map] using run) ?_
      simpa only [gainScanPrice21,List.map_cons,List.sum_cons,List.length_cons] using
        gain_scan_some_price21 (childPrice b) (bs.map childPrice).sum (gainScanFee21 P p.vertices) P.length
          (gainReturnedFee21 P p.vertices) bs.length (by unfold gainScanFee21;omega)

end SmallDiameterColoring.D3C65.Gain.Control21
