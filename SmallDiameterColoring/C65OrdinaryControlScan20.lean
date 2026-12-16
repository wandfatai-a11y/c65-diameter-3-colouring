import SmallDiameterColoring.C65OrdinaryControlPrograms20

namespace SmallDiameterColoring.D3C65.OrdinaryControl20
open Exec SIM14 SIM14.Propagation SIM14.Family15 SIM14.Catalog20 Solver18 Reconstruction20 SamplingRAM20
set_option maxRecDepth 12000
set_option maxHeartbeats 1000000

def scanFee20 (P : Program) (n : Nat) : Nat :=returnedFee20 P n+2*P.length+100

def scanPrice20 (P : Program) (n : Nat) {p : Problem18} (childPrice : NativeBranch20 p→Nat)
    (bs : List (NativeBranch20 p)) : Nat :=(bs.map childPrice).sum+(bs.length+1)*scanFee20 P n

theorem scan_none_price20 (U T S F C len : Nat) (ht:T≤S+(len+1)*F) (hf:2*C+100≤F) :
    2+(2+(2+((18+U+C+1)+(2+(13+T+C+1)+2)+1)+1)+1)+1≤U+S+(len+1+1)*F := by nlinarith

theorem scan_some_price20 (U S F C R len : Nat) (hf:R+2*C+100≤F) :
    2+(2+(2+((18+U+C+1)+(2+(8+R+C+1)+1)+1)+1)+1)+1≤U+S+(len+1+1)*F := by nlinarith

/-- Actual ordered findSome execution; callbacks are only the fixed recursive
label9506. Every tried child and every performed frame reconstruction is paid. -/
theorem scan_execution20 (P : Program)
    (code:PreservesLookup20 reconstructionProgram20 P) (h9853:lookup P 9853=some liftBody20)
    (h9504:lookup P 9504=some applyFrameBody20) (h9506:lookup P 9506=some solveBody20)
    (h9507:lookup P 9507=some scanBody20) (h9508:lookup P 9508=some applyReturnedBody20)
    (p : Problem18) (k : Nat) (childPrice : NativeBranch20 p→Nat) (bs : List (NativeBranch20 p))
    (children:∀b∈bs,BoundedRun P
      [edgesVal b.toBranch.child.graph,stateVal b.toBranch.child.state,.nat b.toBranch.child.vertices,.nat k]
      solveBody20 (answerVal20 (solveNative20 k b.toBranch.child)) (childPrice b)) :
    BoundedRun P [listVal (bs.map NativeBranch20.value),.nat k] scanBody20
      (answerVal20 (bs.findSome? (fun b=>(solveNative20 k b.toBranch.child).map b.toBranch.lift)))
      (scanPrice20 P p.vertices childPrice bs) := by
  induction bs with
  | nil =>
    have test:Eval P [Value.nil,.nat k] (.isnil (.var 0)) (.nat 1) 2 :=Eval.isnil_nil (Eval.var rfl)
    have run:=Eval.ite_pos (p:=P)
      (no:=Expr.letE (.fst (.var 0)) (.letE (.fst (.var 0))
        (.letE (.call 9506 [listField 0 1,listField 0 2,listField 0 0,.var 3])
          (.ite (.isnil (.var 0)) (.call 9507 [.snd (.var 3),.var 4]) (.call 9508 [.var 0,.snd (.var 2)])))))
      (by decide:(1:Nat)≠0) test (Eval.nil _)
    refine ⟨5,?_,?_⟩
    · simpa only [scanBody20,List.map_nil,listVal,List.findSome?_nil,answerVal20,Nat.size_one,Nat.reduceAdd] using run
    · simp only [scanPrice20,List.map_nil,List.sum_nil,List.length_nil,Nat.zero_add,Nat.one_mul]
      unfold scanFee20;omega
  | cons b bs ih =>
    let a:=solveNative20 k b.toBranch.child
    let env0:=[listVal ((b::bs).map NativeBranch20.value),Value.nat k]
    let env1:=b.value::env0
    let env2:=problemVal20 b.child::env1
    let env3:=answerVal20 a::env2
    have nonempty:BoundedRun P env0 (.isnil (.var 0)) (.nat 0) 2 :=⟨_,Eval.isnil_pair (Eval.var rfl),le_rfl⟩
    have branch:BoundedRun P env0 (.fst (.var 0)) b.value 2 :=⟨_,Eval.fst (Eval.var rfl),le_rfl⟩
    have problem:BoundedRun P env1 (.fst (.var 0)) (problemVal20 b.child) 2 :=⟨_,Eval.fst (Eval.var rfl),le_rfl⟩
    have args:Evals P env2 [listField 0 1,listField 0 2,listField 0 0,.var 3]
        [edgesVal b.toBranch.child.graph,stateVal b.toBranch.child.state,.nat b.toBranch.child.vertices,.nat k] 18 := by
      rw [native_child_source20]
      exact Evals.cons (Eval.fst (Eval.snd (Eval.var rfl)))
        (Evals.cons (Eval.fst (Eval.snd (Eval.snd (Eval.var rfl))))
          (Evals.cons (Eval.fst (Eval.var rfl)) (Evals.cons (Eval.var rfl) (Evals.nil _))))
    have called:=call_run20 args h9506 (children b (by simp))
    cases found:a with
    | none =>
      have test:BoundedRun P env3 (.isnil (.var 0)) (.nat 1) 2 :=
        ⟨_,Eval.isnil_nil (by simpa only [env3,found,answerVal20] using Eval.var (p:=P) (env:=env3) (i:=0) rfl),le_rfl⟩
      have tailRun:=ih (by intro x hx;exact children x (by simp [hx]))
      have tailArgs:Evals P env3 [.snd (.var 3),.var 4] [listVal (bs.map NativeBranch20.value),.nat k] 13 :=
        Evals.cons (Eval.snd (Eval.var rfl)) (Evals.cons (Eval.var rfl) (Evals.nil _))
      have tailCalled:=call_run20 tailArgs h9507 tailRun
      have tested:=true_run20 (no:=.call 9508 [.var 0,.snd (.var 2)]) test tailCalled
      have run:=false_run20 (yes:=.nil) nonempty (let_run20 branch (let_run20 problem (let_run20 called tested)))
      have source:(b::bs).findSome? (fun b=>(solveNative20 k b.toBranch.child).map b.toBranch.lift)=
          bs.findSome? (fun b=>(solveNative20 k b.toBranch.child).map b.toBranch.lift) := by
        simp only [List.findSome?_cons,show solveNative20 k b.toBranch.child=none from found,Option.map]
      rw [source]
      refine weaken_run20 (by simpa only [scanBody20,env0,env1,env2,env3,a] using run) ?_
      simpa only [scanPrice20,List.map_cons,List.sum_cons,List.length_cons] using
        scan_none_price20 (childPrice b) (scanPrice20 P p.vertices childPrice bs)
          (bs.map childPrice).sum (scanFee20 P p.vertices) P.length bs.length le_rfl
          (by unfold scanFee20;omega)
    | some f =>
      have test:BoundedRun P env3 (.isnil (.var 0)) (.nat 0) 2 :=
        ⟨_,Eval.isnil_pair (by simpa only [env3,found,answerVal20] using Eval.var (p:=P) (env:=env3) (i:=0) rfl),le_rfl⟩
      have returned:=apply_returned_execution20 P code h9853 h9504 b (some f)
      have retArgs:Evals P env3 [.var 0,.snd (.var 2)] [answerVal20 (some f),b.frameVal] 8 := by
        exact Evals.cons (by simpa only [env3,found] using Eval.var (p:=P) (env:=env3) (i:=0) rfl)
          (Evals.cons (Eval.snd (Eval.var rfl)) (Evals.nil _))
      have retCalled:=call_run20 retArgs h9508 returned
      have tested:=false_run20 (yes:=.call 9507 [.snd (.var 3),.var 4]) test retCalled
      have run:=false_run20 (yes:=.nil) nonempty (let_run20 branch (let_run20 problem (let_run20 called tested)))
      have source:(b::bs).findSome? (fun b=>(solveNative20 k b.toBranch.child).map b.toBranch.lift)=some (b.toBranch.lift f) := by
        simp only [List.findSome?_cons,show solveNative20 k b.toBranch.child=some f from found,Option.map]
      rw [source]
      refine weaken_run20 (by simpa only [scanBody20,env0,env1,env2,env3,a,Option.map] using run) ?_
      simpa only [scanPrice20,List.map_cons,List.sum_cons,List.length_cons] using
        scan_some_price20 (childPrice b) (bs.map childPrice).sum (scanFee20 P p.vertices) P.length
          (returnedFee20 P p.vertices) bs.length (by unfold scanFee20;omega)

end SmallDiameterColoring.D3C65.OrdinaryControl20
