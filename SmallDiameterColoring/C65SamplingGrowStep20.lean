import SmallDiameterColoring.C65SamplingControl20

namespace SmallDiameterColoring.D3C65.SamplingRAM20
open Exec D3 SIM14 SIM14.Propagation SIM14.Family15 SamplingCost19 Catalog20
open SmallDiameterColoring.C65.Geometry17
set_option maxHeartbeats 4000000
set_option maxRecDepth 12000

theorem descendant_price20 (F C sub a b l r : Nat) (hchild:C+1≤F) (hframe:4*C+sub+227≤F) :
    2+((12+sub)+((31+(C+1)*a+C+1)+((35+(C+1)*b+C+1)+
      ((52+F*l+C+1)+((57+F*r+C+1)+28+1)+1)+1)+1)+1)+1≤F*(a+b+l+r+1) := by
  nlinarith

theorem grow_step_eval20 {n : Nat} (P : Program) (code:GrowCode20 P) (F : Nat)
    (childPaid:P.length+1≤F) (frameCap:4*P.length+Arithmetic.scalarCeiling (n+3)+227≤F) (G : EGraph n)
    (initial : State n) (rows : List (Route n×Nat)) (k : Nat)
    (recurse:∀current:State n,current.length≤3*n→Restricts (sem current) (sem initial)→
      BoundedRun P [edgesVal G,stateVal initial,stateVal current,rowsVal20 rows,.nat n,.nat k] growBody20
        (treeVal20 (growC19 G initial rows k current).1) (F*(growC19 G initial rows k current).2))
    (current : State n) (hc:current.length≤3*n) (restricted:Restricts (sem current) (sem initial))
    (fuel:k+1≤n+1) (v : Fin n) (c : Color) :
    BoundedRun P [optionEnc20 pivotColorVal20 (some (v,c)),.nat 0,.nat 0,edgesVal G,stateVal initial,stateVal current,
        rowsVal20 rows,.nat n,.nat (k+1)] growDescBody20
      (treeVal20 (.step current v c (growC19 G initial rows k (shortChild19 G current v c).1).1
        (growC19 G initial rows k (longChild19 G current v c).1).1))
      (F*((shortChild19 G current v c).2+(longChild19 G current v c).2+
        (growC19 G initial rows k (shortChild19 G current v c).1).2+
        (growC19 G initial rows k (longChild19 G current v c).1).2+1)) := by
  let short:=shortChild19 G current v c
  let long:=longChild19 G current v c
  let left:=growC19 G initial rows k short.1
  let right:=growC19 G initial rows k long.1
  let env3:=[optionEnc20 pivotColorVal20 (some (v,c)),Value.nat 0,Value.nat 0,edgesVal G,stateVal initial,stateVal current,
    rowsVal20 rows,Value.nat n,Value.nat (k+1)]
  let env4:=pivotColorVal20 (v,c)::env3
  let env5:=Value.nat k::env4
  let env6:=stateVal short.1::env5
  let env7:=stateVal long.1::env6
  let env8:=treeVal20 left.1::env7
  let env9:=treeVal20 right.1::env8
  have unwrap:BoundedRun P env3 (.fst (.var 0)) (pivotColorVal20 (v,c)) 2 := ⟨_,Eval.fst (Eval.var rfl),le_rfl⟩
  have predecessor:BoundedRun P env4 (.bin .sub (.var 9) (.lit 1)) (.nat k)
      (12+scalarCost .sub (k+1) 1) := by
    refine ⟨12+scalarCost .sub (k+1) 1,?_,le_rfl⟩
    simpa [evalOp,Nat.size_one] using Eval.bin .sub (Eval.var (p:=P) (env:=env4) (i:=9) rfl) (Eval.lit _ 1)
  have aShort:Evals P env5 [.var 5,.var 7,.var 1,.var 9]
      [edgesVal G,stateVal current,pairVal (indexPair (v,c)),.nat n] 31 :=
    Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl)
      (Evals.cons (Eval.var rfl) (Evals.nil _))))
  have shortRun:=call_run20 aShort code.h39 (short_child_linked20 P code.rules G current v c)
  have aLong:Evals P env6 [.var 6,.var 8,.var 2,.var 10]
      [edgesVal G,stateVal current,pairVal (indexPair (v,c)),.nat n] 35 :=
    Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl)
      (Evals.cons (Eval.var rfl) (Evals.nil _))))
  have longRun:=call_run20 aLong code.h17 (long_child_linked20 P code.rules G current v c)
  have frames:=child_frames20 G initial current v c hc restricted
  have aLeft:Evals P env7 [.var 7,.var 8,.var 1,.var 10,.var 11,.var 2]
      [edgesVal G,stateVal initial,stateVal short.1,rowsVal20 rows,.nat n,.nat k] 52 :=
    Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl)
      (Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl) (Evals.nil _))))))
  have leftRun:=call_run20 aLeft code.h9493 (recurse short.1 frames.1.1 frames.1.2)
  have aRight:Evals P env8 [.var 8,.var 9,.var 1,.var 11,.var 12,.var 3]
      [edgesVal G,stateVal initial,stateVal long.1,rowsVal20 rows,.nat n,.nat k] 57 :=
    Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl)
      (Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl) (Evals.nil _))))))
  have rightRun:=call_run20 aRight code.h9493 (recurse long.1 frames.2.1 frames.2.2)
  have size2:(2:Nat).size=2 := by simpa only [Nat.pow_one,Nat.reduceAdd] using (Nat.size_pow (n:=1))
  have result:BoundedRun P env9 growResultBody20 (treeVal20 (.step current v c left.1 right.1)) 28 := by
    refine ⟨28,?_,le_rfl⟩
    simpa only [growResultBody20,treeVal20,size2,Nat.reduceAdd] using Eval.pair (Eval.lit (p:=P) env9 2)
      (Eval.pair (Eval.var (p:=P) (env:=env9) (i:=11) rfl)
        (Eval.pair (Eval.var (p:=P) (env:=env9) (i:=5) rfl)
          (Eval.pair (Eval.var (p:=P) (env:=env9) (i:=1) rfl) (Eval.var (p:=P) (env:=env9) (i:=0) rfl))))
  have run:=let_run20 unwrap (let_run20 predecessor (let_run20 shortRun (let_run20 longRun
    (let_run20 leftRun (let_run20 rightRun result)))))
  have fuelFee:scalarCost .sub (k+1) 1≤Arithmetic.scalarCeiling (n+3) := by
    apply Arithmetic.scalarCost_bound <;> (try simp only [evalOp]) <;> omega
  have framePaid:4*P.length+scalarCost .sub (k+1) 1+227≤F := by omega
  refine weaken_run20 (by simpa only [growDescBody20,env3,env4,env5,env6,env7,env8,env9,short,long,left,right] using run) ?_
  have paid:=descendant_price20 (F) P.length (scalarCost .sub (k+1) 1)
    short.2 long.2 left.2 right.2 childPaid (by omega)
  dsimp only [short,long,left,right] at paid ⊢
  omega

end SmallDiameterColoring.D3C65.SamplingRAM20
