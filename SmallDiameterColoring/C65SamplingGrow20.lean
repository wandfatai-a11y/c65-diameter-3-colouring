import SmallDiameterColoring.C65SamplingGrowStep20
import SmallDiameterColoring.C65SamplingGrowEquations20

namespace SmallDiameterColoring.D3C65.SamplingRAM20
open Exec D3 SIM14 SIM14.Propagation SIM14.Family15 SamplingCost19 Catalog20
open SmallDiameterColoring.C65.Geometry17
set_option maxHeartbeats 1000000
set_option maxRecDepth 12000

theorem pay_prices20 (F R E S a b c d Q : Nat) (hr:R≤F) (he:E≤F) (hs:S≤F) (hq:Q≤F) :
    R*a+E*b+S*c+F*d+Q≤F*(a+b+c+d+1) := by nlinarith

theorem grow_case_price020 (F R E S C eq r e s d : Nat)
    (hR:R≤F) (hE:E≤F) (hS:S≤F) (hQ:3*C+100+eq≤F) :
    (11+R*r+C+1)+(1+6+2)+1≤F*(r+1) := by
  have paid:=pay_prices20 F R E S r 0 0 0 (C+22) hR hE hS (by omega)
  nlinarith

theorem grow_case_price120 (F R E S C eq r e s d : Nat)
    (hR:R≤F) (hE:E≤F) (hS:S≤F) (hQ:3*C+100+eq≤F) :
    (11+R*r+C+1)+(1+((17+E*e+C+1)+(1+8+2)+1)+1)+1≤F*(r+e+2) := by
  have paid:=pay_prices20 F R E S r e 0 0 (2*C+44) hR hE hS (by omega)
  nlinarith

theorem grow_case_price220 (F R E S C eq r e s d : Nat)
    (hR:R≤F) (hE:E≤F) (hS:S≤F) (hQ:3*C+100+eq≤F) :
    (11+R*r+C+1)+(1+((17+E*e+C+1)+(1+((9+eq)+8+2)+1)+1)+1)+1≤F*(r+e+2) := by
  have paid:=pay_prices20 F R E S r e 0 0 (2*C+54+eq) hR hE hS (by omega)
  nlinarith

theorem grow_case_price320 (F R E S C eq r e s d : Nat)
    (hR:R≤F) (hE:E≤F) (hS:S≤F) (hQ:3*C+100+eq≤F) :
    (11+R*r+C+1)+(1+((17+E*e+C+1)+(1+((9+eq)+((31+S*s+C+1)+(2+9+2)+1)+1)+1)+1)+1)+1≤F*(r+e+s+3) := by
  have paid:=pay_prices20 F R E S r e s 0 (3*C+100+eq) hR hE hS (by omega)
  nlinarith

theorem grow_case_price420 (F R E S C eq r e s d : Nat)
    (hR:R≤F) (hE:E≤F) (hS:S≤F) (hQ:3*C+100+eq≤F) :
    (11+R*r+C+1)+(1+((17+E*e+C+1)+(1+((9+eq)+((31+S*s+C+1)+(2+F*(d+1)+1)+1)+1)+1)+1)+1)+1≤F*(r+e+s+d+6) := by
  have paid:=pay_prices20 F R E S r e s (d+1) (3*C+100+eq) hR hE hS (by omega)
  nlinarith

theorem grow_factor_eval20 {n : Nat} (P : Program) (code:GrowCode20 P) (F : Nat)
    (R:rejectFactor20 P n≤F) (E:exitTime20 P n≤F) (S:selectFactor20 P n≤F)
    (Q0:3*P.length+100+Arithmetic.scalarCeiling (n+3)≤F)
    (childPaid:P.length+1≤F) (frameCap:4*P.length+Arithmetic.scalarCeiling (n+3)+227≤F) (G : EGraph n)
    (initial : State n) (hi:initial.length≤3*n) (he:G.edges.length≤n*n) (rows : List (Route n×Nat)) :
    ∀fuel:Nat,fuel≤n+1→∀current:State n,current.length≤3*n→Restricts (sem current) (sem initial)→
      BoundedRun P [edgesVal G,stateVal initial,stateVal current,rowsVal20 rows,.nat n,.nat fuel] growBody20
        (treeVal20 (growC19 G initial rows fuel current).1) (F*(growC19 G initial rows fuel current).2) := by
  intro fuel
  induction fuel using Nat.strong_induction_on with
  | h fuel ih =>
    intro enough current hc restricted
    let r:=reject19 current
    let e:=exit19 initial current
    let selected:=selectRows19 G initial current rows
    let env0:=[edgesVal G,stateVal initial,stateVal current,rowsVal20 rows,Value.nat n,Value.nat fuel]
    let env1:=boolVal r.1::env0
    let env2:=boolVal e.1::env1
    let env3:=optionEnc20 pivotColorVal20 selected.1::env2
    have fee:scalarCost .eq fuel 0≤Arithmetic.scalarCeiling (n+3) := by
      apply Arithmetic.scalarCost_bound <;> (try simp only [evalOp]) <;> (try split) <;> omega
    have Q:3*P.length+100+scalarCost .eq fuel 0≤F := by omega
    have rejectRun:=reject_eval20 P code.select.sampling.h0 code.h10 code.h11 code.select.sampling.h100 code.select.sampling.h101 current hc
    have ar:Evals P env0 [.var 2,.var 4] [stateVal current,.nat n] 11 :=
      Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl) (Evals.nil _))
    have calledReject:=call_run20 ar code.h12 rejectRun
    by_cases hr:r.1=true
    · have cond:BoundedRun P env1 (.var 0) (.nat 1) 1 := by
        refine ⟨1,?_,le_rfl⟩
        simpa only [env1,hr,boolVal,ite_true] using Eval.var (p:=P) (env:=env1) (i:=0) rfl
      have leaf:BoundedRun P env1 (.pair (.lit 0) (.var 3)) (treeVal20 (.rejected current)) 6 := by
        refine ⟨6,?_,le_rfl⟩
        simpa only [Nat.size_zero,Nat.reduceAdd] using Eval.pair (Eval.lit (p:=P) env1 0) (Eval.var (p:=P) (env:=env1) (i:=3) rfl)
      have run:=let_run20 calledReject (true_run20 (no:=.letE (.call 9480 [.var 2,.var 3,.var 5]) growAfterExit20) cond leaf)
      have source:growC19 G initial rows fuel current=(.rejected current,r.2+1) := by
        exact grow_reject_equation20 G initial current rows fuel hr
      simp only [source]
      refine weaken_run20 (by simpa only [growBody20,growAfterReject20,env0,env1,r] using run) ?_
      exact grow_case_price020 F (rejectFactor20 P n) (exitTime20 P n) (selectFactor20 P n) P.length (scalarCost .eq fuel 0) r.2 e.2 selected.2 0 R E S Q
    have hr0:r.1=false := Bool.eq_false_iff.mpr hr
    have rejectFalse:BoundedRun P env1 (.var 0) (.nat 0) 1 := by
      refine ⟨1,?_,le_rfl⟩
      simpa only [env1,hr0,boolVal,ite_false,Bool.false_eq_true] using Eval.var (p:=P) (env:=env1) (i:=0) rfl
    have exitRun:=exit_eval20 P code.select.sampling.h0 code.h14 code.h15 code.select.sampling.h100 code.select.sampling.h101
      initial current hi hc restricted
    have ae:Evals P env1 [.var 2,.var 3,.var 5] [stateVal initial,stateVal current,.nat n] 17 :=
      Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl) (Evals.nil _)))
    have calledExit:=call_run20 ae code.h9480 exitRun
    by_cases hx:e.1=true
    · have cond:BoundedRun P env2 (.var 0) (.nat 1) 1 := by
        refine ⟨1,?_,le_rfl⟩
        simpa only [env2,hx,boolVal,ite_true] using Eval.var (p:=P) (env:=env2) (i:=0) rfl
      have leaf:BoundedRun P env2 (.pair (.lit 1) (.var 4)) (treeVal20 (.exit current)) 8 := by
        refine ⟨8,?_,le_rfl⟩
        simpa only [Nat.size_one,Nat.reduceAdd] using Eval.pair (Eval.lit (p:=P) env2 1) (Eval.var (p:=P) (env:=env2) (i:=4) rfl)
      have afterExit:=true_run20 (no:=.ite (.bin .eq (.var 7) (.lit 0)) (.pair (.lit 1) (.var 4)) growAfterFuel20) cond leaf
      have run:=let_run20 calledReject (false_run20 (yes:=.pair (.lit 0) (.var 3)) rejectFalse (let_run20 calledExit afterExit))
      have source:growC19 G initial rows fuel current=(.exit current,r.2+e.2+2) := by
        exact grow_exit_equation20 G initial current rows fuel hr0 hx
      simp only [source]
      refine weaken_run20 (by simpa only [growBody20,growAfterReject20,growAfterExit20,env0,env1,env2,r,e] using run) ?_
      exact grow_case_price120 F (rejectFactor20 P n) (exitTime20 P n) (selectFactor20 P n) P.length (scalarCost .eq fuel 0) r.2 e.2 selected.2 0 R E S Q
    have hx0:e.1=false := Bool.eq_false_iff.mpr hx
    have exitFalse:BoundedRun P env2 (.var 0) (.nat 0) 1 := by
      refine ⟨1,?_,le_rfl⟩
      simpa only [env2,hx0,boolVal,ite_false,Bool.false_eq_true] using Eval.var (p:=P) (env:=env2) (i:=0) rfl
    have fuelTest:Eval P env2 (.bin .eq (.var 7) (.lit 0)) (.nat (evalOp .eq fuel 0)) (9+scalarCost .eq fuel 0) := by
      simpa only [Nat.size_zero,Nat.reduceAdd] using Eval.bin .eq (Eval.var (p:=P) (env:=env2) (i:=7) rfl) (Eval.lit _ 0)
    cases fuel with
    | zero =>
      have fuelZero:BoundedRun P env2 (.bin .eq (.var 7) (.lit 0)) (.nat 1) (9+scalarCost .eq 0 0) := by
        exact ⟨_,by simpa only [evalOp,ite_true] using fuelTest,le_rfl⟩
      have leaf:BoundedRun P env2 (.pair (.lit 1) (.var 4)) (treeVal20 (.exit current)) 8 := by
        refine ⟨8,?_,le_rfl⟩
        simpa only [Nat.size_one,Nat.reduceAdd] using Eval.pair (Eval.lit (p:=P) env2 1) (Eval.var (p:=P) (env:=env2) (i:=4) rfl)
      have checked:=true_run20 (no:=growAfterFuel20) fuelZero leaf
      have afterExit:=false_run20 (yes:=.pair (.lit 1) (.var 4)) exitFalse checked
      have run:=let_run20 calledReject (false_run20 (yes:=.pair (.lit 0) (.var 3)) rejectFalse (let_run20 calledExit afterExit))
      have source:growC19 G initial rows 0 current=(.exit current,r.2+e.2+2) := by
        exact grow_zero_equation20 G initial current rows hr0 hx0
      simp only [source]
      refine weaken_run20 (by simpa only [growBody20,growAfterReject20,growAfterExit20,env0,env1,env2,r,e] using run) ?_
      exact grow_case_price220 F (rejectFactor20 P n) (exitTime20 P n) (selectFactor20 P n) P.length (scalarCost .eq 0 0) r.2 e.2 selected.2 0 R E S Q
    | succ k =>
      have fuelNonzero:BoundedRun P env2 (.bin .eq (.var 7) (.lit 0)) (.nat 0) (9+scalarCost .eq (k+1) 0) := by
        exact ⟨_,by simpa only [evalOp,Nat.succ_ne_zero,ite_false] using fuelTest,le_rfl⟩
      have selectedRun:=select_eval20 P code.select G initial current hc he rows
      have aSelect:Evals P env2 [.var 2,.var 3,.var 4,.var 5,.var 6]
          [edgesVal G,stateVal initial,stateVal current,rowsVal20 rows,.nat n] 31 :=
        Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl)
          (Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl) (Evals.nil _)))))
      have calledSelect:=call_run20 aSelect code.h9492 selectedRun
      cases choice:selected.1 with
      | none =>
        have test:BoundedRun P env3 (.isnil (.var 0)) (.nat 1) 2 :=
          ⟨_,Eval.isnil_nil (by simpa only [env3,choice,optionEnc20] using Eval.var (p:=P) (env:=env3) (i:=0) rfl),le_rfl⟩
        have leaf:BoundedRun P env3 (.pair (.lit 1) (.var 5)) (treeVal20 (.exit current)) 9 := by
          refine ⟨9,?_,le_rfl⟩
          simpa only [Nat.size_one,Nat.reduceAdd] using Eval.pair (Eval.lit (p:=P) env3 1) (Eval.var (p:=P) (env:=env3) (i:=5) rfl)
        have afterSelect:=true_run20 (no:=growDescBody20) test leaf
        have afterFuel:=let_run20 calledSelect afterSelect
        have checked:=false_run20 (yes:=.pair (.lit 1) (.var 4)) fuelNonzero afterFuel
        have afterExit:=false_run20 (yes:=.pair (.lit 1) (.var 4)) exitFalse checked
        have run:=let_run20 calledReject (false_run20 (yes:=.pair (.lit 0) (.var 3)) rejectFalse (let_run20 calledExit afterExit))
        have source:growC19 G initial rows (k+1) current=(.exit current,r.2+e.2+selected.2+3) := by
          exact grow_none_equation20 G initial current rows k hr0 hx0 choice
        simp only [source]
        refine weaken_run20 (by simpa only [growBody20,growAfterReject20,growAfterExit20,growAfterFuel20,growAfterSelect20,env0,env1,env2,env3,r,e,selected] using run) ?_
        exact grow_case_price320 F (rejectFactor20 P n) (exitTime20 P n) (selectFactor20 P n) P.length (scalarCost .eq (k+1) 0) r.2 e.2 selected.2 0 R E S Q
      | some vc =>
        rcases vc with ⟨v,c⟩
        have test:BoundedRun P env3 (.isnil (.var 0)) (.nat 0) 2 :=
          ⟨_,Eval.isnil_pair (by simpa only [env3,choice,optionEnc20] using Eval.var (p:=P) (env:=env3) (i:=0) rfl),le_rfl⟩
        have descend:=grow_step_eval20 P code F childPaid frameCap G initial rows k
          (fun child hlen hrestr=>ih k (by omega) (by omega) child hlen hrestr) current hc restricted enough v c
        have descend':BoundedRun P env3 growDescBody20
            (treeVal20 (.step current v c (growC19 G initial rows k (shortChild19 G current v c).1).1
              (growC19 G initial rows k (longChild19 G current v c).1).1))
            (F*((shortChild19 G current v c).2+(longChild19 G current v c).2+
              (growC19 G initial rows k (shortChild19 G current v c).1).2+
              (growC19 G initial rows k (longChild19 G current v c).1).2+1)) := by
          simpa only [env3,env2,env1,env0,choice,hr0,hx0,boolVal,Bool.false_eq_true,ite_false] using descend
        have afterSelect:=false_run20 (yes:=.pair (.lit 1) (.var 5)) test descend'
        have afterFuel:=let_run20 calledSelect afterSelect
        have checked:=false_run20 (yes:=.pair (.lit 1) (.var 4)) fuelNonzero afterFuel
        have afterExit:=false_run20 (yes:=.pair (.lit 1) (.var 4)) exitFalse checked
        have run:=let_run20 calledReject (false_run20 (yes:=.pair (.lit 0) (.var 3)) rejectFalse (let_run20 calledExit afterExit))
        let d:=(shortChild19 G current v c).2+(longChild19 G current v c).2+
          (growC19 G initial rows k (shortChild19 G current v c).1).2+
          (growC19 G initial rows k (longChild19 G current v c).1).2
        have source:growC19 G initial rows (k+1) current=
            (.step current v c (growC19 G initial rows k (shortChild19 G current v c).1).1
              (growC19 G initial rows k (longChild19 G current v c).1).1,r.2+e.2+selected.2+d+6) := by
          exact grow_some_equation20 G initial current rows k hr0 hx0 v c choice
        simp only [source]
        refine weaken_run20 (by simpa only [growBody20,growAfterReject20,growAfterExit20,growAfterFuel20,growAfterSelect20,env0,env1,env2,env3,r,e,selected] using run) ?_
        exact grow_case_price420 F (rejectFactor20 P n) (exitTime20 P n) (selectFactor20 P n) P.length (scalarCost .eq (k+1) 0) r.2 e.2 selected.2 d R E S Q

theorem grow_eval20 {n : Nat} (P : Program) (code:GrowCode20 P) (G : EGraph n)
    (initial : State n) (hi:initial.length≤3*n) (he:G.edges.length≤n*n) (rows : List (Route n×Nat)) :
    ∀fuel:Nat,fuel≤n+1→∀current:State n,current.length≤3*n→Restricts (sem current) (sem initial)→
      BoundedRun P [edgesVal G,stateVal initial,stateVal current,rowsVal20 rows,.nat n,.nat fuel] growBody20
        (treeVal20 (growC19 G initial rows fuel current).1) (growFactor20 P n*(growC19 G initial rows fuel current).2) :=
  grow_factor_eval20 P code (growFactor20 P n)
    (by unfold growFactor20;omega) (by unfold growFactor20;omega) (by unfold growFactor20;omega)
    (by unfold growFactor20;omega) (by unfold growFactor20;omega) (by unfold growFactor20;omega) G initial hi he rows

end SmallDiameterColoring.D3C65.SamplingRAM20
