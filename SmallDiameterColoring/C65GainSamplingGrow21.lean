import SmallDiameterColoring.C65GainSamplingGrowStep21

namespace SmallDiameterColoring.D3C65.Gain.SamplingRAM21
open Exec D3 SIM14 SIM14.Propagation SIM14.Arithmetic SIM14.Family15 SIM14.Catalog20
open SamplingCost19 SamplingRAM20 Physical19 Physical20
open SmallDiameterColoring.C65.Geometry17
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000

/-- Full operational recursion with additive cost observer. No polynomial factor
is multiplied at each recursive level. The observer is not supplied to the code. -/
theorem grow_gain_execution21 {n : Nat} (P : Program) (code : GrowGainCode21 P)
    (initial : Flat19 n) (hi : initial.domains.length≤3*n)
    (ht : initial.tables.length≤9*n*n) (hb : ∀z∈initial.tables,z.1≤3*n+3 ∧ z.2≤3*n+3)
    (rows : List (Route n×Nat)) :
    ∀fuel : Nat,fuel≤n+1→∀current : State n,current.length≤3*n→Restricts (sem current) (sem initial.domains)→
      BoundedRun P [pairsVal initial.tables,stateVal initial.domains,stateVal current,rowsVal20 rows,.nat n,.nat fuel]
        growGainBody21 (treeVal20 (growGain21 initial rows fuel current)) (growGainPrice21 P initial rows fuel current) := by
  intro fuel
  induction fuel using Nat.strong_induction_on with
  | h fuel ih =>
    intro hf current hc restricted
    let r:=reject19 current
    let e:=exit19 initial.domains current
    let J:=phaseFlat21 initial current
    let selected:=selectGainRows21 initial.domains J rows
    let env0:=[pairsVal initial.tables,stateVal initial.domains,stateVal current,rowsVal20 rows,Value.nat n,Value.nat fuel]
    let env1:=boolVal r.1::env0
    let env2:=boolVal e.1::env1
    let env3:=optionEnc20 pivotColorVal20 selected::env2
    have fee : scalarCost .eq fuel 0≤scalarCeiling (n+3) := by
      apply scalarCost_bound <;> (try simp only [evalOp]) <;> (try split) <;> omega
    have rejectRun:=reject_eval20 P code.select.sampling.h0 code.h10 code.h11 code.select.sampling.h100 code.select.sampling.h101 current hc
    have ar : Evals P env0 [.var 2,.var 4] [stateVal current,.nat n] 11 :=
      Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl) (Evals.nil _))
    have calledReject:=call_run20 ar code.h12 rejectRun
    by_cases hr : r.1=true
    · have cond : BoundedRun P env1 (.var 0) (.nat 1) 1 :=
        ⟨_,by simpa only [env1,hr,boolVal,ite_true] using Eval.var (p:=P) (env:=env1) (i:=0) rfl,le_rfl⟩
      have leaf : BoundedRun P env1 (.pair (.lit 0) (.var 3)) (treeVal20 (.rejected current)) 6 := by
        refine ⟨6,?_,le_rfl⟩
        simpa only [Nat.size_zero,Nat.reduceAdd] using Eval.pair (Eval.lit (p:=P) env1 0) (Eval.var (p:=P) (env:=env1) (i:=3) rfl)
      have run:=let_run20 calledReject (true_run20 (no:=.letE (.call 9480 [.var 2,.var 3,.var 5]) growGainAfterExit21) cond leaf)
      have source : growGain21 initial rows fuel current=.rejected current := by rw [growGain21.eq_def];simp only [r] at hr;simp only [hr,ite_true]
      have price : growGainPrice21 P initial rows fuel current=growGainLocalPrice21 P initial rows current := by
        rw [growGainPrice21.eq_def];simp only [r] at hr;simp only [hr,ite_true]
      rw [source,price]
      refine weaken_run20 (by simpa only [growGainBody21,growGainAfterReject21,env0,env1,r] using run) ?_
      unfold growGainLocalPrice21
      omega
    have hr0 : r.1=false:=Bool.eq_false_iff.mpr hr
    have rejectFalse : BoundedRun P env1 (.var 0) (.nat 0) 1 :=
      ⟨_,by simpa only [env1,hr0,boolVal,Bool.false_eq_true,ite_false] using Eval.var (p:=P) (env:=env1) (i:=0) rfl,le_rfl⟩
    have exitRun:=exit_eval20 P code.select.sampling.h0 code.h14 code.h15 code.select.sampling.h100 code.select.sampling.h101
      initial.domains current hi hc restricted
    have ae : Evals P env1 [.var 2,.var 3,.var 5] [stateVal initial.domains,stateVal current,.nat n] 17 :=
      Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl) (Evals.nil _)))
    have calledExit:=call_run20 ae code.h9480 exitRun
    by_cases hx : e.1=true
    · have cond : BoundedRun P env2 (.var 0) (.nat 1) 1 :=
        ⟨_,by simpa only [env2,hx,boolVal,ite_true] using Eval.var (p:=P) (env:=env2) (i:=0) rfl,le_rfl⟩
      have leaf : BoundedRun P env2 (.pair (.lit 1) (.var 4)) (treeVal20 (.exit current)) 8 := by
        refine ⟨8,?_,le_rfl⟩
        simpa only [Nat.size_one,Nat.reduceAdd] using Eval.pair (Eval.lit (p:=P) env2 1) (Eval.var (p:=P) (env:=env2) (i:=4) rfl)
      have after:=true_run20 (no:=.ite (.bin .eq (.var 7) (.lit 0)) (.pair (.lit 1) (.var 4)) growGainAfterFuel21) cond leaf
      have run:=let_run20 calledReject (false_run20 (yes:=.pair (.lit 0) (.var 3)) rejectFalse (let_run20 calledExit after))
      have source : growGain21 initial rows fuel current=.exit current := by
        rw [growGain21.eq_def];simp only [r] at hr0;simp only [e] at hx;simp only [hr0,hx,Bool.false_eq_true,ite_false,ite_true]
      have price : growGainPrice21 P initial rows fuel current=growGainLocalPrice21 P initial rows current := by
        rw [growGainPrice21.eq_def];simp only [r] at hr0;simp only [e] at hx;simp only [hr0,hx,Bool.false_eq_true,ite_false,ite_true]
      rw [source,price]
      refine weaken_run20 (by simpa only [growGainBody21,growGainAfterReject21,growGainAfterExit21,env0,env1,env2,r,e] using run) ?_
      unfold growGainLocalPrice21
      omega
    have hx0 : e.1=false:=Bool.eq_false_iff.mpr hx
    have exitFalse : BoundedRun P env2 (.var 0) (.nat 0) 1 :=
      ⟨_,by simpa only [env2,hx0,boolVal,Bool.false_eq_true,ite_false] using Eval.var (p:=P) (env:=env2) (i:=0) rfl,le_rfl⟩
    have fuelTest : Eval P env2 (.bin .eq (.var 7) (.lit 0)) (.nat (evalOp .eq fuel 0)) (9+scalarCost .eq fuel 0) := by
      simpa only [Nat.size_zero,Nat.reduceAdd] using Eval.bin .eq (Eval.var (p:=P) (env:=env2) (i:=7) rfl) (Eval.lit _ 0)
    cases fuel with
    | zero =>
      have zeroTest : BoundedRun P env2 (.bin .eq (.var 7) (.lit 0)) (.nat 1) (9+scalarCost .eq 0 0) :=
        ⟨_,by simpa only [evalOp,ite_true] using fuelTest,le_rfl⟩
      have leaf : BoundedRun P env2 (.pair (.lit 1) (.var 4)) (treeVal20 (.exit current)) 8 := by
        refine ⟨8,?_,le_rfl⟩
        simpa only [Nat.size_one,Nat.reduceAdd] using Eval.pair (Eval.lit (p:=P) env2 1) (Eval.var (p:=P) (env:=env2) (i:=4) rfl)
      have after:=false_run20 (yes:=.pair (.lit 1) (.var 4)) exitFalse (true_run20 (no:=growGainAfterFuel21) zeroTest leaf)
      have run:=let_run20 calledReject (false_run20 (yes:=.pair (.lit 0) (.var 3)) rejectFalse (let_run20 calledExit after))
      have source : growGain21 initial rows 0 current=.exit current := by
        rw [growGain21.eq_def];simp only [r] at hr0;simp only [e] at hx0;simp only [hr0,hx0,Bool.false_eq_true,ite_false]
      have price : growGainPrice21 P initial rows 0 current=growGainLocalPrice21 P initial rows current := by
        rw [growGainPrice21.eq_def];simp only [r] at hr0;simp only [e] at hx0;simp only [hr0,hx0,Bool.false_eq_true,ite_false]
      rw [source,price]
      refine weaken_run20 (by simpa only [growGainBody21,growGainAfterReject21,growGainAfterExit21,env0,env1,env2,r,e] using run) ?_
      unfold growGainLocalPrice21
      omega
    | succ k =>
      have nonzero : BoundedRun P env2 (.bin .eq (.var 7) (.lit 0)) (.nat 0) (9+scalarCost .eq (k+1) 0) :=
        ⟨_,by simpa only [evalOp,Nat.succ_ne_zero,ite_false] using fuelTest,le_rfl⟩
      have selectedRun:=select_gain_rows_execution21 P code.select initial.domains J rows hc ht hb
      have aSelect : Evals P env2 [.var 6,.var 3,.var 4,.var 2,.var 5]
          [.nat n,stateVal initial.domains,stateVal current,pairsVal initial.tables,rowsVal20 rows] 31 :=
        Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl)
          (Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl) (Evals.nil _)))))
      have calledSelect:=call_run20 aSelect code.h12000 selectedRun
      cases choice : selected with
      | none =>
        have test : BoundedRun P env3 (.isnil (.var 0)) (.nat 1) 2 :=
          ⟨_,Eval.isnil_nil (by simpa only [env3,choice,optionEnc20] using Eval.var (p:=P) (env:=env3) (i:=0) rfl),le_rfl⟩
        have leaf : BoundedRun P env3 (.pair (.lit 1) (.var 5)) (treeVal20 (.exit current)) 9 := by
          refine ⟨9,?_,le_rfl⟩
          simpa only [Nat.size_one,Nat.reduceAdd] using Eval.pair (Eval.lit (p:=P) env3 1) (Eval.var (p:=P) (env:=env3) (i:=5) rfl)
        have after:=false_run20 (yes:=.pair (.lit 1) (.var 4)) exitFalse
          (false_run20 (yes:=.pair (.lit 1) (.var 4)) nonzero
            (let_run20 calledSelect (true_run20 (no:=growGainDescBody21) test leaf)))
        have run:=let_run20 calledReject (false_run20 (yes:=.pair (.lit 0) (.var 3)) rejectFalse (let_run20 calledExit after))
        have source : growGain21 initial rows (k+1) current=.exit current := by
          rw [growGain21.eq_def];simp only [r] at hr0;simp only [e] at hx0;simp only [hr0,hx0,Bool.false_eq_true,ite_false];exact congrArg (fun x => match x with | none => Controller18.PhaseTree18.exit current | some (v,c) => .step current v c (growGain21 initial rows k (shortChildC19 J v c).1.domains) (growGain21 initial rows k (childC19 J v c).1.domains)) choice
        have price : growGainPrice21 P initial rows (k+1) current=growGainLocalPrice21 P initial rows current := by
          rw [growGainPrice21.eq_def];simp only [r] at hr0;simp only [e] at hx0;simp only [hr0,hx0,Bool.false_eq_true,ite_false];change (match selected with | none => _ | some (v,c) => _)=_;rw [choice]
        rw [source,price]
        refine weaken_run20 (by simpa only [growGainBody21,growGainAfterReject21,growGainAfterExit21,growGainAfterFuel21,growGainAfterSelect21,env0,env1,env2,env3,r,e,J,selected] using run) ?_
        unfold growGainLocalPrice21
        omega
      | some vc =>
        rcases vc with ⟨v,c⟩
        have test : BoundedRun P env3 (.isnil (.var 0)) (.nat 0) 2 :=
          ⟨_,Eval.isnil_pair (by simpa only [env3,choice,optionEnc20] using Eval.var (p:=P) (env:=env3) (i:=0) rfl),le_rfl⟩
        have descend:=grow_gain_step_execution21 P code initial rows k
          (fun child hlen hrestr=>ih k (by omega) (by omega) child hlen hrestr) current hc restricted ht hb hf v c
        have descend' : BoundedRun P env3 growGainDescBody21
            (treeVal20 (.step current v c (growGain21 initial rows k (shortChildC19 J v c).1.domains)
              (growGain21 initial rows k (childC19 J v c).1.domains))) (growGainDescPrice21 P initial rows k current v c) := by
          simpa only [env3,env2,env1,env0,choice,hr0,hx0,boolVal,Bool.false_eq_true,ite_false,J] using descend
        have after:=false_run20 (yes:=.pair (.lit 1) (.var 4)) exitFalse
          (false_run20 (yes:=.pair (.lit 1) (.var 4)) nonzero
            (let_run20 calledSelect (false_run20 (yes:=.pair (.lit 1) (.var 5)) test descend')))
        have run:=let_run20 calledReject (false_run20 (yes:=.pair (.lit 0) (.var 3)) rejectFalse (let_run20 calledExit after))
        have source : growGain21 initial rows (k+1) current=
            .step current v c (growGain21 initial rows k (shortChildC19 J v c).1.domains) (growGain21 initial rows k (childC19 J v c).1.domains) := by
          rw [growGain21.eq_def];simp only [r] at hr0;simp only [e] at hx0;simp only [hr0,hx0,Bool.false_eq_true,ite_false];change (match selected with | none => _ | some (v,c) => _)=_;rw [choice]
        have price : growGainPrice21 P initial rows (k+1) current=
            growGainLocalPrice21 P initial rows current+growGainPrice21 P initial rows k (shortChildC19 J v c).1.domains+
              growGainPrice21 P initial rows k (childC19 J v c).1.domains := by
          rw [growGainPrice21.eq_def];simp only [r] at hr0;simp only [e] at hx0;simp only [hr0,hx0,Bool.false_eq_true,ite_false];change (match selected with | none => _ | some (v,c) => _)=_;rw [choice]
        rw [source,price]
        refine weaken_run20 (by simpa only [growGainBody21,growGainAfterReject21,growGainAfterExit21,growGainAfterFuel21,growGainAfterSelect21,env0,env1,env2,env3,r,e,J,selected] using run) ?_
        unfold growGainLocalPrice21 growGainDescPrice21
        nlinarith only [fee]

theorem grow_gain_closed_execution21 {n : Nat} (initial : Flat19 n) (hi : initial.domains.length≤3*n)
    (ht : initial.tables.length≤9*n*n) (hb : ∀z∈initial.tables,z.1≤3*n+3 ∧ z.2≤3*n+3)
    (rows : List (Route n×Nat)) (fuel : Nat) (hf : fuel≤n+1) (current : State n)
    (hc : current.length≤3*n) (restricted : Restricts (sem current) (sem initial.domains)) :
    BoundedRun growGainProgram21 [pairsVal initial.tables,stateVal initial.domains,stateVal current,rowsVal20 rows,.nat n,.nat fuel]
      growGainBody21 (treeVal20 (growGain21 initial rows fuel current)) (growGainPrice21 growGainProgram21 initial rows fuel current) :=
  grow_gain_execution21 growGainProgram21 grow_gain_code21 initial hi ht hb rows fuel hf current hc restricted

end SmallDiameterColoring.D3C65.Gain.SamplingRAM21
