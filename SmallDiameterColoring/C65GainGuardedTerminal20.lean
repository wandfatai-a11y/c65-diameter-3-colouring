import SmallDiameterColoring.C65GainTerminalOutput20
import SmallDiameterColoring.B2Children15

namespace SmallDiameterColoring.D3C65.Gain.Physical20
open Exec SIM14 SIM14.SAT SIM14.Propagation SIM14.Catalog20 Physical19
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

theorem flat_reject_source20 {n : Nat} (s : Flat19 n) :
    Exec.reject s.domains=rejected (decode19 s) := by
  apply Bool.eq_iff_iff.mpr
  rw [Exec.reject_iff]
  simp only [rejected,decide_eq_true_eq,HasEmpty]
  constructor
  · rintro ⟨u,hu⟩
    refine ⟨u,Finset.eq_empty_iff_forall_not_mem.mpr ?_⟩
    intro c hc
    exact hu c ((decode_dom19 s u c).mp hc)
  · rintro ⟨u,hu⟩
    exact ⟨u,fun c hc => Finset.eq_empty_iff_forall_not_mem.mp hu c ((decode_dom19 s u c).mpr hc)⟩

def gainGuardedBody20 : Expr := .letE (.call 12 [.var 1,.var 0])
  (.ite (.var 0) .nil (.call 9615 [.var 1,.var 2,.var 3]))

def gainFinalExtra20 : Program := [(9616,gainGuardedBody20)]
def gainFinalProgram20 : Program := gainTerminalProgram20++gainFinalExtra20

def gainFinalCoefficient20 : Nat :=
  (gainFinalProgram20.length+1)*gainOutputCoefficient20+
    10000000000*(gainFinalProgram20.length+1)+3*gainFinalProgram20.length+100

theorem gain_guarded_terminal_execution20 {n : Nat} (s : Flat19 n)
    (hs : s.domains.length≤3*n) (ht : s.tables.length≤9*n*n)
    (bound : ∀x∈s.tables,x.1≤3*n+3 ∧ x.2≤3*n+3) :
    ∃ticks,Eval gainFinalProgram20 [.nat n,stateVal s.domains,pairsVal s.tables] gainGuardedBody20
      (match guardedOutput20 s with | none => .nil | some colors => .pair (listVal (colors.map colorVal15)) .nil) ticks ∧
      ticks≤gainFinalCoefficient20*(n+10)^26 := by
  let p:=gainFinalProgram20
  let env0:=[Value.nat n,stateVal s.domains,pairsVal s.tables]
  let env1:=boolVal (Exec.rejectC s.domains).1::env0
  obtain ⟨tr,rejectRun,rejectCost⟩:=reject_source_execution p rfl rfl rfl rfl rfl s.domains
  have sourceCost : (Exec.rejectC s.domains).2≤n*(9*n+14)+n+3 := by
    have old:=(Exec.rejectC_spec s.domains).2
    have paid:=Nat.mul_le_mul_left n (show 3*s.domains.length+14≤9*n+14 by omega)
    omega
  have rejectBound : tr≤10000000000*(p.length+1)*(n+10)^11 := by
    have paid:=rejectCost.trans (Nat.mul_le_mul_left (rejectFactor p n) sourceCost)
    have poly:=rejectionTime_polynomial15 p n
    have power : (n+5)^11≤(n+10)^11:=Nat.pow_le_pow_left (by omega) _
    exact (paid.trans poly).trans (Nat.mul_le_mul_left _ power)
  have rArgs : Evals p env0 [.var 1,.var 0] [stateVal s.domains,.nat n] 6 :=
    Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl) (Evals.nil _))
  have rCall:=Eval.call rArgs (show lookup p 12=some rejectBody from rfl) rejectRun
  have source : (Exec.rejectC s.domains).1=rejected (decode19 s) :=
    (Exec.rejectC_spec s.domains).1.trans (flat_reject_source20 s)
  have post : ∃t,Eval p env1 (.ite (.var 0) .nil (.call 9615 [.var 1,.var 2,.var 3]))
      (match guardedOutput20 s with | none => .nil | some colors => .pair (listVal (colors.map colorVal15)) .nil) t ∧
      t≤(p.length+1)*gainOutputCoefficient20*(n+10)^26+p.length+30 := by
    cases hr:rejected (decode19 s) with
    | true =>
      have test : Eval p env1 (.var 0) (.nat 1) 1 := by
        simpa only [env1,source,hr,boolVal] using Eval.var (p:=p) (env:=env1) (i:=0) rfl
      refine ⟨4,?_,by omega⟩
      simpa only [guardedOutput20,hr,Bool.true_eq_false,ite_false,Nat.size_one] using
        Eval.ite_pos (no:=.call 9615 [.var 1,.var 2,.var 3]) (by decide : (1:Nat)≠0) test (Eval.nil env1)
    | false =>
      obtain ⟨tm,mat,mCost⟩:=gain_materialized_terminal_execution20 s hs bound ht
      obtain ⟨tu,up,uCost⟩:=eval_append20 gainFinalExtra20 mat
      have test : Eval p env1 (.var 0) (.nat 0) 1 := by
        simpa only [env1,source,hr,boolVal] using Eval.var (p:=p) (env:=env1) (i:=0) rfl
      have args : Evals p env1 [.var 1,.var 2,.var 3] [.nat n,stateVal s.domains,pairsVal s.tables] 13 :=
        Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl) (Evals.nil _)))
      have called:=Eval.call args (show lookup p 9615=some gainMaterializedBody20 from rfl) up
      refine ⟨1+(13+tu+p.length+1)+1,?_,?_⟩
      · simpa only [guardedOutput20,hr,ite_true] using Eval.ite_zero (yes:=.nil) test called
      · have paid:=uCost.trans (Nat.mul_le_mul_left (p.length+1) mCost)
        dsimp only [p] at paid ⊢
        rw [←Nat.mul_assoc] at paid
        omega
  obtain ⟨tp,post,pCost⟩:=post
  refine ⟨(6+tr+p.length+1)+tp+1,Eval.letE rCall post,?_⟩
  have power : (n+10)^11≤(n+10)^26:=Nat.pow_le_pow_right (by omega) (by decide)
  have paid:=Nat.mul_le_mul_left (10000000000*(p.length+1)) power
  have one : 1≤(n+10)^26:=Nat.one_le_pow _ _ (by omega)
  have fixed : 3*p.length+100≤(3*p.length+100)*(n+10)^26:=Nat.le_mul_of_pos_right _ (by omega)
  have rejectedPaid:=rejectBound.trans paid
  have total : (6+tr+p.length+1)+tp+1≤
      ((p.length+1)*gainOutputCoefficient20)*(n+10)^26+
      (10000000000*(p.length+1))*(n+10)^26+
      (3*p.length+100)*(n+10)^26 := by omega
  apply total.trans
  unfold gainFinalCoefficient20
  dsimp only [p]
  simpa only [Nat.add_assoc] using (Eq.trans
    (Nat.add_mul ((gainFinalProgram20.length+1)*gainOutputCoefficient20+10000000000*(gainFinalProgram20.length+1))
      (3*gainFinalProgram20.length+100) ((n+10)^26))
    (congrArg (fun z => z+(3*gainFinalProgram20.length+100)*(n+10)^26)
      (Nat.add_mul ((gainFinalProgram20.length+1)*gainOutputCoefficient20)
        (10000000000*(gainFinalProgram20.length+1)) ((n+10)^26)))).symm.le

end SmallDiameterColoring.D3C65.Gain.Physical20
