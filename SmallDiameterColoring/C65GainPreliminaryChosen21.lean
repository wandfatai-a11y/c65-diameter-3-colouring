import SmallDiameterColoring.C65GainPreliminaryDispatcherCatalog21

namespace SmallDiameterColoring.D3C65.Gain.Physical21
open Exec D3 Physical19 Physical20 Phase18 Control21 SIM14 SIM14.Propagation SIM14.Catalog20 SIM14.Family15
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000

def preliminaryBranchBudget21 (n : Nat) : Nat :=
  10^40*(n+10)^16+10^50*(n+10)^22+10^90*(b4Program21.length+1)*(n+10)^36
def preliminaryChosenBudget21 (n : Nat) : Nat :=
  (preliminaryDispatcherProgram21.length+1)*preliminaryBranchBudget21 n+preliminaryDispatcherProgram21.length+300

theorem preliminary_chosen_execution21 {n : Nat} (s : Flat19 n) (canonical:CanonicalFlat21 s) (r : Rule18 n) :
    ∃vs,BoundedRun preliminaryDispatcherProgram21
      (ruleOptionVal21 (some r)::[.nat n,stateVal s.domains,pairsVal s.tables]) preliminaryChosenBody21
      (listVal vs) (preliminaryChosenBudget21 n) ∧
      NativeCanonicalBranchesRep21 (nativePreliminary21 ⟨n,decode19 s⟩ r) vs := by
  let p:=preliminaryDispatcherProgram21
  cases r with
  | b1 v =>
      let env:=ruleOptionVal21 (some (Rule18.b1 v))::[Value.nat n,stateVal s.domains,pairsVal s.tables]
      obtain ⟨vs,⟨t,ev,paid⟩,rep⟩:=b1_preliminary_canonical_closed21 s canonical v
      obtain ⟨u,lifted,uCost⟩:=eval_transport20 dispatcher_preserves_preliminary21 ev
      have args:Evals p env [.var 1,.var 2,.var 3,preliminaryRuleVertex21]
          [.nat n,stateVal s.domains,pairsVal s.tables,.nat v.val] 18 :=
        Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl) (Evals.cons (Eval.fst (Eval.snd (Eval.fst (Eval.var rfl)))) (Evals.nil env))))
      have call:=Eval.call args (show lookup p 14002=some b1PreliminaryBody21 from rfl) lifted
      have tag:Eval p env preliminaryRuleTag21 (.nat 0) 3 :=Eval.fst (Eval.fst (Eval.var rfl))
      have full:=Eval.ite_zero (yes:=.ite (.bin .eq preliminaryRuleTag21 (.lit 1))
        (.call 14003 [.var 1,.var 2,.var 3,preliminaryRuleVertex21])
        (.call 15006 [.var 1,.var 2,.var 3,preliminaryRuleVertex21,preliminaryRuleY21,preliminaryRulePalette21])) tag call
      have full':Eval p env preliminaryChosenBody21 (listVal vs) _:=full
      have first:10^40*(n+10)^16≤preliminaryBranchBudget21 n :=by unfold preliminaryBranchBudget21;omega
      have upper:=uCost.trans ((Nat.mul_le_mul_left (p.length+1) paid).trans (Nat.mul_le_mul_left (p.length+1) first))
      refine ⟨vs,⟨_,full',?_⟩,rep⟩
      unfold preliminaryChosenBudget21;dsimp only [p] at *;omega
  | path v =>
      let env:=ruleOptionVal21 (some (Rule18.path v))::[Value.nat n,stateVal s.domains,pairsVal s.tables]
      obtain ⟨vs,⟨t,ev,paid⟩,rep⟩:=path_preliminary_canonical_closed21 s canonical v
      obtain ⟨u,lifted,uCost⟩:=eval_transport20 dispatcher_preserves_preliminary21 ev
      have args:Evals p env [.var 1,.var 2,.var 3,preliminaryRuleVertex21]
          [.nat n,stateVal s.domains,pairsVal s.tables,.nat v.val] 18 :=
        Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl) (Evals.cons (Eval.fst (Eval.snd (Eval.fst (Eval.var rfl)))) (Evals.nil env))))
      have call:=Eval.call args (show lookup p 14003=some pathPreliminaryBody21 from rfl) lifted
      have tag:Eval p env preliminaryRuleTag21 (.nat 1) 3 :=Eval.fst (Eval.fst (Eval.var rfl))
      have test:Eval p env (.bin .eq preliminaryRuleTag21 (.lit 1)) (.nat 1) 70 :=by
        simpa [scalarCost,evalOp] using Eval.bin .eq tag (Eval.lit env 1)
      have inner:=Eval.ite_pos (no:=.call 15006 [.var 1,.var 2,.var 3,preliminaryRuleVertex21,preliminaryRuleY21,preliminaryRulePalette21])
        (by decide : (1:Nat)≠0) test call
      have full:=Eval.ite_pos (no:=.call 14002 [.var 1,.var 2,.var 3,preliminaryRuleVertex21])
        (by decide : (1:Nat)≠0) tag inner
      have full':Eval p env preliminaryChosenBody21 (listVal vs) _:=full
      have second:10^50*(n+10)^22≤preliminaryBranchBudget21 n :=by unfold preliminaryBranchBudget21;omega
      have upper:=uCost.trans ((Nat.mul_le_mul_left (p.length+1) paid).trans (Nat.mul_le_mul_left (p.length+1) second))
      refine ⟨vs,⟨_,full',?_⟩,rep⟩
      unfold preliminaryChosenBudget21
      simp only [Nat.size_one]
      dsimp only [p] at *
      omega
  | b4 x y h =>
      let env:=ruleOptionVal21 (some (Rule18.b4 x y h))::[Value.nat n,stateVal s.domains,pairsVal s.tables]
      obtain ⟨vs,⟨t,ev,paid⟩,rep⟩:=b4_preliminary_canonical_execution21 s x y h canonical
      obtain ⟨u,lifted,uCost⟩:=eval_transport20 dispatcher_preserves_b4_21 ev
      have args:Evals p env [.var 1,.var 2,.var 3,preliminaryRuleVertex21,preliminaryRuleY21,preliminaryRulePalette21]
          [.nat n,stateVal s.domains,pairsVal s.tables,.nat x.val,.nat y.val,tripleValue20 (tripleOf20 h)] 31 := by
        exact Evals.cons (Eval.var rfl) <|
          Evals.cons (Eval.var rfl) <|
          Evals.cons (Eval.var rfl) <|
          Evals.cons (Eval.fst (Eval.snd (Eval.fst (Eval.var rfl)))) <|
          Evals.cons (Eval.fst (Eval.snd (Eval.snd (Eval.fst (Eval.var rfl))))) <|
          Evals.cons (Eval.fst (Eval.snd (Eval.snd (Eval.snd (Eval.fst (Eval.var rfl)))))) <|
          Evals.nil env
      have call:=Eval.call args (show lookup p 15006=some b4PreliminaryBody21 from rfl) lifted
      have tag:Eval p env preliminaryRuleTag21 (.nat 2) 3 :=Eval.fst (Eval.fst (Eval.var rfl))
      have size2:(2:Nat).size=2:=by change Nat.size (Nat.bit false 1)=2;rw [Nat.size_bit (by decide),Nat.size_one]
      have test:Eval p env (.bin .eq preliminaryRuleTag21 (.lit 1)) (.nat 0) 70 :=by
        simpa [scalarCost,evalOp,size2] using Eval.bin .eq tag (Eval.lit env 1)
      have inner:=Eval.ite_zero (yes:=.call 14003 [.var 1,.var 2,.var 3,preliminaryRuleVertex21]) test call
      have full:=Eval.ite_pos (no:=.call 14002 [.var 1,.var 2,.var 3,preliminaryRuleVertex21])
        (by decide : (2:Nat)≠0) tag inner
      have full':Eval p env preliminaryChosenBody21 (listVal vs) _:=full
      have bcost:=b4_preliminary_polynomial21 s canonical.1
      have third:10^90*(b4Program21.length+1)*(n+10)^36≤preliminaryBranchBudget21 n :=by unfold preliminaryBranchBudget21;omega
      have upper:=uCost.trans ((Nat.mul_le_mul_left (p.length+1) (paid.trans bcost)).trans (Nat.mul_le_mul_left (p.length+1) third))
      refine ⟨vs,⟨_,full',?_⟩,rep⟩
      unfold preliminaryChosenBudget21
      rw [size2]
      dsimp only [p] at *
      omega

end SmallDiameterColoring.D3C65.Gain.Physical21
