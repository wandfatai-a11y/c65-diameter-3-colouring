import SmallDiameterColoring.C65GainPreliminaryChosen21

namespace SmallDiameterColoring.D3C65.Gain.Physical21
open Exec D3 Physical19 Physical20 Phase18 Control21 SIM14 SIM14.Propagation SIM14.Catalog20 SIM14.Family15
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000

def preliminaryOptionVal21 : Option (List Value)→Value
  | none => .nil
  | some vs => .pair (listVal vs) .nil

def PreliminaryDispatchRep21 {n : Nat} (s : Flat19 n) (out : Option (List Value)) : Prop :=
  match selectRule18 (decode19 s),out with
  | none,none => True
  | some r,some vs => NativeCanonicalBranchesRep21 (nativePreliminary21 ⟨n,decode19 s⟩ r) vs
  | _,_ => False

def preliminaryDispatcherFee21 {n : Nat} (s : Flat19 n) : Nat :=
  (preliminaryDispatcherProgram21.length+1)*computedRuleFee21 s+
    preliminaryChosenBudget21 n+preliminaryDispatcherProgram21.length+200

theorem preliminary_dispatcher_execution21 {n : Nat} (s : Flat19 n) (canonical:CanonicalFlat21 s) :
    ∃out,BoundedRun preliminaryDispatcherProgram21 [.nat n,stateVal s.domains,pairsVal s.tables]
      preliminaryDispatcherBody21 (preliminaryOptionVal21 out) (preliminaryDispatcherFee21 s) ∧
      PreliminaryDispatchRep21 s out := by
  let p:=preliminaryDispatcherProgram21
  let env:=[Value.nat n,stateVal s.domains,pairsVal s.tables]
  obtain ⟨t,ev,paid⟩:=computed_rule_execution21 s canonical.1 canonical.2.1 canonical.2.2
  obtain ⟨u,lifted,uCost⟩:=eval_transport20 dispatcher_preserves_computed21 ev
  have args:Evals p env [.var 0,.var 1,.var 2] [.nat n,stateVal s.domains,pairsVal s.tables] 10 :=
    Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl) (Evals.nil env)))
  have call:=Eval.call args (show lookup p 11051=some computedRuleBody21 from rfl) lifted
  have upper:=uCost.trans (Nat.mul_le_mul_left (p.length+1) paid)
  cases selected:selectRule18 (decode19 s) with
  | none =>
      rw [selected] at call
      have condition:Eval p (.nil::env) (.isnil (.var 0)) (.nat 1) 2 :=Eval.isnil_nil (Eval.var rfl)
      have rest:=Eval.ite_pos (no:=.letE preliminaryChosenBody21 (.pair (.var 0) .nil))
        (by decide : (1:Nat)≠0) condition (Eval.nil (.nil::env))
      have run':Eval p env preliminaryDispatcherBody21 (preliminaryOptionVal21 none) _:=Eval.letE call rest
      refine ⟨none,⟨_,run',?_⟩,?_⟩
      · unfold preliminaryDispatcherFee21
        simp only [Nat.size_one]
        dsimp only [p] at *
        omega
      · simp only [PreliminaryDispatchRep21,selected]
  | some r =>
      rw [selected] at call
      obtain ⟨vs,⟨tc,chosen,cCost⟩,rep⟩:=preliminary_chosen_execution21 s canonical r
      let env1:=ruleOptionVal21 (some r)::env
      have condition:Eval p env1 (.isnil (.var 0)) (.nat 0) 2 :=Eval.isnil_pair (Eval.var rfl)
      have wrap:Eval p (listVal vs::env1) (.pair (.var 0) .nil) (preliminaryOptionVal21 (some vs)) 3 :=
        Eval.pair (Eval.var rfl) (Eval.nil _)
      have continuation:=Eval.letE chosen wrap
      have rest:=Eval.ite_zero (yes:=.nil) condition continuation
      have run':Eval p env preliminaryDispatcherBody21 (preliminaryOptionVal21 (some vs)) _:=Eval.letE call rest
      refine ⟨some vs,⟨_,run',?_⟩,?_⟩
      · unfold preliminaryDispatcherFee21
        dsimp only [p] at *
        omega
      · simpa only [PreliminaryDispatchRep21,selected] using rep

theorem preliminary_dispatch_none21 {n : Nat} (s : Flat19 n) (out : Option (List Value))
    (rep:PreliminaryDispatchRep21 s out) : out=none ↔ selectRule18 (decode19 s)=none := by
  cases hs:selectRule18 (decode19 s) <;> cases out <;> simp_all [PreliminaryDispatchRep21]

theorem preliminary_dispatch_some21 {n : Nat} (s : Flat19 n) (out : Option (List Value))
    (rep:PreliminaryDispatchRep21 s out) (r : Rule18 n) (selected:selectRule18 (decode19 s)=some r) :
    ∃vs,out=some vs ∧ NativeCanonicalBranchesRep21 (nativePreliminary21 ⟨n,decode19 s⟩ r) vs := by
  cases out with
  | none => simp only [PreliminaryDispatchRep21,selected] at rep
  | some vs => exact ⟨vs,rfl,by simpa only [PreliminaryDispatchRep21,selected] using rep⟩

end SmallDiameterColoring.D3C65.Gain.Physical21
