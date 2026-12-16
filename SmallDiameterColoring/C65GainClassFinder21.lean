import SmallDiameterColoring.C65GainClassEligible21
import SmallDiameterColoring.C65GainClassRuleCosts21
import SmallDiameterColoring.C65GainRuleStages21
import SmallDiameterColoring.C65OrdinaryB3Scan20

namespace SmallDiameterColoring.D3C65.Gain.Physical21
open Exec D3 Physical19 Physical20 Phase18 SIM14 SIM14.Propagation SIM14.Catalog20 SIM14.Family15 Ordinary20
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000

def classEligibleContext21 {n : Nat} (s : Flat19 n) (E : Nat) : Value :=
  listVal [.nat n,stateVal s.domains,pairsVal s.tables,.nat E]
def classEligibleAdapter21 : Expr := .call 11044 [contextField 0,contextField 1,contextField 2,
  .fst (.var 0),.fst (.snd (.var 0)),.fst (.snd (.snd (.var 0))),contextField 3]
def classEligibleFilter21 : Expr := filterLoopBody 11045 11047
def classFirstBody21 : Expr := .ite (.isnil (.var 0)) .nil (.pair (.fst (.var 0)) .nil)
def classFindBody21 : Expr := .letE (.call 11042 [.var 0])
  (.letE (.call 11045 [.var 0,exprList [.var 1,.var 2,.var 3,.var 4]]) classFirstBody21)
def classFindEntries21 : Program := [(11045,classEligibleFilter21),(11046,classFindBody21),(11047,classEligibleAdapter21)]
def classFindProgram21 : Program := classEligibleProgram21++classRuleEntries21++classFindEntries21

def classRuleEligible21 {n : Nat} (s : Flat19 n) (E : Nat) (xyh : Fin n×Fin n×Palette) : Bool :=
  decide (Ternary s.domains xyh.1 ∧ Ternary s.domains xyh.2.1 ∧ xyh.1≠xyh.2.1 ∧
    E≤(classTargets (decode19 s) (preferred18 (decode19 s)) xyh.1 xyh.2.1 xyh.2.2).card)
def classFind21 {n : Nat} (s : Flat19 n) (E : Nat) : Option (Fin n×Fin n×Palette) :=
  (classRules21 n).find? (classRuleEligible21 s E)

theorem class_find_source21 {n : Nat} (s : Flat19 n) (E : Nat) :
    classFind21 s E=classFindSource21 (decode19 s) E := by
  unfold classFind21 classFindSource21
  congr 1
  funext xyh
  apply Bool.eq_iff_iff.mpr
  simp only [classRuleEligible21,decide_eq_true_eq,gain_ternary_source20,encodedState_ternary]

def classAdapterFee21 {n : Nat} (s : Flat19 n) (E : Nat) : Nat :=
  (classFindProgram21.length+1)*classEligibleFee21 s E+classFindProgram21.length+40

theorem class_eligible_adapter_execution21 {n : Nat} (s : Flat19 n) (hl:s.domains.length≤3*n)
    (bound:∀z∈s.tables,z.1≤3*n+3 ∧ z.2≤3*n+3) (E : Nat) (xyh : Fin n×Fin n×Palette) :
    BoundedRun classFindProgram21 [classRuleVal21 xyh,classEligibleContext21 s E] classEligibleAdapter21
      (boolVal (classRuleEligible21 s E xyh)) (classAdapterFee21 s E) := by
  let p:=classFindProgram21;let env:=[classRuleVal21 xyh,classEligibleContext21 s E]
  obtain ⟨t,ev,paid⟩:=class_eligible_execution21 s hl bound xyh.1 xyh.2.1 xyh.2.2 E
  obtain ⟨tu,lifted,uCost⟩:=eval_append20 (classRuleEntries21++classFindEntries21) ev
  have eq:classEligibleProgram21++(classRuleEntries21++classFindEntries21)=p := by
    simp only [p,classFindProgram21,List.append_assoc]
  rw [eq] at lifted uCost
  have args:Evals p env [contextField 0,contextField 1,contextField 2,
      .fst (.var 0),.fst (.snd (.var 0)),.fst (.snd (.snd (.var 0))),contextField 3]
      [.nat n,stateVal s.domains,pairsVal s.tables,.nat xyh.1.val,.nat xyh.2.1.val,tripleValue20 (tripleOf20 xyh.2.2),.nat E] 35 :=
    Evals.cons (Eval.fst (Eval.var rfl)) (Evals.cons (Eval.fst (Eval.snd (Eval.var rfl)))
      (Evals.cons (Eval.fst (Eval.snd (Eval.snd (Eval.var rfl))))
        (Evals.cons (Eval.fst (Eval.var rfl)) (Evals.cons (Eval.fst (Eval.snd (Eval.var rfl)))
          (Evals.cons (Eval.fst (Eval.snd (Eval.snd (Eval.var rfl))))
            (Evals.cons (Eval.fst (Eval.snd (Eval.snd (Eval.snd (Eval.var rfl))))) (Evals.nil env)))))))
  have call:=Eval.call args (show lookup p 11044=some classEligibleBody21 from rfl) lifted
  have total:=uCost.trans (Nat.mul_le_mul_left (p.length+1) paid)
  refine ⟨35+tu+p.length+1,call,?_⟩
  unfold classAdapterFee21
  dsimp only [p] at *
  omega

def classFilterFee21 {n : Nat} (s : Flat19 n) (E k : Nat) : Nat :=
  loopFactor classFindProgram21 (classAdapterFee21 s E)*(5*k+1)

theorem class_filter_execution21 {n : Nat} (s : Flat19 n) (hl:s.domains.length≤3*n)
    (bound:∀z∈s.tables,z.1≤3*n+3 ∧ z.2≤3*n+3) (E : Nat) (xs : List (Fin n×Fin n×Palette)) :
    BoundedRun classFindProgram21 [listVal (xs.map classRuleVal21),classEligibleContext21 s E] classEligibleFilter21
      (listVal ((xs.filter (classRuleEligible21 s E)).map classRuleVal21)) (classFilterFee21 s E xs.length) := by
  let p:=classFindProgram21;let f:=fun xyh : Fin n×Fin n×Palette => (classRuleEligible21 s E xyh,1)
  obtain ⟨t,ev,paid⟩:=filter_loop_execution p 11045 11047 classEligibleAdapter21 rfl rfl
    classRuleVal21 f xs (classEligibleContext21 s E) (classAdapterFee21 s E)
    (fun xyh _ => by simpa only [f,Nat.mul_one] using class_eligible_adapter_execution21 s hl bound E xyh)
  have count:=Costed.filterM_bound f xs 1 (by intro xyh hxyh;rfl)
  refine ⟨t,?_,?_⟩
  · simpa only [classEligibleFilter21,Costed.filterM_value,f] using ev
  · exact paid.trans (Nat.mul_le_mul_left _ (by omega : (Costed.filterM f xs).2≤5*xs.length+1))

theorem class_first_execution21 {n : Nat} (p : Program) (xs : List (Fin n×Fin n×Palette)) (rest : List Value) :
    BoundedRun p (listVal (xs.map classRuleVal21)::rest) classFirstBody21 (classRuleOptionVal21 xs.head?) 10 := by
  cases xs with
  | nil =>
      have cond:Eval p (.nil::rest) (.isnil (.var 0)) (.nat 1) 2 := Eval.isnil_nil (Eval.var rfl)
      refine ⟨5,?_,by omega⟩
      simpa only [classFirstBody21,List.map_nil,listVal,List.foldr_nil,List.head?_nil,classRuleOptionVal21,Nat.size_one]
        using Eval.ite_pos (no:=.pair (.fst (.var 0)) .nil) (by decide : (1:Nat)≠0) cond (Eval.nil (.nil::rest))
  | cons x xs =>
      let env:=listVal ((x::xs).map classRuleVal21)::rest
      have cond:Eval p env (.isnil (.var 0)) (.nat 0) 2 := Eval.isnil_pair (Eval.var rfl)
      have pair:Eval p env (.pair (.fst (.var 0)) .nil) (.pair (classRuleVal21 x) .nil) 4 :=
        Eval.pair (Eval.fst (Eval.var rfl)) (Eval.nil env)
      refine ⟨7,?_,by omega⟩
      simpa only [classFirstBody21,List.head?_cons,classRuleOptionVal21] using Eval.ite_zero (yes:=.nil) cond pair

def classFindFee21 {n : Nat} (s : Flat19 n) (E : Nat) : Nat :=
  classRulesFee21 classFindProgram21 n+classFilterFee21 s E (6*n*n)+2*classFindProgram21.length+100

theorem class_find_execution21 {n : Nat} (s : Flat19 n) (hl:s.domains.length≤3*n)
    (bound:∀z∈s.tables,z.1≤3*n+3 ∧ z.2≤3*n+3) (E : Nat) :
    BoundedRun classFindProgram21 [.nat n,stateVal s.domains,pairsVal s.tables,.nat E] classFindBody21
      (classRuleOptionVal21 (classFindSource21 (decode19 s) E)) (classFindFee21 s E) := by
  let p:=classFindProgram21;let env:=[Value.nat n,stateVal s.domains,pairsVal s.tables,.nat E]
  let xs:=classRules21 n;let found:=xs.filter (classRuleEligible21 s E)
  let env1:=listVal (xs.map classRuleVal21)::env
  obtain ⟨tr,er,rCost⟩:=class_rules_execution21 (n:=n) p rfl rfl rfl rfl rfl rfl rfl rfl rfl
  have ra:Evals p env [.var 0] [.nat n] 3 := Evals.cons (Eval.var rfl) (Evals.nil env)
  have rc:=Eval.call ra (show lookup p 11042=some classRulesBody21 from rfl) er
  obtain ⟨tf,ef,fCost⟩:=class_filter_execution21 s hl bound E xs
  have fa:Evals p env1 [.var 0,exprList [.var 1,.var 2,.var 3,.var 4]]
      [listVal (xs.map classRuleVal21),classEligibleContext21 s E] 23 :=
    Evals.cons (Eval.var rfl) (Evals.cons (Eval.pair (Eval.var rfl) (Eval.pair (Eval.var rfl)
      (Eval.pair (Eval.var rfl) (Eval.pair (Eval.var rfl) (Eval.nil env1))))) (Evals.nil env1))
  have fc:=Eval.call fa (show lookup p 11045=some classEligibleFilter21 from rfl) ef
  obtain ⟨tt,et,tCost⟩:=class_first_execution21 p found env1
  have source:found.head?=classFindSource21 (decode19 s) E := by
    rw [←class_find_source21]
    exact List.head?_filter
  refine ⟨(3+tr+p.length+1)+(23+tf+p.length+1)+tt+2,?_,?_⟩
  · simpa only [classFindBody21,source,Nat.add_assoc] using Eval.letE rc (Eval.letE fc et)
  · have len:xs.length=6*n*n:=class_rules_length21 n
    rw [len] at fCost
    unfold classFindFee21
    dsimp only [p] at *
    omega

end SmallDiameterColoring.D3C65.Gain.Physical21
