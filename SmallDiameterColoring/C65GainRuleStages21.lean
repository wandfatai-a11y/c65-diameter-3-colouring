import SmallDiameterColoring.C65GainClassRuleEnumeration21

namespace SmallDiameterColoring.D3C65.Gain.Physical21
open Exec D3 Physical19 Physical20 Phase18 SIM14 SIM14.Propagation SIM14.Catalog20 SIM14.Family15
set_option maxRecDepth 12000
set_option maxHeartbeats 2000000

def vertexRuleWrap21 (tag : Nat) : Expr := .pair (.pair (.lit tag) (.var 0)) .nil
def vertexRuleStage21 (finder next : Expr) (tag : Nat) : Expr :=
  .letE finder (.ite (.isnil (.var 0)) next (vertexRuleWrap21 tag))

theorem vertex_rule_stage_execution21 {n : Nat} (p : Program) (env : List Value)
    (finder next : Expr) (tag : Nat) (mk : Fin n→Rule18 n)
    (representation:∀v,ruleVal21 (mk v)=listVal [.nat tag,.nat v.val])
    (first : Option (Fin n)) (tail : Option (Rule18 n)) (A B : Nat)
    (findRun:BoundedRun p env finder (vertexOptionVal15 first) A)
    (nextRun:BoundedRun p (.nil::env) next (ruleOptionVal21 tail) B) :
    BoundedRun p env (vertexRuleStage21 finder next tag) (ruleOptionVal21 ((first.map mk).or tail))
      (A+B+tag.size+20) := by
  obtain ⟨tf,ef,hF⟩:=findRun
  obtain ⟨tn,en,hN⟩:=nextRun
  cases first with
  | none =>
      have condition:Eval p (.nil::env) (.isnil (.var 0)) (.nat 1) 2 := Eval.isnil_nil (Eval.var rfl)
      have branch:=Eval.ite_pos (no:=vertexRuleWrap21 tag) (by decide : (1:Nat)≠0) condition en
      refine ⟨tf+(2+tn+(1:Nat).size+1)+1,?_,?_⟩
      · simpa only [vertexRuleStage21,vertexOptionVal15,natOptionVal15,Option.map_none,Option.none_or]
          using Eval.letE ef branch
      · simp only [Nat.size_one];omega
  | some v =>
      let current:=(Value.pair (.nat v.val) .nil)::env
      have condition:Eval p current (.isnil (.var 0)) (.nat 0) 2 := Eval.isnil_pair (Eval.var rfl)
      have wrapped:Eval p current (vertexRuleWrap21 tag) (ruleOptionVal21 (some (mk v))) (tag.size+5) := by
        have raw:=Eval.pair (Eval.pair (Eval.lit (p:=p) current tag) (Eval.var (p:=p) (env:=current) (i:=0) rfl)) (Eval.nil current)
        simpa only [vertexRuleWrap21,ruleOptionVal21,representation,listVal,List.foldr_cons,List.foldr_nil,Nat.zero_add,Nat.add_zero,Nat.add_assoc]
          using raw
      have branch:=Eval.ite_zero (yes:=next) condition wrapped
      refine ⟨tf+(2+(tag.size+5)+1)+1,?_,by omega⟩
      simpa only [vertexRuleStage21,vertexOptionVal15,natOptionVal15,Option.map_some,Option.some_or,current]
        using Eval.letE ef branch

def classRuleOptionVal21 {n : Nat} : Option (Fin n×Fin n×Palette)→Value
  | none => .nil
  | some xyh => .pair (classRuleVal21 xyh) .nil
def classRuleWrap21 : Expr := .pair (.pair (.lit 2) (.fst (.var 0))) .nil
def classRuleStage21 (finder : Expr) : Expr := .letE finder (.ite (.isnil (.var 0)) .nil classRuleWrap21)

theorem class_rule_stage_execution21 {n : Nat} (p : Program) (env : List Value) (finder : Expr)
    (first : Option (Fin n×Fin n×Palette)) (A : Nat)
    (findRun:BoundedRun p env finder (classRuleOptionVal21 first) A) :
    BoundedRun p env (classRuleStage21 finder)
      (ruleOptionVal21 (first.map (fun xyh => Rule18.b4 xyh.1 xyh.2.1 xyh.2.2))) (A+30) := by
  obtain ⟨tf,ef,hF⟩:=findRun
  cases first with
  | none =>
      have condition:Eval p (.nil::env) (.isnil (.var 0)) (.nat 1) 2 := Eval.isnil_nil (Eval.var rfl)
      have branch:=Eval.ite_pos (no:=classRuleWrap21) (by decide : (1:Nat)≠0) condition (Eval.nil (.nil::env))
      refine ⟨tf+(2+1+(1:Nat).size+1)+1,?_,?_⟩
      · simpa only [classRuleStage21,classRuleOptionVal21,Option.map_none,ruleOptionVal21] using Eval.letE ef branch
      · simp only [Nat.size_one];omega
  | some xyh =>
      let current:=(Value.pair (classRuleVal21 xyh) .nil)::env
      have condition:Eval p current (.isnil (.var 0)) (.nat 0) 2 := Eval.isnil_pair (Eval.var rfl)
      have wrapped:Eval p current classRuleWrap21
          (ruleOptionVal21 (some (Rule18.b4 xyh.1 xyh.2.1 xyh.2.2))) ((2:Nat).size+6) := by
        have raw:=Eval.pair (Eval.pair (Eval.lit (p:=p) current 2) (Eval.fst (Eval.var (p:=p) (env:=current) (i:=0) rfl))) (Eval.nil current)
        simpa only [classRuleWrap21,ruleOptionVal21,ruleVal21,classRuleVal21,listVal,List.foldr_cons,List.foldr_nil,Nat.zero_add,Nat.add_zero,Nat.add_assoc]
          using raw
      have branch:=Eval.ite_zero (yes:=.nil) condition wrapped
      refine ⟨tf+(2+((2:Nat).size+6)+1)+1,?_,?_⟩
      · simpa only [classRuleStage21,classRuleOptionVal21,Option.map_some,current] using Eval.letE ef branch
      · have size2:(2:Nat).size≤2:=Nat.size_le.mpr (by decide)
        omega

end SmallDiameterColoring.D3C65.Gain.Physical21
