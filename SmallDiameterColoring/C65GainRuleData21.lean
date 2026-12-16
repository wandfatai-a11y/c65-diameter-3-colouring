import SmallDiameterColoring.C65GainTargetSource21

namespace SmallDiameterColoring.D3C65.Gain.Physical21
open Exec D3 SIM14 SIM14.Propagation Physical19 Physical20 Phase18 Parameters18
set_option maxRecDepth 12000
set_option maxHeartbeats 2000000

def ruleVal21 {n : Nat} : Rule18 n → Value
  | .b1 v => listVal [.nat 0,.nat v.val]
  | .path v => listVal [.nat 1,.nat v.val]
  | .b4 x y h => listVal [.nat 2,.nat x.val,.nat y.val,tripleValue20 (tripleOf20 h)]

def ruleOptionVal21 {n : Nat} : Option (Rule18 n) → Value
  | none => .nil
  | some r => .pair (ruleVal21 r) .nil

def pathFind21 {n : Nat} (s : Flat19 n) (E : Nat) : Option (Fin n) :=
  (List.finRange n).find? (fun v => decide (Ternary s.domains v ∧ E≤(pathTargetsList21 s v).length))

def pathFindSource21 {n : Nat} (I : Instance n) (E : Nat) : Option (Fin n) :=
  (List.finRange n).find? (fun v => decide (I.dom v=Finset.univ ∧ E≤(pathTargets18 I v).card))

theorem path_find_source21 {n : Nat} (s : Flat19 n) (E : Nat) :
    pathFind21 s E=pathFindSource21 (decode19 s) E := by
  unfold pathFind21 pathFindSource21
  congr 1
  funext v
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq,path_targets_card21,gain_ternary_source20,encodedState_ternary]

def classRules21 (n : Nat) : List (Fin n×Fin n×Palette) :=
  (List.finRange n).flatMap (fun x => (List.finRange n).flatMap (fun y => palettes18.map (fun h => (x,y,h))))

def classFindSource21 {n : Nat} (I : Instance n) (E : Nat) : Option (Fin n×Fin n×Palette) :=
  (classRules21 n).find? (fun xyh => decide (I.dom xyh.1=Finset.univ ∧ I.dom xyh.2.1=Finset.univ ∧
    xyh.1≠xyh.2.1 ∧ E≤(classTargets I (preferred18 I) xyh.1 xyh.2.1 xyh.2.2).card))

def stagedRule21 {n : Nat} (I : Instance n) : Option (Rule18 n) :=
  ((findB1Gain18 I (delta18 (mu (encodedState I)))).map Rule18.b1).or
    (((pathFindSource21 I (longThreshold18 (mu (encodedState I)))).map Rule18.path).or
      ((classFindSource21 I (longThreshold18 (mu (encodedState I)))).map (fun xyh => Rule18.b4 xyh.1 xyh.2.1 xyh.2.2)))

theorem staged_rule_source21 {n : Nat} (I : Instance n) : stagedRule21 I=selectRule18 I := by
  have classMap : (classRules21 n).map (fun xyh => Rule18.b4 xyh.1 xyh.2.1 xyh.2.2)=
      (List.finRange n).flatMap (fun x => (List.finRange n).flatMap (fun y => palettes18.map (Rule18.b4 x y))) := by
    simp only [classRules21,List.map_flatMap,List.map_map,Function.comp_def]
  unfold stagedRule21 selectRule18 rules18 findB1Gain18 pathFindSource21 classFindSource21
  rw [List.find?_append,List.find?_append,←classMap]
  simp only [List.find?_map,Eligible18,Function.comp_def,Option.or_assoc]

end SmallDiameterColoring.D3C65.Gain.Physical21
