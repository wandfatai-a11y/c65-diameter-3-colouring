import SmallDiameterColoring.C65GainRuleData21
import SmallDiameterColoring.C65GeometryPairs20

namespace SmallDiameterColoring.D3C65.Gain.Physical21
open Exec D3 Physical19 Physical20 Phase18 SIM14 SIM14.Propagation SIM14.Catalog20 SIM14.Family15
open GeometryRAM20 SamplingCost19 SmallDiameterColoring.C65.Geometry17
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000

def classRuleVal21 {n : Nat} (xyh : Fin n×Fin n×Palette) : Value :=
  listVal [.nat xyh.1.val,.nat xyh.2.1.val,tripleValue20 (tripleOf20 xyh.2.2)]

def classRuleRowExpr21 : List Triple20 → Expr
  | [] => .nil
  | t::ts => .pair (.pair (.fst (.var 0)) (.pair (.snd (.var 0)) (.pair (tripleExpr20 t) .nil))) (classRuleRowExpr21 ts)
def classRuleRowBody21 : Expr := classRuleRowExpr21 triples20
def classRuleFlatBody21 : Expr := flatLoopBody 11041 11040
def classRulesBody21 : Expr := .letE (.call 9806 [.var 0]) (.call 11041 [.var 0,.nil])
def classRuleEntries21 : Program := [(9802,pairMakeBody20),(9803,pairMapBody20),
  (9804,pairRowBody20),(9805,pairFlatBody20),(9806,allPairsBody20),
  (11040,classRuleRowBody21),(11041,classRuleFlatBody21),(11042,classRulesBody21)]

def classRowTime21 : List Triple20 → Nat
  | [] => 1
  | t::ts => tripleTime20 t+9+classRowTime21 ts

theorem class_rule_row_words_execution21 {n : Nat} (p : Program) (x y : Fin n) (ctx : Value) (ts : List Triple20) :
    Eval p [pairVal (x.val,y.val),ctx] (classRuleRowExpr21 ts)
      (listVal (ts.map (fun t => listVal [.nat x.val,.nat y.val,tripleValue20 t]))) (classRowTime21 ts) := by
  induction ts with
  | nil => exact Eval.nil _
  | cons t ts ih =>
    have entry:=Eval.pair (Eval.fst (Eval.var (p:=p) (env:=[pairVal (x.val,y.val),ctx]) (i:=0) rfl))
      (Eval.pair (Eval.snd (Eval.var (p:=p) (env:=[pairVal (x.val,y.val),ctx]) (i:=0) rfl))
        (Eval.pair (triple_literal_execution20 p [pairVal (x.val,y.val),ctx] t) (Eval.nil _)))
    convert Eval.pair entry ih using 1 <;>
      simp only [classRuleRowExpr21,classRowTime21,List.map_cons,listVal,List.foldr_cons,List.foldr_nil] <;> omega

theorem class_rule_row_execution21 {n : Nat} (p : Program) (xy : Fin n×Fin n) (ctx : Value) :
    BoundedRun p [pairVal (indexPair xy),ctx] classRuleRowBody21
      (listVal ((palettes18.map (fun h => (xy.1,xy.2,h))).map classRuleVal21)) 200 := by
  have run:=class_rule_row_words_execution21 p xy.1 xy.2 ctx triples20
  have representation:(palettes18.map (fun h => (xy.1,xy.2,h))).map classRuleVal21=
      triples20.map (fun t => listVal [.nat xy.1.val,.nat xy.2.val,tripleValue20 t]) := by
    rw [←palette_words20]
    rfl
  refine ⟨classRowTime21 triples20,?_,?_⟩
  · rw [representation]
    exact run
  · have size2:(2:Nat).size=2 := by change Nat.size (Nat.bit false 1)=2;rw [Nat.size_bit (by decide),Nat.size_one]
    norm_num [classRowTime21,triples20,tripleTime20,Nat.size_zero,Nat.size_one,size2]

theorem class_rule_flat_execution21 {n : Nat} (p : Program)
    (h100:lookup p 100=some Arithmetic.appendBody)
    (hrow:lookup p 11040=some classRuleRowBody21) (hflat:lookup p 11041=some classRuleFlatBody21)
    (xs : List (Fin n×Fin n)) :
    BoundedRun p [pairsVal (xs.map indexPair),.nil] classRuleFlatBody21
      (listVal ((xs.flatMap (fun xy => palettes18.map (fun h => (xy.1,xy.2,h)))).map classRuleVal21))
      (loopFactor p 200*(10*xs.length+1)) := by
  let f:=fun xy : Fin n×Fin n => (palettes18.map (fun h => (xy.1,xy.2,h)),1)
  obtain ⟨t,ev,paid⟩:=flat_loop_execution p 11041 11040 classRuleRowBody21 hflat hrow h100
    (fun xy : Fin n×Fin n => pairVal (indexPair xy)) classRuleVal21 f xs .nil 200
    (fun xy _ => by simpa only [f,Nat.mul_one] using class_rule_row_execution21 p xy .nil)
  have count:=Costed.flatMapM_bound f xs 1 6 (by intro xy hxy;exact ⟨le_rfl,by rfl⟩)
  refine ⟨t,?_,?_⟩
  · simpa only [classRuleFlatBody21,Costed.flatMapM_value,f,pairsVal,List.map_map,Function.comp_def] using ev
  · exact paid.trans (Nat.mul_le_mul_left _ (by omega : (Costed.flatMapM f xs).2≤10*xs.length+1))

def classRulesFee21 (p : Program) (n : Nat) : Nat :=
  Arithmetic.rangeTime p n+pairFactor20 p*pairsBudget19 n+
    loopFactor p 200*(10*n*n+1)+4*p.length+100

theorem class_rules_execution21 {n : Nat} (p : Program)
    (h100:lookup p 100=some Arithmetic.appendBody) (h101:lookup p 101=some Arithmetic.rangeBody)
    (h2:lookup p 9802=some pairMakeBody20) (h3:lookup p 9803=some pairMapBody20)
    (h4:lookup p 9804=some pairRowBody20) (h5:lookup p 9805=some pairFlatBody20)
    (h6:lookup p 9806=some allPairsBody20)
    (hrow:lookup p 11040=some classRuleRowBody21) (hflat:lookup p 11041=some classRuleFlatBody21) :
    BoundedRun p [.nat n] classRulesBody21 (listVal ((classRules21 n).map classRuleVal21)) (classRulesFee21 p n) := by
  let xs:=(allPairs19 n).1
  obtain ⟨tp,ep,pCost⟩:=all_pairs_eval20 (n:=n) p h100 h101 h2 h3 h4 h5
  have pa:Evals p [.nat n] [.var 0] [.nat n] 3 := Evals.cons (Eval.var rfl) (Evals.nil _)
  have pc:=Eval.call pa h6 ep
  obtain ⟨tf,ef,fCost⟩:=class_rule_flat_execution21 p h100 hrow hflat xs
  let env:=[pairsVal (xs.map indexPair),Value.nat n]
  have fa:Evals p env [.var 0,.nil] [pairsVal (xs.map indexPair),.nil] 5 :=
    Evals.cons (Eval.var rfl) (Evals.cons (Eval.nil env) (Evals.nil env))
  have fc:=Eval.call fa hflat ef
  have same:xs.flatMap (fun xy => palettes18.map (fun h => (xy.1,xy.2,h)))=classRules21 n := by
    simp only [xs,all_pairs_value19,allPairs,List.product,classRules21,List.flatMap_assoc,List.flatMap_map]
  have length:xs.length=n*n := by
    change (allPairs19 n).1.length=n*n
    rw [all_pairs_value19]
    exact allPairs_length n
  have budget:=all_pairs_bound19 n
  refine ⟨(3+tp+p.length+1)+(5+tf+p.length+1)+1,?_,?_⟩
  · simpa only [classRulesBody21,same,xs] using Eval.letE pc fc
  · rw [length] at fCost
    have b:tp≤Arithmetic.rangeTime p n+pairFactor20 p*pairsBudget19 n+2*p.length+20 :=
      pCost.trans (by gcongr)
    unfold classRulesFee21
    nlinarith

end SmallDiameterColoring.D3C65.Gain.Physical21
