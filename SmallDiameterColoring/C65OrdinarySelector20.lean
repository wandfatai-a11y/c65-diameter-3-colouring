import SmallDiameterColoring.C65OrdinarySelectorSpec20
import SmallDiameterColoring.C65OrdinaryB4Uniform20

namespace SmallDiameterColoring.D3C65.Ordinary20
open Exec D3 Preliminary18 Parameters18 SIM14 SIM14.Propagation SIM14.Family15
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000

def payloadOptionVal20 (enc : α → Value) : Option α → Value
  | none => .nil
  | some x => .pair (enc x) .nil

theorem vertex_payload20 {n : Nat} (o : Option (Fin n)) :
    vertexOptionVal15 o=payloadOptionVal20 (fun v => .nat v.val) o := by cases o <;> rfl

theorem pair_payload20 {n : Nat} (o : Option (Fin n×Fin n)) :
    pairOptionVal20 o=payloadOptionVal20 (fun vz => pairVal (indexPair vz)) o := by cases o <;> rfl

theorem b4_find_spec20 {n : Nat} (G : EGraph n) (s : State n) (D E : Nat) :
    b4Find20 G s D E=b4FindSpec20 G s D E := rfl

def wrapChoiceBody20 (tag : Nat) : Expr := .pair (.pair (.lit tag) (.fst (.var 0))) .nil

def selectorStageBody20 (finder next : Expr) (tag : Nat) : Expr :=
  .letE finder (.ite (.isnil (.var 0)) next (wrapChoiceBody20 tag))

-- The functions enc/mk specify representation only. The body does not call them.
theorem selector_stage_execution20 {n : Nat} {α : Type} (P : Program) (env : List Value)
    (finder next : Expr) (enc : α → Value) (mk : α → Choice18 n) (tag : Nat)
    (representation : ∀x,choiceVal20 (mk x)=.pair (.nat tag) (enc x))
    (first : Option α) (tail : Option (Choice18 n)) (A B : Nat)
    (findRun : BoundedRun P env finder (payloadOptionVal20 enc first) A)
    (nextRun : BoundedRun P (.nil::env) next (choiceOptionVal20 tail) B) :
    BoundedRun P env (selectorStageBody20 finder next tag) (choiceOptionVal20 ((first.map mk).or tail))
      (A+B+tag.size+20) := by
  obtain ⟨tf,ef,hF⟩ := findRun
  obtain ⟨tn,en,hN⟩ := nextRun
  cases first with
  | none =>
    have cond : Eval P (.nil::env) (.isnil (.var 0)) (.nat 1) 2 := Eval.isnil_nil (Eval.var rfl)
    have branch := Eval.ite_pos (no:=wrapChoiceBody20 tag) (by decide : (1:Nat)≠0) cond en
    refine ⟨tf+(2+tn+(1:Nat).size+1)+1,?_,?_⟩
    · simpa only [selectorStageBody20,payloadOptionVal20,Option.map_none,Option.none_or] using Eval.letE ef branch
    · simp only [Nat.size_one]
      omega
  | some x =>
    let current := (.pair (enc x) .nil)::env
    have cond : Eval P current (.isnil (.var 0)) (.nat 0) 2 := Eval.isnil_pair (Eval.var rfl)
    have wrap : Eval P current (wrapChoiceBody20 tag) (choiceOptionVal20 (some (mk x))) (tag.size+6) := by
      have raw := Eval.pair (Eval.pair (Eval.lit (p:=P) current tag)
        (Eval.fst (Eval.var (show current[0]?=some (.pair (enc x) .nil) from rfl)))) (Eval.nil current)
      simpa only [wrapChoiceBody20,choiceOptionVal20,representation,Nat.add_assoc] using raw
    have branch := Eval.ite_zero (yes:=next) cond wrap
    refine ⟨tf+(2+(tag.size+6)+1)+1,?_,by omega⟩
    simpa only [selectorStageBody20,payloadOptionVal20,Option.map_some,Option.some_or] using Eval.letE ef branch

def selectorB4Body20 : Expr := selectorStageBody20
  (.call 9843 [.var 3,.var 4,.var 5,.var 6,.var 7]) .nil 4

def selectorB3Body20 : Expr := selectorStageBody20
  (.call 9331 [.var 2,.var 3,.var 5,.var 6]) selectorB4Body20 3

def selectorB2Body20 : Expr := selectorStageBody20
  (.call 37 [.var 1,.var 2,.var 4,.var 5]) selectorB3Body20 2

def selectorBody20 : Expr := selectorStageBody20
  (.call 24 [.var 0,.var 1,.var 2,.var 4]) selectorB2Body20 1

structure SelectorCode20 (P : Program) : Prop where
  ordinary : ServesCode20 P
  b4 : B4Code20 P
  h21 : lookup P 21=some degreeScanBody15
  h22 : lookup P 22=some degreeBody15
  h23 : lookup P 23=some findB1ScanBody15
  h24 : lookup P 24=some findB1Body15
  h27 : lookup P 27=some pathFindBody15
  h28 : lookup P 28=some pathSearchBody15
  h29 : lookup P 29=some destBody15
  h31 : lookup P 31=some destCountScanBody15
  h32 : lookup P 32=some destCountBody15
  h36 : lookup P 36=some findB2ScanBody15
  h37 : lookup P 37=some findB2Body15
  h287 : lookup P 287=some lengthBody
  h9322 : lookup P 9322=some dest3Body20
  h9323 : lookup P 9323=some destTargetBody20
  h9324 : lookup P 9324=some destTargetFilterBody20
  h9325 : lookup P 9325=some destTargetCountBody20
  h9328 : lookup P 9328=some dest3CountBody20
  h9329 : lookup P 9329=some b3EligibleBody20
  h9330 : lookup P 9330=some b3FilterBody20
  h9331 : lookup P 9331=some b3FindBody20
  h9840 : lookup P 9840=some b4EligibleBody20
  h9841 : lookup P 9841=some b4AdapterBody20
  h9842 : lookup P 9842=some b4FilterBody20
  h9843 : lookup P 9843=some b4FindBody20

def selectorTime20 (P : Program) (n L edges D E : Nat) : Nat :=
  findB1Time15 P n D+findB2Time15 P n E+b3FindTime20 P n L E+b4FindTime20 P n L edges D E+4*P.length+300

theorem selector_execution20 {n : Nat} (P : Program) (code : SelectorCode20 P)
    (G : EGraph n) (s : State n) (hs : s.length≤3*n) (he : G.edges.length≤n*n) (D E : Nat) :
    BoundedRun P [edgesVal G,stateVal s,.nat D,.nat E,.nat n] selectorBody20
      (choiceOptionVal20 (selectParts20 G s D E)) (selectorTime20 P n s.length G.edges.length D E) := by
  let env := [edgesVal G,stateVal s,.nat D,.nat E,.nat n]
  let env1 := Value.nil::env
  let env2 := Value.nil::env1
  let env3 := Value.nil::env2
  let o1 := Sampling.findB1 G s D
  let o2 := Exec.findB2 G s E
  let o3 := b3Find20 G s E
  let o4 := b4Find20 G s D E
  obtain ⟨t1,e1,h1⟩ := findB1_source_execution15 P code.ordinary.h0 code.ordinary.h14 code.ordinary.h20
    code.h21 code.h22 code.h23 code.ordinary.h100 code.ordinary.h101 G s hs he D
  rw [findB1C_value] at e1
  have args1 : Evals P env [.var 0,.var 1,.var 2,.var 4] [edgesVal G,stateVal s,.nat D,.nat n] 16 :=
    Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl) (Evals.nil env))))
  have run1 : BoundedRun P env (.call 24 [.var 0,.var 1,.var 2,.var 4])
      (payloadOptionVal20 (fun v : Fin n => .nat v.val) o1) (findB1Time15 P n D+P.length+17) := by
    refine ⟨16+t1+P.length+1,?_,by omega⟩
    simpa only [vertex_payload20,o1] using Eval.call args1 code.h24 e1
  obtain ⟨t2,e2,h2⟩ := findB2_source_execution15 P code.ordinary.h0 code.ordinary.h14 code.ordinary.h20
    code.ordinary.h25 code.ordinary.h26 code.h27 code.h28 code.h29 code.h31 code.h32 code.h36
    code.ordinary.h100 code.ordinary.h101 G s hs he E
  rw [findB2C_value] at e2
  have args2 : Evals P env1 [.var 1,.var 2,.var 4,.var 5] [edgesVal G,stateVal s,.nat E,.nat n] 21 :=
    Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl) (Evals.nil env1))))
  have run2 : BoundedRun P env1 (.call 37 [.var 1,.var 2,.var 4,.var 5])
      (payloadOptionVal20 (fun v : Fin n => .nat v.val) o2) (findB2Time15 P n E+P.length+22) := by
    refine ⟨21+t2+P.length+1,?_,by omega⟩
    simpa only [vertex_payload20,o2] using Eval.call args2 code.h37 e2
  obtain ⟨t3,e3,h3⟩ := b3_find_execution20 P code.ordinary code.h9322 code.h9323 code.h9324 code.h287
    code.h9325 code.h9328 code.h9329 code.h9330 G s hs he E
  have args3 : Evals P env2 [.var 2,.var 3,.var 5,.var 6] [edgesVal G,stateVal s,.nat E,.nat n] 25 :=
    Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl) (Evals.nil env2))))
  have run3 : BoundedRun P env2 (.call 9331 [.var 2,.var 3,.var 5,.var 6])
      (payloadOptionVal20 (fun v : Fin n => .nat v.val) o3) (b3FindTime20 P n s.length E+P.length+26) := by
    refine ⟨25+t3+P.length+1,?_,by omega⟩
    simpa only [vertex_payload20,o3] using Eval.call args3 code.h9331 e3
  obtain ⟨t4,e4,h4⟩ := b4_find_eval20 P code.b4 code.h9840 code.h9841 code.h9842 G s hs he D E
  have args4 : Evals P env3 [.var 3,.var 4,.var 5,.var 6,.var 7] [edgesVal G,stateVal s,.nat D,.nat E,.nat n] 36 :=
    Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl)
      (Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl) (Evals.nil env3)))))
  have run4 : BoundedRun P env3 (.call 9843 [.var 3,.var 4,.var 5,.var 6,.var 7])
      (payloadOptionVal20 (fun pair : Fin n×Fin n => pairVal (indexPair pair)) o4)
      (b4FindTime20 P n s.length G.edges.length D E+P.length+37) := by
    refine ⟨36+t4+P.length+1,?_,by omega⟩
    simpa only [pair_payload20,o4] using Eval.call args4 code.h9843 e4
  have branch4 := selector_stage_execution20 P env3
    (.call 9843 [.var 3,.var 4,.var 5,.var 6,.var 7]) .nil
    (fun pair : Fin n×Fin n => pairVal (indexPair pair)) (fun pair : Fin n×Fin n => Choice18.b4 pair.1 pair.2) 4
    (by intro pair;rfl) o4 none _ 1 run4 ⟨1,Eval.nil _,le_refl 1⟩
  simp only [Option.or_none] at branch4
  have branch3 := selector_stage_execution20 P env2
    (.call 9331 [.var 2,.var 3,.var 5,.var 6]) selectorB4Body20
    (fun v : Fin n => Value.nat v.val) Choice18.b3 3 (by intro v;rfl) o3
    (o4.map (fun pair : Fin n×Fin n => Choice18.b4 pair.1 pair.2)) _ _ run3 branch4
  have branch2 := selector_stage_execution20 P env1
    (.call 37 [.var 1,.var 2,.var 4,.var 5]) selectorB3Body20
    (fun v : Fin n => Value.nat v.val) Choice18.b2 2 (by intro v;rfl) o2
    ((o3.map Choice18.b3).or (o4.map (fun pair : Fin n×Fin n => Choice18.b4 pair.1 pair.2))) _ _ run2 branch3
  obtain ⟨t,et,hT⟩ := selector_stage_execution20 P env
    (.call 24 [.var 0,.var 1,.var 2,.var 4]) selectorB2Body20
    (fun v : Fin n => Value.nat v.val) Choice18.b1 1 (by intro v;rfl) o1
    ((o2.map Choice18.b2).or ((o3.map Choice18.b3).or (o4.map (fun pair : Fin n×Fin n => Choice18.b4 pair.1 pair.2)))) _ _ run1 branch2
  refine ⟨t,?_,?_⟩
  · simpa only [selectorBody20,selectParts20,o1,o2,o3,o4,b4_find_spec20] using et
  · have size1 : (1:Nat).size≤4 := Nat.size_le.mpr (by decide)
    have size2 : (2:Nat).size≤4 := Nat.size_le.mpr (by decide)
    have size3 : (3:Nat).size≤4 := Nat.size_le.mpr (by decide)
    have size4 : (4:Nat).size≤4 := Nat.size_le.mpr (by decide)
    unfold selectorTime20
    omega

theorem selector_original_given_parameters20 {n : Nat} (P : Program) (code : SelectorCode20 P)
    (G : EGraph n) (s : State n) (hs : s.length≤3*n) (he : G.edges.length≤n*n) :
    BoundedRun P [edgesVal G,stateVal s,.nat (delta18 (mu s)),.nat (longThreshold18 (mu s)),.nat n]
      selectorBody20 (choiceOptionVal20 (select18 G s))
      (selectorTime20 P n s.length G.edges.length (delta18 (mu s)) (longThreshold18 (mu s))) := by
  simpa only [select_parts_exact20] using selector_execution20 P code G s hs he (delta18 (mu s)) (longThreshold18 (mu s))

def ordinaryEntries20 : Program :=
  [(9300,favorableBody20),(9301,binary3Body20),(9302,hitPairBody20),(9303,hitYFilterBody20),
   (9304,hitXBody20),(9305,hitXFilterBody20),(9306,hit3Body20),
   (9309,servesPairBody20),(9310,servesFilterBody20),(9311,servesTwoBody20),(9312,servesBody20),
   (9313,targetServesBody20),(9314,targetFilterBody20),(9315,targetCountBody20),(9316,chooseColorBody20),(9317,bestChecks15),
   (9318,hitTargetBody20),(9319,hitTargetFilterBody20),(9320,hitTargetCountBody20),(9321,hits3Body20),
   (9322,dest3Body20),(9323,destTargetBody20),(9324,destTargetFilterBody20),(9325,destTargetCountBody20),
   (9326,b3BestBody20),(9327,b3ChildrenBody20),(9328,dest3CountBody20),
   (9329,b3EligibleBody20),(9330,b3FilterBody20),(9331,b3FindBody20),(9332,selectorBody20)]

def selectorProgram20 : Program := b4Program20++ordinaryEntries20

theorem selector_program_length20 : selectorProgram20.length=232 := by rfl

theorem selector_code20 : SelectorCode20 selectorProgram20 := by
  constructor
  · constructor <;> rfl
  · constructor <;> rfl
  all_goals rfl

theorem selector_closed_eval20 {n : Nat} (G : EGraph n) (s : State n)
    (hs : s.length≤3*n) (he : G.edges.length≤n*n) (D E : Nat) :
    BoundedRun selectorProgram20 [edgesVal G,stateVal s,.nat D,.nat E,.nat n] selectorBody20
      (choiceOptionVal20 (selectParts20 G s D E)) (selectorTime20 selectorProgram20 n s.length G.edges.length D E) :=
  selector_execution20 selectorProgram20 selector_code20 G s hs he D E

theorem selector_time_polynomial20 (P : Program) (n L edges D E : Nat)
    (hL : L≤3*n) (he : edges≤n*n) :
    selectorTime20 P n L edges D E≤(10:Nat)^42*(P.length+1)^2*(n+D.size+E.size+10)^20 := by
  generalize hZ : n+D.size+E.size+10=Z
  have z1 : 1≤Z := by omega
  have square : P.length+1≤(P.length+1)^2 := by nlinarith
  let Q := (P.length+1)^2*Z^20
  have power (k : Nat) (hk : k≤20) : Z^k≤Z^20 := Nat.pow_le_pow_right z1 hk
  have first : findB1Time15 P n D≤100000000*Q := by
    apply (findB1Time_polynomial15 P n D).trans
    have base : (n+D.size+5)^8≤Z^20 :=
      (Nat.pow_le_pow_left (by omega : n+D.size+5≤Z) 8).trans (power 8 (by decide))
    calc
      _≤100000000*(P.length+1)^2*Z^20 := Nat.mul_le_mul (Nat.mul_le_mul_left _ square) base
      _=100000000*Q := by dsimp [Q];ring
  have second : findB2Time15 P n E≤1000000000000*Q := by
    apply (findB2Time_polynomial15 P n E).trans
    calc
      _≤1000000000000*(P.length+1)^2*Z^12*Z^4 := by gcongr <;> first | exact square | omega
      _=1000000000000*(P.length+1)^2*Z^16 := by ring
      _≤1000000000000*(P.length+1)^2*Z^20 := Nat.mul_le_mul_left _ (power 16 (by decide))
      _=1000000000000*Q := by dsimp [Q];ring
  have third : b3FindTime20 P n L E≤10000000000000000000000*Q := by
    apply (b3_find_time_polynomial20 P n L E hL).trans
    have base : (n+E.size+7)^14≤Z^20 :=
      (Nat.pow_le_pow_left (by omega : n+E.size+7≤Z) 14).trans (power 14 (by decide))
    calc
      _≤10000000000000000000000*(P.length+1)^2*Z^20 := Nat.mul_le_mul (Nat.mul_le_mul_left _ square) base
      _=10000000000000000000000*Q := by dsimp [Q];ring
  have fourth : b4FindTime20 P n L edges D E≤(10:Nat)^40*Q := by
    have bound := b4_find_time_polynomial20 P n L edges D E hL he
    rw [hZ] at bound
    apply bound.trans
    calc
      _≤(10:Nat)^40*(P.length+1)^2*Z^20 := Nat.mul_le_mul_left _ (power 18 (by decide))
      _=(10:Nat)^40*Q := by dsimp [Q];ring
  have zp : 0<Z^20 := by positivity
  have large : P.length+1≤Q := square.trans (Nat.le_mul_of_pos_right _ zp)
  have qpositive : 1≤Q := by omega
  have result : selectorTime20 P n L edges D E≤(10:Nat)^42*Q := by
    unfold selectorTime20
    nlinarith
  simpa only [Q,Nat.mul_assoc] using result

theorem selector_original_closed_given_parameters20 {n : Nat} (G : EGraph n) (s : State n)
    (hs : s.length≤3*n) (he : G.edges.length≤n*n) :
    ∃ticks,Eval selectorProgram20
      [edgesVal G,stateVal s,.nat (delta18 (mu s)),.nat (longThreshold18 (mu s)),.nat n]
      selectorBody20 (choiceOptionVal20 (select18 G s)) ticks ∧
      ticks≤(10:Nat)^42*(selectorProgram20.length+1)^2*
        (n+(delta18 (mu s)).size+(longThreshold18 (mu s)).size+10)^20 := by
  obtain ⟨t,ht,hT⟩ := selector_original_given_parameters20 selectorProgram20 selector_code20 G s hs he
  exact ⟨t,ht,hT.trans (selector_time_polynomial20 _ _ _ _ _ _ hs he)⟩

end SmallDiameterColoring.D3C65.Ordinary20
