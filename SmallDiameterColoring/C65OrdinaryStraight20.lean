import SmallDiameterColoring.C65OrdinaryParameterCatalog20
import SmallDiameterColoring.C65LinkedCatalog20
import SmallDiameterColoring.C65OrdinaryB4Program19

namespace SmallDiameterColoring.D3C65.Ordinary20
open Exec D3 Preliminary18 Parameters18 SIM14 SIM14.Propagation SIM14.Arithmetic SIM14.Parameters SIM14.Catalog20
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000

def straightVertexArgs20 : List Expr := [.var 0,.var 1,.snd (.var 2),.var 3]
def straightPairArgs20 : List Expr := [.var 0,.var 1,.fst (.snd (.var 2)),.snd (.snd (.var 2)),.var 3]
def straightTagTest20 (tag : Nat) : Expr := .bin .eq (.fst (.var 2)) (.lit tag)
def straightBody20 : Expr := .ite (straightTagTest20 1) (.call 42 straightVertexArgs20)
  (.ite (straightTagTest20 2) (.call 40 straightVertexArgs20)
    (.ite (straightTagTest20 3) (.call 9327 straightVertexArgs20) (.call 9345 straightPairArgs20)))
def straightEntries20 : Program := [(9344,straightBody20),(9345,Ordinary19.b4InequalityBody19)]
def straightProgram20 : Program := parameterProgram20++straightEntries20

theorem rules_straight_lookup20 : PreservesLookup20 rulesProgram15 straightProgram20 := by
  intro label body h
  have h0 := rules_lookup_d2_20 label body h
  have h1 := append_preserves_lookup20 SIM14.D2Program15.d2Program15 SamplingRAM20.samplingEntries20 label body h0
  have h2 := append_preserves_lookup20 SamplingRAM20.samplingProgram20 GeometryRAM20.geometryEntries20 label body h1
  have h3 := append_preserves_lookup20 GeometryRAM20.geometryProgram20 b4Entries20 label body h2
  have h4 := append_preserves_lookup20 b4Program20 ordinaryEntries20 label body h3
  have h5 := append_preserves_lookup20 selectorProgram20 computedEntries20 label body h4
  have h6 := append_preserves_lookup20 computedProgram20 samplingParameterEntries20 label body h5
  exact append_preserves_lookup20 parameterProgram20 straightEntries20 label body h6

def choiceTag20 {n : Nat} : Choice18 n → Nat
  | .b1 _ => 1 | .b2 _ => 2 | .b3 _ => 3 | .b4 _ _ => 4

def tagTime20 (actual tag : Nat) : Nat := 5+tag.size+scalarCost .eq actual tag

def choicePayload20 {n : Nat} : Choice18 n → Value
  | .b1 v => .nat v.val | .b2 v => .nat v.val | .b3 v => .nat v.val
  | .b4 v z => .pair (.nat v.val) (.nat z.val)

theorem choice_encoding20 {n : Nat} (r : Choice18 n) :
    choiceVal20 r=.pair (.nat (choiceTag20 r)) (choicePayload20 r) := by cases r <;> rfl

theorem straight_tag_execution20 {n : Nat} (P : Program) (G : EGraph n) (s : State n)
    (r : Choice18 n) (tag : Nat) :
    Eval P [edgesVal G,stateVal s,choiceVal20 r,.nat n] (straightTagTest20 tag)
      (boolVal (decide (choiceTag20 r=tag))) (tagTime20 (choiceTag20 r) tag) := by
  have get : Eval P [edgesVal G,stateVal s,choiceVal20 r,.nat n] (.var 2)
      (.pair (.nat (choiceTag20 r)) (choicePayload20 r)) 3 :=
    Eval.var (congrArg some (choice_encoding20 r))
  convert Eval.bin .eq (Eval.fst get) (Eval.lit (p := P) _ tag) using 1 <;>
    simp [straightTagTest20,boolVal,evalOp,tagTime20,Nat.add_assoc] <;> omega

theorem tag_time_bound20 (a b : Nat) (ha : a≤4) (hb : b≤4) : tagTime20 a b≤2207 := by
  have op := scalarCost_bound .eq a b 4 ha hb (by simp only [evalOp];split <;> omega)
  have size : b.size≤b := Nat.size_le.mpr Nat.lt_two_pow_self
  unfold tagTime20
  norm_num at op
  omega

def straightTime20 (P : Program) (n L : Nat) : Nat :=
  (1000000000000*(P.length+1)*(n+5)^10+4*(P.length+30)+3*P.length+100)+
  b2ChildrenTime15 P n+b3ChildrenTime20 P n L+
  (P.length+1)*Ordinary19.b4InequalityConstant19*(n+5)^11+P.length+10000

theorem straight_old_code20 : B2ChildCode15 straightProgram20 := by constructor <;> rfl
theorem straight_new_code20 : ServesCode20 straightProgram20 := by constructor <;> rfl

theorem straight_closed_eval20 {n : Nat} (G : EGraph n) (s : State n)
    (hs : s.length≤3*n) (he : G.edges.length≤n*n) (r : Choice18 n) :
    BoundedRun straightProgram20 [edgesVal G,stateVal s,choiceVal20 r,.nat n]
      straightBody20 (statesVal15 (straightChildren18 G s r)) (straightTime20 straightProgram20 n s.length) := by
  let P := straightProgram20
  have boundTag (a b : Nat) (ha : a≤4) (hb : b≤4) := tag_time_bound20 a b ha hb
  cases r with
  | b1 v =>
    obtain ⟨t,run,bound⟩ := b1Branch_source_execution15 P rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl G s hs he v
    rw [b1ChildrenC_value] at run
    have args : Evals P [edgesVal G,stateVal s,choiceVal20 (.b1 v),.nat n] straightVertexArgs20
        [edgesVal G,stateVal s,.nat v.val,.nat n] 16 :=
      Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl) (Evals.cons (Eval.snd (Eval.var rfl))
        (Evals.cons (Eval.var rfl) (Evals.nil _))))
    have test := straight_tag_execution20 P G s (.b1 v) 1
    have call := Eval.call args (rfl : lookup P 42=some b1BranchBody15) run
    have full := Eval.ite_pos (no := Expr.ite (straightTagTest20 2) (.call 40 straightVertexArgs20)
        (.ite (straightTagTest20 3) (.call 9327 straightVertexArgs20) (.call 9345 straightPairArgs20)))
      (by decide : (1:Nat)≠0) test call
    refine ⟨_,full,?_⟩
    have tt := boundTag 1 1 (by decide) (by decide)
    change tagTime20 1 1+_+_+_≤_
    unfold straightTime20
    simp only [P] at bound ⊢
    norm_num only [Nat.size_one]
    omega
  | b2 v =>
    obtain ⟨t,run,bound⟩ := b2Children_source_execution15 P straight_old_code20 G s hs he v
    rw [b2ChildrenC_value] at run
    have args : Evals P [edgesVal G,stateVal s,choiceVal20 (.b2 v),.nat n] straightVertexArgs20
        [edgesVal G,stateVal s,.nat v.val,.nat n] 16 :=
      Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl) (Evals.cons (Eval.snd (Eval.var rfl))
        (Evals.cons (Eval.var rfl) (Evals.nil _))))
    have call := Eval.call args (rfl : lookup P 40=some b2ChildrenBody15) run
    have yes := straight_tag_execution20 P G s (.b2 v) 2
    have no := straight_tag_execution20 P G s (.b2 v) 1
    have full := Eval.ite_zero (yes := Expr.call 42 straightVertexArgs20) no
      (Eval.ite_pos (no := Expr.ite (straightTagTest20 3) (.call 9327 straightVertexArgs20) (.call 9345 straightPairArgs20))
        (by decide : (1:Nat)≠0) yes call)
    refine ⟨_,full,?_⟩
    have t1 := boundTag 2 1 (by decide) (by decide)
    have t2 := boundTag 2 2 (by decide) (by decide)
    change tagTime20 2 1+(tagTime20 2 2+_+_+_)+1≤_
    unfold straightTime20
    simp only [P] at bound ⊢
    norm_num only [Nat.size_one]
    omega
  | b3 v =>
    obtain ⟨t,run,bound⟩ := b3_children_execution20 P straight_old_code20 straight_new_code20 rfl rfl rfl rfl rfl rfl G s hs he v
    have args : Evals P [edgesVal G,stateVal s,choiceVal20 (.b3 v),.nat n] straightVertexArgs20
        [edgesVal G,stateVal s,.nat v.val,.nat n] 16 :=
      Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl) (Evals.cons (Eval.snd (Eval.var rfl))
        (Evals.cons (Eval.var rfl) (Evals.nil _))))
    have call := Eval.call args (rfl : lookup P 9327=some b3ChildrenBody20) run
    have a := straight_tag_execution20 P G s (.b3 v) 1
    have b := straight_tag_execution20 P G s (.b3 v) 2
    have c := straight_tag_execution20 P G s (.b3 v) 3
    have full := Eval.ite_zero (yes := Expr.call 42 straightVertexArgs20) a
      (Eval.ite_zero (yes := Expr.call 40 straightVertexArgs20) b
        (Eval.ite_pos (no := Expr.call 9345 straightPairArgs20) (by decide : (1:Nat)≠0) c call))
    refine ⟨_,full,?_⟩
    have t1 := boundTag 3 1 (by decide) (by decide)
    have t2 := boundTag 3 2 (by decide) (by decide)
    have t3 := boundTag 3 3 (by decide) (by decide)
    change tagTime20 3 1+(tagTime20 3 2+(tagTime20 3 3+_+_+_)+1)+1≤_
    unfold straightTime20
    simp only [P] at bound ⊢
    norm_num only [Nat.size_one]
    omega
  | b4 v z =>
    obtain ⟨t,run,bound⟩ := Ordinary19.b4_inequality_polynomial_eval19 G s v z hs he
    obtain ⟨u,linked,paid⟩ := eval_transport20 rules_straight_lookup20 run
    have args : Evals P [edgesVal G,stateVal s,choiceVal20 (.b4 v z),.nat n] straightPairArgs20
        [edgesVal G,stateVal s,.nat v.val,.nat z.val,.nat n] 23 :=
      Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl) (Evals.cons (Eval.fst (Eval.snd (Eval.var rfl)))
        (Evals.cons (Eval.snd (Eval.snd (Eval.var rfl))) (Evals.cons (Eval.var rfl) (Evals.nil _)))))
    have call := Eval.call args (rfl : lookup P 9345=some Ordinary19.b4InequalityBody19) linked
    have a := straight_tag_execution20 P G s (.b4 v z) 1
    have b := straight_tag_execution20 P G s (.b4 v z) 2
    have c := straight_tag_execution20 P G s (.b4 v z) 3
    have full := Eval.ite_zero (yes := Expr.call 42 straightVertexArgs20) a
      (Eval.ite_zero (yes := Expr.call 40 straightVertexArgs20) b
        (Eval.ite_zero (yes := Expr.call 9327 straightVertexArgs20) c call))
    refine ⟨_,full,?_⟩
    have charged := paid.trans (Nat.mul_le_mul_left (P.length+1) bound)
    have t1 := boundTag 4 1 (by decide) (by decide)
    have t2 := boundTag 4 2 (by decide) (by decide)
    have t3 := boundTag 4 3 (by decide) (by decide)
    change tagTime20 4 1+(tagTime20 4 2+(tagTime20 4 3+_+1)+1)+1≤_
    unfold straightTime20
    simp only [P,Nat.mul_assoc] at charged ⊢
    omega

end SmallDiameterColoring.D3C65.Ordinary20
