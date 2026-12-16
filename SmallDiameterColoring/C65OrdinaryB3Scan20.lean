import SmallDiameterColoring.C65OrdinaryB3Dest20
import SmallDiameterColoring.C65SamplingQueries20

namespace SmallDiameterColoring.D3C65.Ordinary20
open Exec D3 SIM14 SIM14.Propagation SIM14.Family15
set_option maxRecDepth 10000
set_option maxHeartbeats 3000000

def b3EligibleContext20 {n : Nat} (G : EGraph n) (s : State n) (E : Nat) : Value :=
  listVal [edgesVal G,stateVal s,.nat E,.nat n]

def b3EligibleBody20 : Expr := andExpr (.call 20 [contextField 1,.var 0])
  (.bin .le (contextField 2) (.call 9328 [contextField 0,contextField 1,.var 0,contextField 3]))

def b3EligibleTime20 (P : Program) (n L E : Nat) : Nat :=
  ternaryTime15 P n+dest3CountTime20 P n L+thresholdTariff15 n E+2*P.length+100

theorem threshold_scalar_bound20 (n E count : Nat) (bound : count≤n) :
    scalarCost .le E count≤thresholdTariff15 n E := by
  have size : count.size≤count := Nat.size_le.mpr (Nat.lt_two_pow_self)
  have out : (evalOp .le E count).size≤1 := by by_cases h : E≤count <;> simp [evalOp,h]
  unfold scalarCost thresholdTariff15
  exact Nat.add_le_add_left (Nat.pow_le_pow_left (by omega : E.size+count.size+(evalOp .le E count).size+1≤E.size+n+3) 3) 1

theorem b3_eligible_execution20 {n : Nat} (P : Program) (code : ServesCode20 P)
    (hdest : lookup P 9322=some dest3Body20) (ha : lookup P 9323=some destTargetBody20)
    (hf : lookup P 9324=some destTargetFilterBody20) (hlength : lookup P 287=some lengthBody)
    (hc : lookup P 9325=some destTargetCountBody20) (hCount : lookup P 9328=some dest3CountBody20)
    (G : EGraph n) (s : State n) (hs : s.length≤3*n) (he : G.edges.length≤n*n) (E : Nat) (v : Fin n) :
    BoundedRun P [.nat v.val,b3EligibleContext20 G s E] b3EligibleBody20
      (boolVal (decide (Ternary s v ∧ E≤dest3Count G s v))) (b3EligibleTime20 P n s.length E) := by
  let env := [Value.nat v.val,b3EligibleContext20 G s E]
  obtain ⟨tt,et,hT⟩ := ternary_body_execution15 P code.h0 code.h14 s hs v
  have argsT : Evals P env [contextField 1,.var 0] [stateVal s,.nat v.val] 8 :=
    Evals.cons (Eval.fst (Eval.snd (Eval.var rfl))) (Evals.cons (Eval.var rfl) (Evals.nil env))
  have callT : BoundedRun P env (.call 20 [contextField 1,.var 0]) (boolVal (Exec.ternaryC s v).1)
      (ternaryTime15 P n+P.length+9) := ⟨8+tt+P.length+1,Eval.call argsT code.h20 et,by omega⟩
  obtain ⟨tc,ec,hC⟩ := dest3_count_execution20 P code hdest ha hf hlength hc G s hs he v
  have argsC : Evals P env [contextField 0,contextField 1,.var 0,contextField 3]
      [edgesVal G,stateVal s,.nat v.val,.nat n] 19 :=
    Evals.cons (Eval.fst (Eval.var rfl)) (Evals.cons (Eval.fst (Eval.snd (Eval.var rfl)))
      (Evals.cons (Eval.var rfl) (Evals.cons (Eval.fst (Eval.snd (Eval.snd (Eval.snd (Eval.var rfl))))) (Evals.nil env))))
  have callC := Eval.call argsC hCount ec
  have countBound : dest3Count G s v≤n := by
    unfold dest3Count
    exact List.countP_le_length.trans (by simp)
  have scalar := threshold_scalar_bound20 n E _ countBound
  have compare : BoundedRun P env (.bin .le (contextField 2) (.call 9328 [contextField 0,contextField 1,.var 0,contextField 3]))
      (boolVal (decide (E≤dest3Count G s v))) (dest3CountTime20 P n s.length+P.length+25+thresholdTariff15 n E) := by
    have left : Eval P env (contextField 2) (.nat E) 5 := Eval.fst (Eval.snd (Eval.snd (Eval.var rfl)))
    refine ⟨5+(19+tc+P.length+1)+scalarCost .le E (dest3Count G s v),?_,by omega⟩
    simpa [boolVal,evalOp] using Eval.bin .le left callC
  obtain ⟨t,et,h⟩ := SamplingRAM20.and_eval20 callT compare
  have value : ((Exec.ternaryC s v).1 && decide (E≤dest3Count G s v))=decide (Ternary s v ∧ E≤dest3Count G s v) := by
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.and_eq_true,ternaryC_result,decide_eq_true_eq]
  refine ⟨t,?_,?_⟩
  · simpa only [b3EligibleBody20,value] using et
  · unfold b3EligibleTime20
    omega

def b3FilterBody20 : Expr := filterLoopBody 9330 9329

def b3FilterTime20 (P : Program) (n L E k : Nat) : Nat := loopFactor P (b3EligibleTime20 P n L E)*(5*k+1)

theorem b3_filter_execution20 {n : Nat} (P : Program) (code : ServesCode20 P)
    (hdest : lookup P 9322=some dest3Body20) (ha : lookup P 9323=some destTargetBody20)
    (hf : lookup P 9324=some destTargetFilterBody20) (hlength : lookup P 287=some lengthBody)
    (hc : lookup P 9325=some destTargetCountBody20) (hCount : lookup P 9328=some dest3CountBody20)
    (hPred : lookup P 9329=some b3EligibleBody20) (hFilter : lookup P 9330=some b3FilterBody20)
    (G : EGraph n) (s : State n) (hs : s.length≤3*n) (he : G.edges.length≤n*n) (E : Nat) (vs : List (Fin n)) :
    BoundedRun P [listVal (vs.map fun v => .nat v.val),b3EligibleContext20 G s E] b3FilterBody20
      (listVal ((vs.filter (fun v => decide (Ternary s v ∧ E≤dest3Count G s v))).map fun v => .nat v.val))
      (b3FilterTime20 P n s.length E vs.length) := by
  let f := fun v : Fin n => (decide (Ternary s v ∧ E≤dest3Count G s v),1)
  obtain ⟨t,ht,hT⟩ := filter_loop_execution P 9330 9329 b3EligibleBody20 hFilter hPred
    (fun v : Fin n => Value.nat v.val) f vs (b3EligibleContext20 G s E) (b3EligibleTime20 P n s.length E)
    (fun v _ => by simpa only [f,Nat.mul_one] using b3_eligible_execution20 P code hdest ha hf hlength hc hCount G s hs he E v)
  have count := Costed.filterM_bound f vs 1 (by intro v hv;rfl)
  refine ⟨t,?_,?_⟩
  · simpa only [b3FilterBody20,Costed.filterM_value,f] using ht
  · exact hT.trans (Nat.mul_le_mul_left _ (by omega : (Costed.filterM f vs).2≤5*vs.length+1))

def firstVertexBody20 : Expr := .ite (.isnil (.var 0)) .nil (.pair (.fst (.var 0)) .nil)

theorem first_vertex_execution20 {n : Nat} (P : Program) (vs : List (Fin n)) (rest : List Value) :
    BoundedRun P (listVal (vs.map fun v => .nat v.val)::rest) firstVertexBody20 (vertexOptionVal15 vs.head?) 10 := by
  cases vs with
  | nil =>
    have cond : Eval P (listVal (([]:List (Fin n)).map fun v => Value.nat v.val)::rest) (.isnil (.var 0)) (.nat 1) 2 := Eval.isnil_nil (Eval.var rfl)
    refine ⟨5,?_,by omega⟩
    simpa [firstVertexBody20,vertexOptionVal15,natOptionVal15,Nat.size_one] using Eval.ite_pos (by decide : (1:Nat)≠0) cond (Eval.nil _)
  | cons v vs =>
    have cond : Eval P (listVal ((v::vs).map fun v => Value.nat v.val)::rest) (.isnil (.var 0)) (.nat 0) 2 := Eval.isnil_pair (Eval.var rfl)
    have pair : Eval P (listVal ((v::vs).map fun v => Value.nat v.val)::rest) (.pair (.fst (.var 0)) .nil) (.pair (.nat v.val) .nil) 4 :=
      Eval.pair (Eval.fst (Eval.var rfl)) (Eval.nil _)
    refine ⟨7,?_,by omega⟩
    simpa [firstVertexBody20,vertexOptionVal15,natOptionVal15] using Eval.ite_zero (yes:=.nil) cond pair

theorem find_filter_head20 (xs : List α) (f : α → Bool) : xs.find? f=(xs.filter f).head? := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.find?_cons,List.filter_cons]
    cases h : f x
    · simpa only [h,Bool.false_eq_true,ite_false] using ih
    · simp only [h,ite_true]
      rfl

def b3Find20 {n : Nat} (G : EGraph n) (s : State n) (E : Nat) : Option (Fin n) :=
  (List.finRange n).find? (fun v => decide (Ternary s v ∧ E≤dest3Count G s v))

def b3FindBody20 : Expr := .letE (.call 101 [.var 3])
  (.letE (.call 9330 [.var 0,exprList [.var 1,.var 2,.var 3,.var 4]]) firstVertexBody20)

def b3FindTime20 (P : Program) (n L E : Nat) : Nat := Arithmetic.rangeTime P n+b3FilterTime20 P n L E n+2*P.length+100

theorem b3_find_execution20 {n : Nat} (P : Program) (code : ServesCode20 P)
    (hdest : lookup P 9322=some dest3Body20) (ha : lookup P 9323=some destTargetBody20)
    (hf : lookup P 9324=some destTargetFilterBody20) (hlength : lookup P 287=some lengthBody)
    (hc : lookup P 9325=some destTargetCountBody20) (hCount : lookup P 9328=some dest3CountBody20)
    (hPred : lookup P 9329=some b3EligibleBody20) (hFilter : lookup P 9330=some b3FilterBody20)
    (G : EGraph n) (s : State n) (hs : s.length≤3*n) (he : G.edges.length≤n*n) (E : Nat) :
    BoundedRun P [edgesVal G,stateVal s,.nat E,.nat n] b3FindBody20
      (vertexOptionVal15 (b3Find20 G s E)) (b3FindTime20 P n s.length E) := by
  let env := [edgesVal G,stateVal s,.nat E,.nat n]
  let vs := List.finRange n
  let env1 := listVal (vs.map fun v => Value.nat v.val)::env
  let found := vs.filter (fun v => decide (Ternary s v ∧ E≤dest3Count G s v))
  have range := Arithmetic.range_body_execution P code.h100 code.h101 n
  have rangeCall : Eval P env (.call 101 [.var 3]) (listVal (vs.map fun v => Value.nat v.val)) (6+Arithmetic.rangeTime P n+P.length+1) := by
    have raw := Eval.call (Evals.cons (Eval.var (show env[3]?=some (.nat n) from rfl)) (Evals.nil env)) code.h101 range
    simpa only [vs,←List.map_coe_finRange n,List.map_map,Function.comp_def] using raw
  obtain ⟨tf,ef,hF⟩ := b3_filter_execution20 P code hdest ha hf hlength hc hCount hPred hFilter G s hs he E vs
  have args : Evals P env1 [.var 0,exprList [.var 1,.var 2,.var 3,.var 4]]
      [listVal (vs.map fun v => .nat v.val),b3EligibleContext20 G s E] 23 :=
    Evals.cons (Eval.var rfl) (Evals.cons (Eval.pair (Eval.var rfl) (Eval.pair (Eval.var rfl)
      (Eval.pair (Eval.var rfl) (Eval.pair (Eval.var rfl) (Eval.nil env1))))) (Evals.nil env1))
  have filterCall := Eval.call args hFilter ef
  obtain ⟨tt,et,hT⟩ := first_vertex_execution20 P found env1
  refine ⟨(6+Arithmetic.rangeTime P n+P.length+1)+(23+tf+P.length+1)+tt+2,?_,?_⟩
  · have run := Eval.letE rangeCall (Eval.letE filterCall et)
    simpa only [b3FindBody20,b3Find20,find_filter_head20,found,vs,Nat.add_assoc] using run
  · simp only [vs,List.length_finRange] at hF
    unfold b3FindTime20
    omega

def b3ScanProgram20 : Program := dest3Program20++[(9329,b3EligibleBody20),(9330,b3FilterBody20),(9331,b3FindBody20)]

theorem b3_scan_code20 : ServesCode20 b3ScanProgram20 := by constructor <;> rfl

theorem b3_find_closed_eval20 {n : Nat} (G : EGraph n) (s : State n)
    (hs : s.length≤3*n) (he : G.edges.length≤n*n) (E : Nat) :
    BoundedRun b3ScanProgram20 [edgesVal G,stateVal s,.nat E,.nat n] b3FindBody20
      (vertexOptionVal15 (b3Find20 G s E)) (b3FindTime20 b3ScanProgram20 n s.length E) :=
  b3_find_execution20 b3ScanProgram20 b3_scan_code20 rfl rfl rfl rfl rfl rfl rfl rfl G s hs he E

theorem b3_find_time_polynomial20 (P : Program) (n L E : Nat) (hL : L≤3*n) :
    b3FindTime20 P n L E≤10000000000000000000000*(P.length+1)*(n+E.size+7)^14 := by
  have range := Arithmetic.rangeTime_bound P n
  have tern := ternaryTime_polynomial15 P n
  have dest := dest3_count_time_polynomial20 P n L hL
  have formula : b3FindTime20 P n L E=Arithmetic.rangeTime P n+
      (ternaryTime15 P n+dest3CountTime20 P n L+thresholdTariff15 n E+6*P.length+200)*(5*n+1)+2*P.length+100 := by
    unfold b3FindTime20 b3FilterTime20 b3EligibleTime20 loopFactor
    ring
  rw [formula]
  calc
    _≤(n+1)^2*(3*P.length+50+2*Arithmetic.scalarCeiling n)+
      (1000000*(P.length+1)*(n+5)^5+10000000000000000000*(P.length+1)*(n+5)^12+
        thresholdTariff15 n E+6*P.length+200)*(5*n+1)+2*P.length+100 := by gcongr
    _≤10000000000000000000000*(P.length+1)*(n+E.size+7)^14 := by
      unfold Arithmetic.scalarCeiling thresholdTariff15
      generalize P.length=k
      generalize E.size=e
      ring_nf
      omega

end SmallDiameterColoring.D3C65.Ordinary20
