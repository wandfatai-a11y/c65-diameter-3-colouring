import SmallDiameterColoring.C65SamplingLive20

namespace SmallDiameterColoring.D3C65.SamplingRAM20
open Exec D3 SIM14 SIM14.Propagation SIM14.Family15 SamplingCost19
open SmallDiameterColoring.C65.Geometry17
set_option maxRecDepth 10000
set_option maxHeartbeats 3000000

-- A row and finite context [domains, source vertex, proposed target].
def targetTestContext20 {n : Nat} (s : State n) (v u : Fin n) : Value := listVal [stateVal s,.nat v.val,.nat u.val]

def targetTestBody20 : Expr :=
  .letE (.call 9400 [.fst (.var 1),.fst (.snd (.snd (.fst (.var 0))))])
    (.letE (.ite (.var 0) (.fst (.snd (.snd (.fst (.var 1)))))
      (.fst (.snd (.snd (.snd (.fst (.var 1)))))))
      (andExpr (.bin .eq (.fst (.fst (.var 2))) (.fst (.snd (.var 3))))
        (.bin .eq (.var 0) (.fst (.snd (.snd (.var 3)))))))

def targetTestFactor20 (P : Program) (n : Nat) : Nat := ternaryFactor20 P n+3*P.length+200

theorem target_test_eval20 {n : Nat} (P : Program) (h0 : lookup P 0=some memPairBody)
    (h9400 : lookup P 9400=some Ordinary19.ternaryBody19) (s : State n) (v u : Fin n) (row : Route n×Nat) :
    BoundedRun P [rowVal20 row,targetTestContext20 s v u] targetTestBody20
      (boolVal (targetTest19 s v u row).1) (targetTestFactor20 P n*(targetTest19 s v u row).2) := by
  let middle := (ternary19 s row.1.b).1
  let target : Fin n := if middle then row.1.b else row.1.w
  let env := [rowVal20 row,targetTestContext20 s v u]
  let env1 := boolVal middle::env
  let env2 := Value.nat target.val::env1
  obtain ⟨tm,em,hM⟩ := ternary_eval20 P h0 s row.1.b
  have argsM : Evals P env [.fst (.var 1),.fst (.snd (.snd (.fst (.var 0))))]
      [stateVal s,.nat row.1.b.val] 11 :=
    Evals.cons (Eval.fst (Eval.var rfl)) (Evals.cons (Eval.fst (Eval.snd (Eval.snd (Eval.fst (Eval.var rfl))))) (Evals.nil env))
  have callM := Eval.call argsM h9400 em
  have choose : ∃tt,Eval P env1 (.ite (.var 0) (.fst (.snd (.snd (.fst (.var 1)))))
      (.fst (.snd (.snd (.snd (.fst (.var 1))))))) (.nat target.val) tt ∧ tt≤10 := by
    cases h : middle with
    | false =>
      have cond : Eval P env1 (.var 0) (.nat 0) 1 := by simp only [env1,h,boolVal];exact Eval.var rfl
      have selected : Eval P env1 (.fst (.snd (.snd (.snd (.fst (.var 1)))))) (.nat row.1.w.val) 7 :=
        Eval.fst (Eval.snd (Eval.snd (Eval.snd (Eval.fst (Eval.var rfl)))))
      refine ⟨9,?_,by omega⟩
      simpa only [target,h,Bool.false_eq_true,ite_false] using Eval.ite_zero cond selected
    | true =>
      have cond : Eval P env1 (.var 0) (.nat 1) 1 := by simp only [env1,h,boolVal];exact Eval.var rfl
      have selected : Eval P env1 (.fst (.snd (.snd (.fst (.var 1))))) (.nat row.1.b.val) 6 :=
        Eval.fst (Eval.snd (Eval.snd (Eval.fst (Eval.var rfl))))
      refine ⟨1+6+(1:Nat).size+1,?_,by norm_num⟩
      simpa only [target,h,ite_true] using Eval.ite_pos (by decide : (1:Nat)≠0) cond selected
  obtain ⟨tt,et,hT⟩ := choose
  have source : BoundedRun P env2 (.bin .eq (.fst (.fst (.var 2))) (.fst (.snd (.var 3))))
      (boolVal (eq19 row.1.v.val v.val).1) (3*(eq19 row.1.v.val v.val).2) := by
    refine ⟨11+scalarCost .eq row.1.v.val v.val,?_,?_⟩
    · simpa [eq19,boolVal,evalOp] using Eval.bin .eq
        (Eval.fst (Eval.fst (Eval.var (p:=P) (show env2[2]?=some (rowVal20 row) from rfl))))
        (Eval.fst (Eval.snd (Eval.var (show env2[3]?=some (targetTestContext20 s v u) from rfl))))
    · dsimp only [eq19];omega
  have destination : BoundedRun P env2 (.bin .eq (.var 0) (.fst (.snd (.snd (.var 3)))))
      (boolVal (eq19 target.val u.val).1) (2*(eq19 target.val u.val).2) := by
    refine ⟨8+scalarCost .eq target.val u.val,?_,?_⟩
    · simpa [eq19,boolVal,evalOp] using Eval.bin .eq
        (Eval.var (p:=P) (show env2[0]?=some (.nat target.val) from rfl))
        (Eval.fst (Eval.snd (Eval.snd (Eval.var (show env2[3]?=some (targetTestContext20 s v u) from rfl)))))
    · dsimp only [eq19];omega
  obtain ⟨tc,ec,hC⟩ := and_eval20 source destination
  refine ⟨(11+tm+P.length+1)+(tt+tc+1)+1,?_,?_⟩
  · simpa only [targetTestBody20,targetTest19,middle,target] using Eval.letE callM (Eval.letE et ec)
  · unfold targetTestFactor20 targetTest19
    dsimp only [middle,target] at *
    nlinarith

def targetAnyBody20 : Expr := .ite (.isnil (.var 0)) (.lit 0)
  (.letE (.call 9450 [.fst (.var 0),.var 1])
    (.ite (.var 0) (.lit 1) (.call 9451 [.snd (.var 1),.var 2])))

def targetAnyFactor20 (P : Program) (n : Nat) : Nat := targetTestFactor20 P n+2*P.length+50

theorem target_any_eval20 {n : Nat} (P : Program) (h0 : lookup P 0=some memPairBody)
    (h9400 : lookup P 9400=some Ordinary19.ternaryBody19)
    (h9450 : lookup P 9450=some targetTestBody20) (h9451 : lookup P 9451=some targetAnyBody20)
    (s : State n) (v u : Fin n) (rows : List (Route n×Nat)) :
    BoundedRun P [rowsVal20 rows,targetTestContext20 s v u] targetAnyBody20
      (boolVal (any19 (targetTest19 s v u) rows).1) (targetAnyFactor20 P n*(any19 (targetTest19 s v u) rows).2) := by
  induction rows with
  | nil =>
    have cond : Eval P [rowsVal20 ([]:List (Route n×Nat)),targetTestContext20 s v u] (.isnil (.var 0)) (.nat 1) 2 := Eval.isnil_nil (Eval.var rfl)
    refine ⟨5,?_,?_⟩
    · simpa [targetAnyBody20,any19,boolVal,Nat.size_one] using Eval.ite_pos (by decide : (1:Nat)≠0) cond (Eval.lit _ 0)
    · simp [any19,targetAnyFactor20,targetTestFactor20]
  | cons row rows ih =>
    let env := [rowsVal20 (row::rows),targetTestContext20 s v u]
    let env1 := boolVal (targetTest19 s v u row).1::env
    obtain ⟨tp,ep,hP⟩ := target_test_eval20 P h0 h9400 s v u row
    obtain ⟨tr,er,hR⟩ := ih
    have argsP : Evals P env [.fst (.var 0),.var 1] [rowVal20 row,targetTestContext20 s v u] 7 :=
      Evals.cons (Eval.fst (Eval.var rfl)) (Evals.cons (Eval.var rfl) (Evals.nil env))
    have callP := Eval.call argsP h9450 ep
    have argsR : Evals P env1 [.snd (.var 1),.var 2] [rowsVal20 rows,targetTestContext20 s v u] 9 :=
      Evals.cons (Eval.snd (Eval.var rfl)) (Evals.cons (Eval.var rfl) (Evals.nil env1))
    have callR := Eval.call argsR h9451 er
    have cond : Eval P env (.isnil (.var 0)) (.nat 0) 2 := Eval.isnil_pair (Eval.var rfl)
    have factor : targetTestFactor20 P n≤targetAnyFactor20 P n := by unfold targetAnyFactor20;omega
    have paid := hP.trans (Nat.mul_le_mul_right (targetTest19 s v u row).2 factor)
    cases h : (targetTest19 s v u row).1 with
    | false =>
      have zero : Eval P env1 (.var 0) (.nat 0) 1 := by simp only [env1,h,boolVal];exact Eval.var rfl
      have body := Eval.ite_zero (yes:=.lit 1) zero callR
      have all := Eval.ite_zero (yes:=.lit 0) cond (Eval.letE callP body)
      refine ⟨2+((7+tp+P.length+1)+(1+(9+tr+P.length+1)+1)+1)+1,?_,?_⟩
      · simpa only [targetAnyBody20,any19,h,Bool.false_eq_true,ite_false] using all
      · simp only [any19,h,Bool.false_eq_true,ite_false]
        unfold targetAnyFactor20 at *
        nlinarith
    | true =>
      have one : Eval P env1 (.var 0) (.nat 1) 1 := by simp only [env1,h,boolVal];exact Eval.var rfl
      have body := Eval.ite_pos (no:=.call 9451 [.snd (.var 1),.var 2]) (by decide : (1:Nat)≠0) one (Eval.lit env1 1)
      have all := Eval.ite_zero (yes:=.lit 0) cond (Eval.letE callP body)
      refine ⟨2+((7+tp+P.length+1)+(1+((1:Nat).size+1)+(1:Nat).size+1)+1)+1,?_,?_⟩
      · simpa only [targetAnyBody20,any19,h,ite_true,boolVal] using all
      · simp only [any19,h,ite_true,Nat.size_one]
        unfold targetAnyFactor20 at *
        nlinarith

private theorem any_positive_targets20 (f : α → Costed.Run Bool) (xs : List α) : 1≤(any19 f xs).2 := by
  cases xs with
  | nil => rfl
  | cons x xs => simp only [any19];split <;> omega

def targetVertexContext20 {n : Nat} (s : State n) (v : Fin n) (rows : List (Route n×Nat)) : Value :=
  listVal [stateVal s,.nat v.val,rowsVal20 rows]

def targetVertexBody20 : Expr := .call 9451 [contextField 2,exprList [contextField 0,contextField 1,.var 0]]

def targetVertexFactor20 (P : Program) (n : Nat) : Nat := targetAnyFactor20 P n+P.length+30

theorem target_vertex_eval20 {n : Nat} (P : Program) (h0 : lookup P 0=some memPairBody)
    (h9400 : lookup P 9400=some Ordinary19.ternaryBody19)
    (h9450 : lookup P 9450=some targetTestBody20) (h9451 : lookup P 9451=some targetAnyBody20)
    (s : State n) (v u : Fin n) (rows : List (Route n×Nat)) :
    BoundedRun P [.nat u.val,targetVertexContext20 s v rows] targetVertexBody20
      (boolVal (any19 (targetTest19 s v u) rows).1) (targetVertexFactor20 P n*(any19 (targetTest19 s v u) rows).2) := by
  let env := [Value.nat u.val,targetVertexContext20 s v rows]
  obtain ⟨t,ht,hT⟩ := target_any_eval20 P h0 h9400 h9450 h9451 s v u rows
  have args : Evals P env [contextField 2,exprList [contextField 0,contextField 1,.var 0]]
      [rowsVal20 rows,targetTestContext20 s v u] 20 :=
    Evals.cons (Eval.fst (Eval.snd (Eval.snd (Eval.var rfl))))
      (Evals.cons (Eval.pair (Eval.fst (Eval.var rfl))
        (Eval.pair (Eval.fst (Eval.snd (Eval.var rfl))) (Eval.pair (Eval.var rfl) (Eval.nil env)))) (Evals.nil env))
  refine ⟨20+t+P.length+1,Eval.call args h9451 ht,?_⟩
  have positive := any_positive_targets20 (targetTest19 s v u) rows
  unfold targetVertexFactor20
  nlinarith

def targetsScanBody20 : Expr := filterLoopBody 9453 9452

def targetsScanFactor20 (P : Program) (n : Nat) : Nat := loopFactor P (targetVertexFactor20 P n)

theorem targets_scan_eval20 {n : Nat} (P : Program) (h0 : lookup P 0=some memPairBody)
    (h9400 : lookup P 9400=some Ordinary19.ternaryBody19)
    (h9450 : lookup P 9450=some targetTestBody20) (h9451 : lookup P 9451=some targetAnyBody20)
    (h9452 : lookup P 9452=some targetVertexBody20) (h9453 : lookup P 9453=some targetsScanBody20)
    (s : State n) (v : Fin n) (rows : List (Route n×Nat)) (vs : List (Fin n)) :
    BoundedRun P [listVal (vs.map fun u => .nat u.val),targetVertexContext20 s v rows] targetsScanBody20
      (listVal ((Costed.filterM (fun u => any19 (targetTest19 s v u) rows) vs).1.map fun u => .nat u.val))
      (targetsScanFactor20 P n*(Costed.filterM (fun u => any19 (targetTest19 s v u) rows) vs).2) :=
  filter_loop_execution P 9453 9452 targetVertexBody20 h9453 h9452 (fun u : Fin n => Value.nat u.val)
    (fun u => any19 (targetTest19 s v u) rows) vs (targetVertexContext20 s v rows) (targetVertexFactor20 P n)
    (by intro u hu;exact target_vertex_eval20 P h0 h9400 h9450 h9451 s v u rows)

def targetsRowsBody20 : Expr := .letE (.call 101 [.var 3])
  (.call 9453 [.var 0,exprList [.var 1,.var 2,.var 3]])

def targetsFactor20 (P : Program) (n : Nat) : Nat := targetsScanFactor20 P n+Arithmetic.rangeTime P n+2*P.length+100

theorem targets_rows_eval20 {n : Nat} (P : Program) (h0 : lookup P 0=some memPairBody)
    (h100 : lookup P 100=some Arithmetic.appendBody) (h101 : lookup P 101=some Arithmetic.rangeBody)
    (h9400 : lookup P 9400=some Ordinary19.ternaryBody19)
    (h9450 : lookup P 9450=some targetTestBody20) (h9451 : lookup P 9451=some targetAnyBody20)
    (h9452 : lookup P 9452=some targetVertexBody20) (h9453 : lookup P 9453=some targetsScanBody20)
    (s : State n) (v : Fin n) (rows : List (Route n×Nat)) :
    BoundedRun P [stateVal s,.nat v.val,rowsVal20 rows,.nat n] targetsRowsBody20
      (listVal ((targetsRows19 s v rows).1.map fun u => .nat u.val))
      (targetsFactor20 P n*(targetsRows19 s v rows).2) := by
  let env := [stateVal s,.nat v.val,rowsVal20 rows,.nat n]
  let vs := List.finRange n
  let env1 := listVal (vs.map fun u => Value.nat u.val)::env
  have range := Arithmetic.range_body_execution P h100 h101 n
  have rangeCall : Eval P env (.call 101 [.var 3]) (listVal (vs.map fun u => Value.nat u.val)) (6+Arithmetic.rangeTime P n+P.length+1) := by
    have raw := Eval.call (Evals.cons (Eval.var (show env[3]?=some (.nat n) from rfl)) (Evals.nil env)) h101 range
    simpa only [vs,←List.map_coe_finRange n,List.map_map,Function.comp_def] using raw
  obtain ⟨tf,ef,hF⟩ := targets_scan_eval20 P h0 h9400 h9450 h9451 h9452 h9453 s v rows vs
  have args : Evals P env1 [.var 0,exprList [.var 1,.var 2,.var 3]]
      [listVal (vs.map fun u => Value.nat u.val),targetVertexContext20 s v rows] 17 :=
    Evals.cons (Eval.var rfl) (Evals.cons (Eval.pair (Eval.var rfl)
      (Eval.pair (Eval.var rfl) (Eval.pair (Eval.var rfl) (Eval.nil env1)))) (Evals.nil env1))
  have scanCall := Eval.call args h9453 ef
  refine ⟨(6+Arithmetic.rangeTime P n+P.length+1)+(17+tf+P.length+1)+1,?_,?_⟩
  · simpa only [targetsRowsBody20,targetsRows19,rangeFin19,vs] using Eval.letE rangeCall scanCall
  · have source : (Costed.filterM (fun u => any19 (targetTest19 s v u) rows) vs).2+1≤(targetsRows19 s v rows).2 := by
      change (Costed.filterM (fun u => any19 (targetTest19 s v u) rows) vs).2+1≤
        (rangeFin19 n).2+(Costed.filterM (fun u => any19 (targetTest19 s v u) rows) vs).2+1
      omega
    apply le_trans _ (Nat.mul_le_mul_left (targetsFactor20 P n) source)
    unfold targetsFactor20
    nlinarith

def targetsEntries20 : Program :=
  [(9450,targetTestBody20),(9451,targetAnyBody20),(9452,targetVertexBody20),(9453,targetsScanBody20),(9454,targetsRowsBody20)]

def targetsProgram20 : Program := samplingProgram20++targetsEntries20

theorem targets_rows_closed_eval20 {n : Nat} (s : State n) (v : Fin n) (rows : List (Route n×Nat)) :
    BoundedRun targetsProgram20 [stateVal s,.nat v.val,rowsVal20 rows,.nat n] targetsRowsBody20
      (listVal ((targetsRows19 s v rows).1.map fun u => .nat u.val))
      (targetsFactor20 targetsProgram20 n*(targetsRows19 s v rows).2) :=
  targets_rows_eval20 targetsProgram20 rfl rfl rfl rfl rfl rfl rfl rfl s v rows

theorem targets_factor_polynomial20 (P : Program) (n : Nat) :
    targetsFactor20 P n≤1000000*(P.length+1)*(n+7)^6 := by
  have range := Arithmetic.rangeTime_bound P n
  have formula : targetsFactor20 P n=Arithmetic.rangeTime P n+ternaryFactor20 P n+12*P.length+480 := by
    unfold targetsFactor20 targetsScanFactor20 targetVertexFactor20 targetAnyFactor20 targetTestFactor20 loopFactor
    omega
  rw [formula]
  calc
    _≤(n+1)^2*(3*P.length+50+2*Arithmetic.scalarCeiling n)+ternaryFactor20 P n+12*P.length+480 := by gcongr
    _≤1000000*(P.length+1)*(n+7)^6 := by
      unfold ternaryFactor20 memFactor eqBudget Arithmetic.scalarCeiling
      generalize P.length=k
      ring_nf
      omega

end SmallDiameterColoring.D3C65.SamplingRAM20
