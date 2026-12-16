import SmallDiameterColoring.C65OrdinaryColor20

namespace SmallDiameterColoring.D3C65.Ordinary20
open Exec D3 SIM14 SIM14.Propagation SIM14.Family15
set_option maxRecDepth 10000
set_option maxHeartbeats 3000000

def hitTargetBody20 : Expr := .call 9306 [contextField 0,contextField 1,contextField 2,contextField 3,.var 0,contextField 4]
def hitTargetFilterBody20 : Expr := filterLoopBody 9319 9318

def hitTargetFilterTime20 (p : Program) (n L k : Nat) : Nat := loopFactor p (hit3Time20 p n L+p.length+34)*(5*k+1)

theorem hit_target_execution20 {n : Nat} (p : Program) (code : ServesCode20 p)
    (G : EGraph n) (s : State n) (hs : s.length≤3*n) (he : G.edges.length≤n*n) (v : Fin n) (c : Color) (u : Fin n) :
    BoundedRun p [.nat u.val,targetContext20 G s v c] hitTargetBody20
      (boolVal (decide (Hit3 G s v c u))) (hit3Time20 p n s.length+p.length+34) := by
  let env := [.nat u.val,targetContext20 G s v c]
  obtain ⟨t,ht,hT⟩ := hit3_execution20 p code.h0 code.h14 code.h20 code.h25
    code.hFav code.hB3 code.hPair code.hY code.hX code.hOuter code.h100 code.h101 G s hs he v c u
  have args : Evals p env [contextField 0,contextField 1,contextField 2,contextField 3,.var 0,contextField 4]
      [edgesVal G,stateVal s,.nat v.val,.nat c.val,.nat u.val,.nat n] 33 := Evals.cons (Eval.fst (Eval.var rfl)) (Evals.cons (Eval.fst (Eval.snd (Eval.var rfl))) (Evals.cons (Eval.fst (Eval.snd (Eval.snd (Eval.var rfl)))) (Evals.cons (Eval.fst (Eval.snd (Eval.snd (Eval.snd (Eval.var rfl))))) (Evals.cons (Eval.var rfl) (Evals.cons (Eval.fst (Eval.snd (Eval.snd (Eval.snd (Eval.snd (Eval.var rfl)))))) (Evals.nil env))))))
  exact ⟨33+t+p.length+1,Eval.call args code.hHit ht,by omega⟩

theorem hit_target_filter_execution20 {n : Nat} (p : Program) (code : ServesCode20 p)
    (ha : lookup p 9318=some hitTargetBody20) (hf : lookup p 9319=some hitTargetFilterBody20)
    (G : EGraph n) (s : State n) (hs : s.length≤3*n) (he : G.edges.length≤n*n)
    (v : Fin n) (c : Color) (targets : List (Fin n)) :
    BoundedRun p [listVal (targets.map fun u => .nat u.val),targetContext20 G s v c] hitTargetFilterBody20
      (listVal ((targets.filter (fun u => decide (Hit3 G s v c u))).map fun u => .nat u.val))
      (hitTargetFilterTime20 p n s.length targets.length) := by
  let f := fun u : Fin n => (decide (Hit3 G s v c u),1)
  obtain ⟨t,ht,hT⟩ := filter_loop_execution p 9319 9318 hitTargetBody20 hf ha
    (fun u : Fin n => Value.nat u.val) f targets (targetContext20 G s v c) (hit3Time20 p n s.length+p.length+34)
    (fun u _ => by simpa only [f,Nat.mul_one] using hit_target_execution20 p code G s hs he v c u)
  have count := Costed.filterM_bound f targets 1 (by intro u hu;rfl)
  refine ⟨t,?_,?_⟩
  · simpa only [hitTargetFilterBody20,Costed.filterM_value,f] using ht
  · exact hT.trans (Nat.mul_le_mul_left _ (by omega : (Costed.filterM f targets).2≤5*targets.length+1))

def hitTargetCountBody20 : Expr := .letE (.call 9319 [.var 4,exprList [.var 0,.var 1,.var 2,.var 3,.var 5]]) (.call 287 [.var 0])

def hitTargetCount20 {n : Nat} (G : EGraph n) (s : State n) (v : Fin n) (c : Color) (targets : List (Fin n)) : Nat :=
  (targets.filter (fun u => decide (Hit3 G s v c u))).length

def hitTargetCountTime20 (p : Program) (n L k : Nat) : Nat :=
  hitTargetFilterTime20 p n L k+lengthFactor p k*(k+1)+2*p.length+40

theorem hit_target_count_execution20 {n : Nat} (p : Program) (code : ServesCode20 p)
    (ha : lookup p 9318=some hitTargetBody20) (hf : lookup p 9319=some hitTargetFilterBody20)
    (hlength : lookup p 287=some lengthBody)
    (G : EGraph n) (s : State n) (hs : s.length≤3*n) (he : G.edges.length≤n*n)
    (v : Fin n) (c : Color) (targets : List (Fin n)) :
    BoundedRun p [edgesVal G,stateVal s,.nat v.val,.nat c.val,listVal (targets.map fun u => .nat u.val),.nat n]
      hitTargetCountBody20 (.nat (hitTargetCount20 G s v c targets)) (hitTargetCountTime20 p n s.length targets.length) := by
  let env := [edgesVal G,stateVal s,.nat v.val,.nat c.val,listVal (targets.map fun u => .nat u.val),.nat n]
  let found := targets.filter (fun u => decide (Hit3 G s v c u))
  obtain ⟨tf,ef,hF⟩ := hit_target_filter_execution20 p code ha hf G s hs he v c targets
  have args : Evals p env [.var 4,exprList [.var 0,.var 1,.var 2,.var 3,.var 5]]
      [listVal (targets.map fun u => .nat u.val),targetContext20 G s v c] 30 :=
    Evals.cons (Eval.var rfl) (Evals.cons (Eval.pair (Eval.var rfl) (Eval.pair (Eval.var rfl)
      (Eval.pair (Eval.var rfl) (Eval.pair (Eval.var rfl) (Eval.pair (Eval.var rfl) (Eval.nil env)))))) (Evals.nil env))
  have callF := Eval.call args hf ef
  let env1 := listVal (found.map fun u => Value.nat u.val)::env
  have lengthRun := length_body_execution p hlength (found.map fun u => Value.nat u.val)
  have callL : Eval p env1 (.call 287 [.var 0]) (.nat found.length) (3+lengthTime p (found.map fun u => Value.nat u.val).length+p.length+1) := by
    have raw := Eval.call (Evals.cons (Eval.var (show env1[0]?=some (listVal (found.map fun u => Value.nat u.val)) from rfl)) (Evals.nil env1)) hlength lengthRun
    simpa only [List.length_map] using raw
  have len : found.length≤targets.length := List.length_filter_le _ _
  have paidLength : lengthTime p (found.map fun u => Value.nat u.val).length≤lengthFactor p targets.length*(targets.length+1) := by
    apply (lengthTime_bound p _).trans
    simp only [List.length_map]
    unfold lengthFactor Arithmetic.scalarCeiling
    gcongr
  refine ⟨(30+tf+p.length+1)+(3+lengthTime p (found.map fun u => Value.nat u.val).length+p.length+1)+1,?_,?_⟩
  · simpa only [hitTargetCountBody20,hitTargetCount20,found] using Eval.letE callF callL
  · unfold hitTargetCountTime20
    omega

def hits3Body20 : Expr := .letE (.call 101 [.var 4])
  (.call 9320 [.var 1,.var 2,.var 3,.var 4,.var 0,.var 5])

def hits3Time20 (p : Program) (n L : Nat) : Nat := Arithmetic.rangeTime p n+hitTargetCountTime20 p n L n+2*p.length+40

def b3CountsProgram20 : Program := colorProgram20++
  [(9318,hitTargetBody20),(9319,hitTargetFilterBody20),(9320,hitTargetCountBody20),(9321,hits3Body20)]

theorem hits3_execution20 {n : Nat} (p : Program) (code : ServesCode20 p)
    (ha : lookup p 9318=some hitTargetBody20) (hf : lookup p 9319=some hitTargetFilterBody20)
    (hlength : lookup p 287=some lengthBody) (hc : lookup p 9320=some hitTargetCountBody20)
    (G : EGraph n) (s : State n) (hs : s.length≤3*n) (he : G.edges.length≤n*n) (v : Fin n) (c : Color) :
    BoundedRun p [edgesVal G,stateVal s,.nat v.val,.nat c.val,.nat n] hits3Body20
      (.nat (hits3 G s v c)) (hits3Time20 p n s.length) := by
  let env := [edgesVal G,stateVal s,.nat v.val,.nat c.val,.nat n]
  let vs := List.finRange n
  let env1 := listVal (vs.map fun u => Value.nat u.val)::env
  have range := Arithmetic.range_body_execution p code.h100 code.h101 n
  have rangeCall : Eval p env (.call 101 [.var 4]) (listVal (vs.map fun u => Value.nat u.val)) (7+Arithmetic.rangeTime p n+p.length+1) := by
    have raw := Eval.call (Evals.cons (Eval.var (show env[4]?=some (.nat n) from rfl)) (Evals.nil env)) code.h101 range
    simpa only [vs,←List.map_coe_finRange n,List.map_map,Function.comp_def] using raw
  obtain ⟨tf,ef,hF⟩ := hit_target_count_execution20 p code ha hf hlength G s hs he v c vs
  have args : Evals p env1 [.var 1,.var 2,.var 3,.var 4,.var 0,.var 5]
      [edgesVal G,stateVal s,.nat v.val,.nat c.val,listVal (vs.map fun u => .nat u.val),.nat n] 28 :=
    Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl)
      (Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl) (Evals.nil env1))))))
  have countCall := Eval.call args hc ef
  refine ⟨(7+Arithmetic.rangeTime p n+p.length+1)+(28+tf+p.length+1)+1,?_,?_⟩
  · simpa only [hits3Body20,hitTargetCount20,hits3,List.countP_eq_length_filter,vs] using Eval.letE rangeCall countCall
  · simp only [vs,List.length_finRange] at hF
    unfold hits3Time20
    omega

theorem b3_counts_code20 : ServesCode20 b3CountsProgram20 := by constructor <;> rfl

theorem concrete_hits3_execution20 {n : Nat} (G : EGraph n) (s : State n)
    (hs : s.length≤3*n) (he : G.edges.length≤n*n) (v : Fin n) (c : Color) :
    BoundedRun b3CountsProgram20 [edgesVal G,stateVal s,.nat v.val,.nat c.val,.nat n] hits3Body20
      (.nat (hits3 G s v c)) (hits3Time20 b3CountsProgram20 n s.length) :=
  hits3_execution20 b3CountsProgram20 b3_counts_code20 rfl rfl rfl rfl G s hs he v c

end SmallDiameterColoring.D3C65.Ordinary20
