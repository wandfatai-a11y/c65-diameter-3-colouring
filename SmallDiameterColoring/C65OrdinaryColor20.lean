import SmallDiameterColoring.C65OrdinaryServes20
import SmallDiameterColoring.C65SamplingTargets19
import SmallDiameterColoring.SampleUnionProgram15

namespace SmallDiameterColoring.D3C65.Ordinary20
open Exec D3 SIM14 SIM14.Propagation SIM14.Family15
set_option maxRecDepth 10000
set_option maxHeartbeats 3000000

-- Proof fields describe static code already present in the finite catalog.
structure ServesCode20 (p : Program) : Prop where
  h0 : lookup p 0=some memPairBody
  h14 : lookup p 14=some muScanBody
  h20 : lookup p 20=some ternaryBody15
  h25 : lookup p 25=some binaryBody15
  h26 : lookup p 26=some pathBody15
  h100 : lookup p 100=some Arithmetic.appendBody
  h101 : lookup p 101=some Arithmetic.rangeBody
  hFav : lookup p 9300=some favorableBody20
  hB3 : lookup p 9301=some binary3Body20
  hPair : lookup p 9302=some hitPairBody20
  hY : lookup p 9303=some hitYFilterBody20
  hX : lookup p 9304=some hitXBody20
  hOuter : lookup p 9305=some hitXFilterBody20
  hHit : lookup p 9306=some hit3Body20
  hPair2 : lookup p 9309=some servesPairBody20
  hFilter2 : lookup p 9310=some servesFilterBody20
  hTwo : lookup p 9311=some servesTwoBody20
  hServes : lookup p 9312=some servesBody20

def targetContext20 {n : Nat} (G : EGraph n) (s : State n) (v : Fin n) (c : Color) : Value :=
  listVal [edgesVal G,stateVal s,.nat v.val,.nat c.val,.nat n]

def targetServesBody20 : Expr := .call 9312 [contextField 0,contextField 1,contextField 2,contextField 3,.var 0,contextField 4]
def targetFilterBody20 : Expr := filterLoopBody 9314 9313

def targetFilterTime20 (p : Program) (n L k : Nat) : Nat := loopFactor p (servesTime20 p n L+p.length+34)*(5*k+1)

theorem target_serves_execution20 {n : Nat} (p : Program) (code : ServesCode20 p)
    (G : EGraph n) (s : State n) (hs : s.length≤3*n) (he : G.edges.length≤n*n) (v : Fin n) (c : Color) (u : Fin n) :
    BoundedRun p [.nat u.val,targetContext20 G s v c] targetServesBody20
      (boolVal (decide (Collective.Serves G s v c u))) (servesTime20 p n s.length+p.length+34) := by
  let env := [.nat u.val,targetContext20 G s v c]
  obtain ⟨t,ht,hT⟩ := serves_execution20 p code.h0 code.h14 code.h20 code.h25 code.h26 code.h100 code.h101
    code.hFav code.hB3 code.hPair code.hY code.hX code.hOuter code.hHit code.hPair2 code.hFilter2 code.hTwo G s hs he v c u
  have args : Evals p env [contextField 0,contextField 1,contextField 2,contextField 3,.var 0,contextField 4]
      [edgesVal G,stateVal s,.nat v.val,.nat c.val,.nat u.val,.nat n] 33 := Evals.cons (Eval.fst (Eval.var rfl)) (Evals.cons (Eval.fst (Eval.snd (Eval.var rfl))) (Evals.cons (Eval.fst (Eval.snd (Eval.snd (Eval.var rfl)))) (Evals.cons (Eval.fst (Eval.snd (Eval.snd (Eval.snd (Eval.var rfl))))) (Evals.cons (Eval.var rfl) (Evals.cons (Eval.fst (Eval.snd (Eval.snd (Eval.snd (Eval.snd (Eval.var rfl)))))) (Evals.nil env))))))
  exact ⟨33+t+p.length+1,Eval.call args code.hServes ht,by omega⟩

theorem target_filter_execution20 {n : Nat} (p : Program) (code : ServesCode20 p)
    (ha : lookup p 9313=some targetServesBody20) (hf : lookup p 9314=some targetFilterBody20)
    (G : EGraph n) (s : State n) (hs : s.length≤3*n) (he : G.edges.length≤n*n)
    (v : Fin n) (c : Color) (targets : List (Fin n)) :
    BoundedRun p [listVal (targets.map fun u => .nat u.val),targetContext20 G s v c] targetFilterBody20
      (listVal ((targets.filter (fun u => decide (Collective.Serves G s v c u))).map fun u => .nat u.val))
      (targetFilterTime20 p n s.length targets.length) := by
  let f := fun u : Fin n => (decide (Collective.Serves G s v c u),1)
  obtain ⟨t,ht,hT⟩ := filter_loop_execution p 9314 9313 targetServesBody20 hf ha
    (fun u : Fin n => Value.nat u.val) f targets (targetContext20 G s v c) (servesTime20 p n s.length+p.length+34)
    (fun u _ => by simpa only [f,Nat.mul_one] using target_serves_execution20 p code G s hs he v c u)
  have count := Costed.filterM_bound f targets 1 (by intro u hu;rfl)
  refine ⟨t,?_,?_⟩
  · simpa only [targetFilterBody20,Costed.filterM_value,f] using ht
  · exact hT.trans (Nat.mul_le_mul_left _ (by omega : (Costed.filterM f targets).2≤5*targets.length+1))

def targetCountBody20 : Expr := .letE (.call 9314 [.var 4,exprList [.var 0,.var 1,.var 2,.var 3,.var 5]]) (.call 287 [.var 0])

def targetCount20 {n : Nat} (G : EGraph n) (s : State n) (v : Fin n) (c : Color) (targets : List (Fin n)) : Nat :=
  (targets.filter (fun u => decide (Collective.Serves G s v c u))).length

def targetCountTime20 (p : Program) (n L k : Nat) : Nat :=
  targetFilterTime20 p n L k+lengthFactor p k*(k+1)+2*p.length+40

theorem target_count_execution20 {n : Nat} (p : Program) (code : ServesCode20 p)
    (ha : lookup p 9313=some targetServesBody20) (hf : lookup p 9314=some targetFilterBody20)
    (hlength : lookup p 287=some lengthBody)
    (G : EGraph n) (s : State n) (hs : s.length≤3*n) (he : G.edges.length≤n*n)
    (v : Fin n) (c : Color) (targets : List (Fin n)) :
    BoundedRun p [edgesVal G,stateVal s,.nat v.val,.nat c.val,listVal (targets.map fun u => .nat u.val),.nat n]
      targetCountBody20 (.nat (targetCount20 G s v c targets)) (targetCountTime20 p n s.length targets.length) := by
  let env := [edgesVal G,stateVal s,.nat v.val,.nat c.val,listVal (targets.map fun u => .nat u.val),.nat n]
  let found := targets.filter (fun u => decide (Collective.Serves G s v c u))
  obtain ⟨tf,ef,hF⟩ := target_filter_execution20 p code ha hf G s hs he v c targets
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
  · simpa only [targetCountBody20,targetCount20,found] using Eval.letE callF callL
  · unfold targetCountTime20
    omega

theorem target_count_source20 {n : Nat} (G : EGraph n) (s : State n) (v : Fin n) (c : Color) (targets : List (Fin n)) :
    (SamplingCost19.servesCount19 G s v c targets).1=targetCount20 G s v c targets := by
  simp only [SamplingCost19.servesCount19,SamplingCost19.length_value19,Costed.filterM_value,Ordinary19.serves_value19,targetCount20]

def chooseColorBody20 : Expr :=
  .letE (.call 9315 [.var 0,.var 1,.var 2,.lit 0,.var 3,.var 4])
    (.letE (.call 9315 [.var 1,.var 2,.var 3,.lit 1,.var 4,.var 5])
      (.letE (.call 9315 [.var 2,.var 3,.var 4,.lit 2,.var 5,.var 6])
        (.call 9317 [.var 0,.var 1,.var 2,.var 3,.var 4,.var 5,.var 7])))

def chooseColorTime20 (p : Program) (n L k : Nat) : Nat :=
  3*targetCountTime20 p n L k+3*Arithmetic.scalarCeiling (n+3)+4*p.length+500

theorem choose_color_source20 {n : Nat} (G : EGraph n) (s : State n) (v : Fin n) (targets : List (Fin n)) :
    (SamplingCost19.chooseColor19 G s v targets).1.val=
      (if targetCount20 G s v 1 targets≤targetCount20 G s v 0 targets ∧
          targetCount20 G s v 2 targets≤targetCount20 G s v 0 targets then 0
       else if targetCount20 G s v 2 targets≤targetCount20 G s v 1 targets then 1 else 2) := by
  simp [SamplingCost19.chooseColor19,target_count_source20,SamplingCost19.le19,Bool.and_eq_true]
  split_ifs <;> rfl

theorem choose_color_execution20 {n : Nat} (p : Program) (code : ServesCode20 p)
    (ha : lookup p 9313=some targetServesBody20) (hf : lookup p 9314=some targetFilterBody20)
    (hlength : lookup p 287=some lengthBody) (hc : lookup p 9315=some targetCountBody20)
    (hbest : lookup p 9317=some bestChecks15)
    (G : EGraph n) (s : State n) (hs : s.length≤3*n) (he : G.edges.length≤n*n)
    (v : Fin n) (targets : List (Fin n)) (hlen : targets.length≤n) :
    BoundedRun p [edgesVal G,stateVal s,.nat v.val,listVal (targets.map fun u => .nat u.val),.nat n]
      chooseColorBody20 (.nat (SamplingCost19.chooseColor19 G s v targets).1.val)
      (chooseColorTime20 p n s.length targets.length) := by
  let a := targetCount20 G s v 0 targets
  let b := targetCount20 G s v 1 targets
  let c := targetCount20 G s v 2 targets
  let env := [edgesVal G,stateVal s,.nat v.val,listVal (targets.map fun u => Value.nat u.val),.nat n]
  let envA := Value.nat a::env
  let envB := Value.nat b::envA
  let envC := Value.nat c::envB
  obtain ⟨ta,ea,hA⟩ := target_count_execution20 p code ha hf hlength G s hs he v 0 targets
  obtain ⟨tb,eb,hB⟩ := target_count_execution20 p code ha hf hlength G s hs he v 1 targets
  obtain ⟨tc,ec,hC⟩ := target_count_execution20 p code ha hf hlength G s hs he v 2 targets
  have argsA := Evals.cons (Eval.var (p:=p) (show env[0]?=some (edgesVal G) from rfl)) (Evals.cons (Eval.var (p:=p) (show env[1]?=some (stateVal s) from rfl)) (Evals.cons (Eval.var (p:=p) (show env[2]?=some (.nat v.val) from rfl)) (Evals.cons (Eval.lit (p:=p) env 0) (Evals.cons (Eval.var (p:=p) (show env[3]?=some (listVal (targets.map fun u => Value.nat u.val)) from rfl)) (Evals.cons (Eval.var (p:=p) (show env[4]?=some (.nat n) from rfl)) (Evals.nil env))))))
  have argsB := Evals.cons (Eval.var (p:=p) (show envA[1]?=some (edgesVal G) from rfl)) (Evals.cons (Eval.var (p:=p) (show envA[2]?=some (stateVal s) from rfl)) (Evals.cons (Eval.var (p:=p) (show envA[3]?=some (.nat v.val) from rfl)) (Evals.cons (Eval.lit (p:=p) envA 1) (Evals.cons (Eval.var (p:=p) (show envA[4]?=some (listVal (targets.map fun u => Value.nat u.val)) from rfl)) (Evals.cons (Eval.var (p:=p) (show envA[5]?=some (.nat n) from rfl)) (Evals.nil envA))))))
  have argsC := Evals.cons (Eval.var (p:=p) (show envB[2]?=some (edgesVal G) from rfl)) (Evals.cons (Eval.var (p:=p) (show envB[3]?=some (stateVal s) from rfl)) (Evals.cons (Eval.var (p:=p) (show envB[4]?=some (.nat v.val) from rfl)) (Evals.cons (Eval.lit (p:=p) envB 2) (Evals.cons (Eval.var (p:=p) (show envB[5]?=some (listVal (targets.map fun u => Value.nat u.val)) from rfl)) (Evals.cons (Eval.var (p:=p) (show envB[6]?=some (.nat n) from rfl)) (Evals.nil envB))))))
  have callA : BoundedRun p env (.call 9315 [.var 0,.var 1,.var 2,.lit 0,.var 3,.var 4]) (.nat a)
      (targetCountTime20 p n s.length targets.length+p.length+40) := by
    refine ⟨_,Eval.call argsA hc ea,?_⟩
    simp only [Nat.size_zero]
    omega
  have callB : BoundedRun p envA (.call 9315 [.var 1,.var 2,.var 3,.lit 1,.var 4,.var 5]) (.nat b)
      (targetCountTime20 p n s.length targets.length+p.length+40) := by
    refine ⟨_,Eval.call argsB hc eb,?_⟩
    simp only [Nat.size_one]
    omega
  have callC : BoundedRun p envB (.call 9315 [.var 2,.var 3,.var 4,.lit 2,.var 5,.var 6]) (.nat c)
      (targetCountTime20 p n s.length targets.length+p.length+40) := by
    refine ⟨_,Eval.call argsC hc ec,?_⟩
    have size : Nat.size 2≤2 := Nat.size_le.mpr (by decide)
    omega
  have bound (color : Color) : targetCount20 G s v color targets≤n :=
    (List.length_filter_le _ _).trans hlen
  obtain ⟨td,ed,hD⟩ := best_checks_execution15 p n a b c (bound 0) (bound 1) (bound 2) (edgesVal G) (stateVal s) v.val
  have argsD : Evals p envC [.var 0,.var 1,.var 2,.var 3,.var 4,.var 5,.var 7]
      [.nat c,.nat b,.nat a,edgesVal G,stateVal s,.nat v.val,.nat n] 37 :=
    Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl)
      (Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl)
        (Evals.cons (Eval.var rfl) (Evals.nil envC)))))))
  have callD : BoundedRun p envC (.call 9317 [.var 0,.var 1,.var 2,.var 3,.var 4,.var 5,.var 7])
      (.nat (if b≤a ∧ c≤a then 0 else if c≤b then 1 else 2)) (3*Arithmetic.scalarCeiling (n+3)+p.length+138) :=
    ⟨37+td+p.length+1,Eval.call argsD hbest ed,by omega⟩
  obtain ⟨uA,rA,kA⟩ := callA
  obtain ⟨uB,rB,kB⟩ := callB
  obtain ⟨uC,rC,kC⟩ := callC
  obtain ⟨uD,rD,kD⟩ := callD
  refine ⟨uA+(uB+(uC+uD+1)+1)+1,?_,?_⟩
  · have run := Eval.letE rA (Eval.letE rB (Eval.letE rC rD))
    simpa only [chooseColorBody20,choose_color_source20,a,b,c] using run
  · unfold chooseColorTime20
    omega

def colorProgram20 : Program := servesProgram20++
  [(287,lengthBody),(9313,targetServesBody20),(9314,targetFilterBody20),(9315,targetCountBody20),
   (9316,chooseColorBody20),(9317,bestChecks15)]

theorem color_code20 : ServesCode20 colorProgram20 := by constructor <;> rfl

theorem concrete_choose_color_execution20 {n : Nat} (G : EGraph n) (s : State n)
    (hs : s.length≤3*n) (he : G.edges.length≤n*n) (v : Fin n) (targets : List (Fin n)) (hlen : targets.length≤n) :
    BoundedRun colorProgram20 [edgesVal G,stateVal s,.nat v.val,listVal (targets.map fun u => .nat u.val),.nat n]
      chooseColorBody20 (.nat (SamplingCost19.chooseColor19 G s v targets).1.val)
      (chooseColorTime20 colorProgram20 n s.length targets.length) :=
  choose_color_execution20 colorProgram20 color_code20 rfl rfl rfl rfl rfl G s hs he v targets hlen

theorem choose_color_time_polynomial20 (p : Program) (n L k : Nat) (hL : L≤3*n) (hk : k≤n) :
    chooseColorTime20 p n L k≤1000000000000000000*(p.length+1)*(n+5)^12 := by
  have serves := serves_time_polynomial20 p n L hL
  have length : lengthFactor p k≤lengthFactor p n := by
    unfold lengthFactor Arithmetic.scalarCeiling
    gcongr
  have formula : chooseColorTime20 p n L k=
      3*(servesTime20 p n L+5*p.length+134)*(5*k+1)+3*lengthFactor p k*(k+1)+
      3*Arithmetic.scalarCeiling (n+3)+10*p.length+620 := by
    unfold chooseColorTime20 targetCountTime20 targetFilterTime20 loopFactor
    ring
  rw [formula]
  calc
    _≤3*(10000000000000000*(p.length+1)*(n+5)^10+5*p.length+134)*(5*n+1)+
      3*lengthFactor p n*(n+1)+3*Arithmetic.scalarCeiling (n+3)+10*p.length+620 := by gcongr
    _≤1000000000000000000*(p.length+1)*(n+5)^12 := by
      unfold lengthFactor Arithmetic.scalarCeiling
      generalize p.length=P
      ring_nf
      omega

theorem concrete_choose_color_polynomial_eval20 {n : Nat} (G : EGraph n) (s : State n)
    (hs : s.length≤3*n) (he : G.edges.length≤n*n) (v : Fin n) (targets : List (Fin n)) (hlen : targets.length≤n) :
    ∃ticks, Eval colorProgram20 [edgesVal G,stateVal s,.nat v.val,listVal (targets.map fun u => .nat u.val),.nat n]
      chooseColorBody20 (.nat (SamplingCost19.chooseColor19 G s v targets).1.val) ticks ∧
      ticks≤1000000000000000000*(colorProgram20.length+1)*(n+5)^12 := by
  obtain ⟨t,ht,hT⟩ := concrete_choose_color_execution20 G s hs he v targets hlen
  exact ⟨t,ht,hT.trans (choose_color_time_polynomial20 _ _ _ _ hs hlen)⟩

theorem source_choose_color_execution20 {n : Nat} (G : EGraph n) (s : State n)
    (hs : s.length≤3*n) (he : G.edges.length≤n*n) (v : Fin n) (targets : List (Fin n))
    (nd : targets.Nodup) (hlen : targets.length≤n) :
    ∃ticks, Eval colorProgram20 [edgesVal G,stateVal s,.nat v.val,listVal (targets.map fun u => .nat u.val),.nat n]
      chooseColorBody20 (.nat (Collective.chooseColor G s v targets.toFinset).val) ticks ∧
      ticks≤1000000000000000000*(colorProgram20.length+1)*(n+5)^12 := by
  simpa only [SamplingCost19.choose_color_value19 G s v targets nd] using
    concrete_choose_color_polynomial_eval20 G s hs he v targets hlen

end SmallDiameterColoring.D3C65.Ordinary20
