import SmallDiameterColoring.C65OrdinaryHit20

namespace SmallDiameterColoring.D3C65.Ordinary20
open Exec D3 SIM14 SIM14.Propagation SIM14.Family15
set_option maxRecDepth 10000
set_option maxHeartbeats 3000000

def servesContext20 {n : Nat} (G : EGraph n) (s : State n) (v : Fin n) (c : Color) (u : Fin n) : Value :=
  listVal [edgesVal G,stateVal s,.nat v.val,.nat c.val,.nat u.val,.nat n]

def servesPairBody20 : Expr := andExpr
  (.call 26 [contextField 0,contextField 1,contextField 2,contextField 4,.var 0])
  (.call 0 [.pair (.var 0) (contextField 3),contextField 1])

def servesPairTime20 (p : Program) (n L : Nat) : Nat :=
  pathTime15 p n+memFactor p (n+3)*(L+1)+2*p.length+100

private theorem and_serves_run20 {p : Program} {env : List Value} {a b : Expr} {x y : Bool} {A B : Nat}
    (ha : BoundedRun p env a (boolVal x) A) (hb : BoundedRun p env b (boolVal y) B) :
    BoundedRun p env (andExpr a b) (boolVal (x&&y)) (A+B+3) := by
  obtain ⟨ta,ha,hA⟩ := ha;obtain ⟨tb,hb,hB⟩ := hb
  cases x with
  | false => exact ⟨_,Eval.ite_zero (yes:=b) ha (Eval.lit env 0),by simp;omega⟩
  | true => exact ⟨_,Eval.ite_pos (no:=.lit 0) (by decide) ha hb,by simp;omega⟩

theorem serves_pair_execution20 {n : Nat} (p : Program) (h0 : lookup p 0=some memPairBody)
    (h14 : lookup p 14=some muScanBody) (h20 : lookup p 20=some ternaryBody15)
    (h25 : lookup p 25=some binaryBody15) (h26 : lookup p 26=some pathBody15)
    (G : EGraph n) (s : State n) (hs : s.length≤3*n) (he : G.edges.length≤n*n)
    (v : Fin n) (c : Color) (u a : Fin n) :
    BoundedRun p [.nat a.val,servesContext20 G s v c u] servesPairBody20
      (boolVal (decide (BinaryPath G s v u a ∧ sem s a c))) (servesPairTime20 p n s.length) := by
  let env := [.nat a.val,servesContext20 G s v c u]
  obtain ⟨tp,ep,hP⟩ := path_source_execution15 p h0 h14 h20 h25 G s hs he v u a
  obtain ⟨tm,em,hM⟩ := memPair_body_execution p h0 (indexPair (a,c)) (s.map indexPair) (n+3)
    (by have := a.isLt;have := c.isLt;dsimp only [indexPair];omega)
    (by intro b hb;obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hb;have := b.1.isLt;have := b.2.isLt;dsimp only [indexPair];omega)
  rw [memC_indexPair] at em hM
  have argsP : Evals p env [contextField 0,contextField 1,contextField 2,contextField 4,.var 0]
      [edgesVal G,stateVal s,.nat v.val,.nat u.val,.nat a.val] 26 := Evals.cons (Eval.fst (Eval.var rfl)) (Evals.cons (Eval.fst (Eval.snd (Eval.var rfl))) (Evals.cons (Eval.fst (Eval.snd (Eval.snd (Eval.var rfl)))) (Evals.cons (Eval.fst (Eval.snd (Eval.snd (Eval.snd (Eval.snd (Eval.var rfl)))))) (Evals.cons (Eval.var rfl) (Evals.nil env)))))
  have argsM : Evals p env [.pair (.var 0) (contextField 3),contextField 1]
      [pairVal (indexPair (a,c)),stateVal s] 15 := Evals.cons (Eval.pair (Eval.var rfl) (Eval.fst (Eval.snd (Eval.snd (Eval.snd (Eval.var rfl)))))) (Evals.cons (Eval.fst (Eval.snd (Eval.var rfl))) (Evals.nil env))
  have path : BoundedRun p env (.call 26 [contextField 0,contextField 1,contextField 2,contextField 4,.var 0])
      (boolVal (Exec.binaryPathC G s v u a).1) (pathTime15 p n+p.length+27) :=
    ⟨26+tp+p.length+1,Eval.call argsP h26 ep,by omega⟩
  have color : BoundedRun p env (.call 0 [.pair (.var 0) (contextField 3),contextField 1])
      (boolVal (memC (a,c) s).1) (memFactor p (n+3)*(s.length+1)+p.length+16) := by
    refine ⟨15+tm+p.length+1,Eval.call argsM h0 em,?_⟩
    have source := memC_bound (a,c) s
    have bound := hM.trans (Nat.mul_le_mul_left (memFactor p (n+3)) source)
    omega
  obtain ⟨t,ht,hT⟩ := and_serves_run20 path color
  have value : ((Exec.binaryPathC G s v u a).1 && (memC (a,c) s).1)=decide (BinaryPath G s v u a ∧ sem s a c) := by
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.and_eq_true,binaryPathC_value,memC_result,decide_eq_true_eq,sem]
  refine ⟨t,?_,?_⟩
  · simpa only [servesPairBody20,value] using ht
  · unfold servesPairTime20
    omega

def servesFilterBody20 : Expr := filterLoopBody 9310 9309

def servesFilterTime20 (p : Program) (n L count : Nat) : Nat := loopFactor p (servesPairTime20 p n L)*(5*count+1)

theorem serves_filter_execution20 {n : Nat} (p : Program) (h0 : lookup p 0=some memPairBody)
    (h14 : lookup p 14=some muScanBody) (h20 : lookup p 20=some ternaryBody15)
    (h25 : lookup p 25=some binaryBody15) (h26 : lookup p 26=some pathBody15)
    (hp : lookup p 9309=some servesPairBody20) (hf : lookup p 9310=some servesFilterBody20)
    (G : EGraph n) (s : State n) (hs : s.length≤3*n) (he : G.edges.length≤n*n)
    (v : Fin n) (c : Color) (u : Fin n) (xs : List (Fin n)) :
    BoundedRun p [listVal (xs.map fun a => .nat a.val),servesContext20 G s v c u] servesFilterBody20
      (listVal ((xs.filter (fun a => decide (BinaryPath G s v u a ∧ sem s a c))).map fun a => .nat a.val))
      (servesFilterTime20 p n s.length xs.length) := by
  let f := fun a : Fin n => (decide (BinaryPath G s v u a ∧ sem s a c),1)
  obtain ⟨t,ht,hT⟩ := filter_loop_execution p 9310 9309 servesPairBody20 hf hp
    (fun a : Fin n => Value.nat a.val) f xs (servesContext20 G s v c u) (servesPairTime20 p n s.length)
    (fun a _ => by simpa only [f,Nat.mul_one] using serves_pair_execution20 p h0 h14 h20 h25 h26 G s hs he v c u a)
  have count := Costed.filterM_bound f xs 1 (by intro a ha;rfl)
  refine ⟨t,?_,?_⟩
  · simpa only [servesFilterBody20,Costed.filterM_value,f] using ht
  · exact hT.trans (Nat.mul_le_mul_left _ (by omega : (Costed.filterM f xs).2≤5*xs.length+1))

def servesTwoBody20 : Expr := .letE (.call 101 [.var 5])
  (.letE (.call 9310 [.var 0,exprList [.var 1,.var 2,.var 3,.var 4,.var 5,.var 6]]) nonemptyBody20)

def servesTwoTime20 (p : Program) (n L : Nat) : Nat := Arithmetic.rangeTime p n+servesFilterTime20 p n L n+2*p.length+100

private theorem serves_nonempty20 (xs : List α) (f : α → Bool) : (!(xs.filter f).isEmpty)=xs.any f := by
  induction xs with
  | nil => rfl
  | cons x xs ih => cases h : f x <;> simp [h,ih]

theorem serves_two_execution20 {n : Nat} (p : Program) (h0 : lookup p 0=some memPairBody)
    (h14 : lookup p 14=some muScanBody) (h20 : lookup p 20=some ternaryBody15)
    (h25 : lookup p 25=some binaryBody15) (h26 : lookup p 26=some pathBody15)
    (hp : lookup p 9309=some servesPairBody20) (hf : lookup p 9310=some servesFilterBody20)
    (h100 : lookup p 100=some Arithmetic.appendBody) (h101 : lookup p 101=some Arithmetic.rangeBody)
    (G : EGraph n) (s : State n) (hs : s.length≤3*n) (he : G.edges.length≤n*n)
    (v : Fin n) (c : Color) (u : Fin n) :
    BoundedRun p [edgesVal G,stateVal s,.nat v.val,.nat c.val,.nat u.val,.nat n] servesTwoBody20
      (boolVal (decide (∃a,BinaryPath G s v u a ∧ sem s a c))) (servesTwoTime20 p n s.length) := by
  let env := [edgesVal G,stateVal s,.nat v.val,.nat c.val,.nat u.val,.nat n]
  let vs := List.finRange n
  let env1 := listVal (vs.map fun a => Value.nat a.val)::env
  let found := vs.filter (fun a => decide (BinaryPath G s v u a ∧ sem s a c))
  have range := Arithmetic.range_body_execution p h100 h101 n
  have rangeCall : Eval p env (.call 101 [.var 5]) (listVal (vs.map fun a => Value.nat a.val)) (8+Arithmetic.rangeTime p n+p.length+1) := by
    have raw := Eval.call (Evals.cons (Eval.var (show env[5]?=some (.nat n) from rfl)) (Evals.nil env)) h101 range
    simpa only [vs,←List.map_coe_finRange n,List.map_map,Function.comp_def] using raw
  obtain ⟨tf,ef,hF⟩ := serves_filter_execution20 p h0 h14 h20 h25 h26 hp hf G s hs he v c u vs
  have args : Evals p env1 [.var 0,exprList [.var 1,.var 2,.var 3,.var 4,.var 5,.var 6]]
      [listVal (vs.map fun a => Value.nat a.val),servesContext20 G s v c u] 38 :=
    Evals.cons (Eval.var rfl) (Evals.cons (Eval.pair (Eval.var rfl) (Eval.pair (Eval.var rfl) (Eval.pair (Eval.var rfl) (Eval.pair (Eval.var rfl) (Eval.pair (Eval.var rfl) (Eval.pair (Eval.var rfl) (Eval.nil env1))))))) (Evals.nil env1))
  have filterCall := Eval.call args hf ef
  obtain ⟨tt,et,hT⟩ := nonempty_execution20 p found (fun a => Value.nat a.val) env1
  have value : (vs.any (fun a => decide (BinaryPath G s v u a ∧ sem s a c)))=
      decide (∃a,BinaryPath G s v u a ∧ sem s a c) := by
    apply Bool.eq_iff_iff.mpr
    simp only [List.any_eq_true,decide_eq_true_eq]
    constructor
    · rintro ⟨a,ha,h⟩;exact ⟨a,h⟩
    · rintro ⟨a,h⟩;exact ⟨a,by simp [vs],h⟩
  refine ⟨(8+Arithmetic.rangeTime p n+p.length+1)+(38+tf+p.length+1)+tt+2,?_,?_⟩
  · have run := Eval.letE rangeCall (Eval.letE filterCall et)
    simpa only [servesTwoBody20,found,serves_nonempty20,value,Nat.add_assoc] using run
  · simp only [vs,List.length_finRange] at hF
    unfold servesTwoTime20
    omega

def servesBody20 : Expr := orExpr20
  (.call 9311 [.var 0,.var 1,.var 2,.var 3,.var 4,.var 5])
  (.call 9306 [.var 0,.var 1,.var 2,.var 3,.var 4,.var 5])

def servesTime20 (p : Program) (n L : Nat) : Nat := servesTwoTime20 p n L+hit3Time20 p n L+2*p.length+100

def servesProgram20 : Program := hit3Program20++
  [(9309,servesPairBody20),(9310,servesFilterBody20),(9311,servesTwoBody20),(9312,servesBody20)]

private theorem or_serves_run20 {p : Program} {env : List Value} {a b : Expr} {x y : Bool} {A B : Nat}
    (ha : BoundedRun p env a (boolVal x) A) (hb : BoundedRun p env b (boolVal y) B) :
    BoundedRun p env (orExpr20 a b) (boolVal (x||y)) (A+B+6) := by
  obtain ⟨ta,ha,hA⟩ := ha;obtain ⟨tb,hb,hB⟩ := hb
  cases x with
  | false => exact ⟨_,Eval.ite_zero (yes:=.lit 1) ha hb,by omega⟩
  | true => exact ⟨_,Eval.ite_pos (no:=b) (by decide) ha (Eval.lit env 1),by simp;omega⟩

theorem serves_execution20 {n : Nat} (p : Program) (h0 : lookup p 0=some memPairBody)
    (h14 : lookup p 14=some muScanBody) (h20 : lookup p 20=some ternaryBody15)
    (h25 : lookup p 25=some binaryBody15) (h26 : lookup p 26=some pathBody15)
    (h100 : lookup p 100=some Arithmetic.appendBody) (h101 : lookup p 101=some Arithmetic.rangeBody)
    (hfav : lookup p 9300=some favorableBody20) (hb : lookup p 9301=some binary3Body20)
    (hpair : lookup p 9302=some hitPairBody20) (hy : lookup p 9303=some hitYFilterBody20)
    (hx : lookup p 9304=some hitXBody20) (ho : lookup p 9305=some hitXFilterBody20)
    (hHit : lookup p 9306=some hit3Body20) (hp : lookup p 9309=some servesPairBody20)
    (hf : lookup p 9310=some servesFilterBody20) (htwo : lookup p 9311=some servesTwoBody20)
    (G : EGraph n) (s : State n) (hs : s.length≤3*n) (he : G.edges.length≤n*n)
    (v : Fin n) (c : Color) (u : Fin n) :
    BoundedRun p [edgesVal G,stateVal s,.nat v.val,.nat c.val,.nat u.val,.nat n] servesBody20
      (boolVal (decide (Collective.Serves G s v c u))) (servesTime20 p n s.length) := by
  let env := [edgesVal G,stateVal s,.nat v.val,.nat c.val,.nat u.val,.nat n]
  obtain ⟨t2,e2,h2⟩ := serves_two_execution20 p h0 h14 h20 h25 h26 hp hf h100 h101 G s hs he v c u
  obtain ⟨t3,e3,h3⟩ := hit3_execution20 p h0 h14 h20 h25 hfav hb hpair hy hx ho h100 h101 G s hs he v c u
  have args : Evals p env [.var 0,.var 1,.var 2,.var 3,.var 4,.var 5] env 28 :=
    Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl)
      (Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl) (Evals.nil env))))))
  have call2 : BoundedRun p env (.call 9311 [.var 0,.var 1,.var 2,.var 3,.var 4,.var 5])
      (boolVal (decide (∃a,BinaryPath G s v u a ∧ sem s a c))) (servesTwoTime20 p n s.length+p.length+29) :=
    ⟨28+t2+p.length+1,Eval.call args htwo e2,by omega⟩
  have call3 : BoundedRun p env (.call 9306 [.var 0,.var 1,.var 2,.var 3,.var 4,.var 5])
      (boolVal (decide (Hit3 G s v c u))) (hit3Time20 p n s.length+p.length+29) :=
    ⟨28+t3+p.length+1,Eval.call args hHit e3,by omega⟩
  obtain ⟨t,ht,hT⟩ := or_serves_run20 call2 call3
  have value : (decide (∃a,BinaryPath G s v u a ∧ sem s a c)||decide (Hit3 G s v c u))=
      decide (Collective.Serves G s v c u) := by
    apply Bool.eq_iff_iff.mpr
    simp only [Collective.Serves,Bool.or_eq_true,decide_eq_true_eq]
  refine ⟨t,?_,?_⟩
  · simpa only [servesBody20,value] using ht
  · unfold servesTime20
    omega

theorem concrete_serves_execution20 {n : Nat} (G : EGraph n) (s : State n)
    (hs : s.length≤3*n) (he : G.edges.length≤n*n) (v : Fin n) (c : Color) (u : Fin n) :
    BoundedRun servesProgram20 [edgesVal G,stateVal s,.nat v.val,.nat c.val,.nat u.val,.nat n]
      servesBody20 (boolVal (decide (Collective.Serves G s v c u))) (servesTime20 servesProgram20 n s.length) :=
  serves_execution20 servesProgram20 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl G s hs he v c u

theorem serves_time_polynomial20 (p : Program) (n L : Nat) (hL : L≤3*n) :
    servesTime20 p n L≤10000000000000000*(p.length+1)*(n+5)^10 := by
  have range := Arithmetic.rangeTime_bound p n
  have tern := ternaryTime_polynomial15 p n
  have hit := hit3_time_polynomial20 p n L hL
  have formula : servesTime20 p n L=Arithmetic.rangeTime p n+
      (ternaryTime15 p n+binaryTime15 p n+2*memFactor p (n+3)*(n*n+1)+
        memFactor p (n+3)*(L+1)+eqBudget (n+3)+16*p.length+1200)*(5*n+1)+
      hit3Time20 p n L+4*p.length+200 := by
    unfold servesTime20 servesTwoTime20 servesFilterTime20 servesPairTime20 pathTime15 loopFactor
    ring
  rw [formula]
  calc
    _≤(n+1)^2*(3*p.length+50+2*Arithmetic.scalarCeiling n)+
      (1000000*(p.length+1)*(n+5)^5+binaryTime15 p n+2*memFactor p (n+3)*(n*n+1)+
        memFactor p (n+3)*(3*n+1)+eqBudget (n+3)+16*p.length+1200)*(5*n+1)+
      (1000000000000000*(p.length+1)*(n+5)^10)+4*p.length+200 := by gcongr
    _≤10000000000000000*(p.length+1)*(n+5)^10 := by
      unfold Arithmetic.scalarCeiling binaryTime15 memFactor eqBudget
      generalize p.length=P
      ring_nf
      omega

end SmallDiameterColoring.D3C65.Ordinary20
