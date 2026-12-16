import SmallDiameterColoring.C65OrdinaryPath20
import SmallDiameterColoring.CandidatesProgram15

namespace SmallDiameterColoring.D3C65.Ordinary20
open Exec D3 SIM14 SIM14.Propagation SIM14.Family15
set_option maxRecDepth 10000
set_option maxHeartbeats 3000000

-- The context is ordinary finite heap data, not a predicate closure.
def hitPairContext20 {n : Nat} (G : EGraph n) (s : State n) (v : Fin n) (c : Color) (u x : Fin n) : Value :=
  listVal [edgesVal G,stateVal s,.nat v.val,.nat c.val,.nat u.val,.nat x.val,.nat n]

def hitPairBody20 : Expr :=
  andExpr (.call 9301 [contextField 0,contextField 1,contextField 2,contextField 4,contextField 5,.var 0,contextField 6])
    (.call 9300 [contextField 1,contextField 5,.var 0,contextField 3])

def hitPairTime20 (p : Program) (n L : Nat) : Nat := binary3Time20 p n+favorableTime20 p n L+2*p.length+100

private theorem and_hit_run20 {p : Program} {env : List Value} {a b : Expr} {x y : Bool} {A B : Nat}
    (ha : BoundedRun p env a (boolVal x) A) (hb : BoundedRun p env b (boolVal y) B) :
    BoundedRun p env (andExpr a b) (boolVal (x&&y)) (A+B+3) := by
  obtain ⟨ta,ha,hA⟩ := ha;obtain ⟨tb,hb,hB⟩ := hb
  cases x with
  | false => exact ⟨_,Eval.ite_zero (yes:=b) ha (Eval.lit env 0),by simp;omega⟩
  | true => exact ⟨_,Eval.ite_pos (no:=.lit 0) (by decide) ha hb,by simp;omega⟩

theorem hit_pair_execution20 {n : Nat} (p : Program) (h0 : lookup p 0=some memPairBody)
    (h14 : lookup p 14=some muScanBody) (h20 : lookup p 20=some ternaryBody15)
    (h25 : lookup p 25=some binaryBody15) (hf : lookup p 9300=some favorableBody20)
    (hb : lookup p 9301=some binary3Body20) (G : EGraph n) (s : State n)
    (hs : s.length≤3*n) (he : G.edges.length≤n*n) (v : Fin n) (c : Color) (u x y : Fin n) :
    BoundedRun p [.nat y.val,hitPairContext20 G s v c u x] hitPairBody20
      (boolVal (decide (Binary3Path G s v u x y ∧ Favorable s x y c))) (hitPairTime20 p n s.length) := by
  let env := [.nat y.val,hitPairContext20 G s v c u x]
  obtain ⟨tb,bb,hB⟩ := binary3_execution20 p h0 h14 h20 h25 G s hs he v u x y
  obtain ⟨tf,ff,hF⟩ := favorable_execution20 p h0 s x y c
  have argsB : Evals p env [contextField 0,contextField 1,contextField 2,contextField 4,contextField 5,.var 0,contextField 6]
      [edgesVal G,stateVal s,.nat v.val,.nat u.val,.nat x.val,.nat y.val,.nat n] 45 :=
    Evals.cons (Eval.fst (Eval.var rfl)) (Evals.cons (Eval.fst (Eval.snd (Eval.var rfl))) (Evals.cons (Eval.fst (Eval.snd (Eval.snd (Eval.var rfl)))) (Evals.cons (Eval.fst (Eval.snd (Eval.snd (Eval.snd (Eval.snd (Eval.var rfl)))))) (Evals.cons (Eval.fst (Eval.snd (Eval.snd (Eval.snd (Eval.snd (Eval.snd (Eval.var rfl))))))) (Evals.cons (Eval.var rfl) (Evals.cons (Eval.fst (Eval.snd (Eval.snd (Eval.snd (Eval.snd (Eval.snd (Eval.snd (Eval.var rfl)))))))) (Evals.nil env)))))))
  have argsF : Evals p env [contextField 1,contextField 5,.var 0,contextField 3]
      [stateVal s,.nat x.val,.nat y.val,.nat c.val] 24 :=
    Evals.cons (Eval.fst (Eval.snd (Eval.var rfl))) (Evals.cons (Eval.fst (Eval.snd (Eval.snd (Eval.snd (Eval.snd (Eval.snd (Eval.var rfl))))))) (Evals.cons (Eval.var rfl) (Evals.cons (Eval.fst (Eval.snd (Eval.snd (Eval.snd (Eval.var rfl))))) (Evals.nil env))))
  have path : BoundedRun p env (.call 9301 [contextField 0,contextField 1,contextField 2,contextField 4,contextField 5,.var 0,contextField 6])
      (boolVal (decide (Binary3Path G s v u x y))) (binary3Time20 p n+p.length+46) :=
    ⟨45+tb+p.length+1,Eval.call argsB hb bb,by omega⟩
  have color : BoundedRun p env (.call 9300 [contextField 1,contextField 5,.var 0,contextField 3])
      (boolVal (decide (Favorable s x y c))) (favorableTime20 p n s.length+p.length+25) :=
    ⟨24+tf+p.length+1,Eval.call argsF hf ff,by omega⟩
  obtain ⟨t,ht,hT⟩ := and_hit_run20 path color
  have eq : (decide (Binary3Path G s v u x y) && decide (Favorable s x y c))=
      decide (Binary3Path G s v u x y ∧ Favorable s x y c) := by simp
  refine ⟨t,?_,?_⟩
  · simpa only [hitPairBody20,eq] using ht
  · unfold hitPairTime20
    omega

def hitYFilterBody20 : Expr := filterLoopBody 9303 9302

def hitYTime20 (p : Program) (n L count : Nat) : Nat := loopFactor p (hitPairTime20 p n L)*(5*count+1)

theorem hit_y_filter_execution20 {n : Nat} (p : Program) (h0 : lookup p 0=some memPairBody)
    (h14 : lookup p 14=some muScanBody) (h20 : lookup p 20=some ternaryBody15)
    (h25 : lookup p 25=some binaryBody15) (hf : lookup p 9300=some favorableBody20)
    (hb : lookup p 9301=some binary3Body20) (hp : lookup p 9302=some hitPairBody20)
    (hy : lookup p 9303=some hitYFilterBody20) (G : EGraph n) (s : State n)
    (hs : s.length≤3*n) (he : G.edges.length≤n*n) (v : Fin n) (c : Color) (u x : Fin n) (ys : List (Fin n)) :
    BoundedRun p [listVal (ys.map fun y => .nat y.val),hitPairContext20 G s v c u x] hitYFilterBody20
      (listVal ((ys.filter (fun y => decide (Binary3Path G s v u x y ∧ Favorable s x y c))).map fun y => .nat y.val))
      (hitYTime20 p n s.length ys.length) := by
  let f := fun y : Fin n => (decide (Binary3Path G s v u x y ∧ Favorable s x y c),1)
  obtain ⟨t,ht,hT⟩ := filter_loop_execution p 9303 9302 hitPairBody20 hy hp
    (fun y : Fin n => Value.nat y.val) f ys (hitPairContext20 G s v c u x) (hitPairTime20 p n s.length)
    (fun y _ => by simpa only [f,Nat.mul_one] using hit_pair_execution20 p h0 h14 h20 h25 hf hb G s hs he v c u x y)
  have count := Costed.filterM_bound f ys 1 (by intro y hy;rfl)
  refine ⟨t,?_,?_⟩
  · simpa only [hitYFilterBody20,Costed.filterM_value,f] using ht
  · exact hT.trans (Nat.mul_le_mul_left _ (by omega : (Costed.filterM f ys).2≤5*ys.length+1))

def nonemptyBody20 : Expr := .bin .eq (.isnil (.var 0)) (.lit 0)

theorem nonempty_execution20 (p : Program) (xs : List α) (enc : α → Value) (rest : List Value) :
    BoundedRun p (listVal (xs.map enc)::rest) nonemptyBody20 (boolVal (!xs.isEmpty)) 20 := by
  cases xs with
  | nil =>
    have test : Eval p (listVal (([]:List α).map enc)::rest) (.isnil (.var 0)) (.nat 1) 2 := Eval.isnil_nil (Eval.var rfl)
    refine ⟨2+(Nat.size 0+1)+scalarCost .eq 1 0,?_,?_⟩
    · simpa [nonemptyBody20,evalOp,boolVal] using Eval.bin .eq test (Eval.lit _ 0)
    · norm_num [scalarCost,evalOp]
  | cons x xs =>
    have test : Eval p (listVal ((x::xs).map enc)::rest) (.isnil (.var 0)) (.nat 0) 2 := Eval.isnil_pair (Eval.var rfl)
    refine ⟨2+(Nat.size 0+1)+scalarCost .eq 0 0,?_,?_⟩
    · simpa [nonemptyBody20,evalOp,boolVal] using Eval.bin .eq test (Eval.lit _ 0)
    · norm_num [scalarCost,evalOp]

private theorem filtered_nonempty20 (xs : List α) (f : α → Bool) : (!(xs.filter f).isEmpty)=xs.any f := by
  induction xs with
  | nil => rfl
  | cons x xs ih => cases h : f x <;> simp [h,ih]

def hitXContext20 {n : Nat} (G : EGraph n) (s : State n) (v : Fin n) (c : Color) (u : Fin n) (ys : List (Fin n)) : Value :=
  listVal [edgesVal G,stateVal s,.nat v.val,.nat c.val,.nat u.val,.nat n,listVal (ys.map fun y => .nat y.val)]

def hitXBody20 : Expr :=
  .letE (.call 9303 [contextField 6,exprList [contextField 0,contextField 1,contextField 2,contextField 3,contextField 4,.var 0,contextField 5]]) nonemptyBody20

def hitXTime20 (p : Program) (n L count : Nat) : Nat := hitYTime20 p n L count+p.length+100

theorem hit_x_execution20 {n : Nat} (p : Program) (h0 : lookup p 0=some memPairBody)
    (h14 : lookup p 14=some muScanBody) (h20 : lookup p 20=some ternaryBody15)
    (h25 : lookup p 25=some binaryBody15) (hf : lookup p 9300=some favorableBody20)
    (hb : lookup p 9301=some binary3Body20) (hp : lookup p 9302=some hitPairBody20)
    (hy : lookup p 9303=some hitYFilterBody20) (G : EGraph n) (s : State n)
    (hs : s.length≤3*n) (he : G.edges.length≤n*n) (v : Fin n) (c : Color) (u x : Fin n) (ys : List (Fin n)) :
    BoundedRun p [.nat x.val,hitXContext20 G s v c u ys] hitXBody20
      (boolVal (ys.any (fun y => decide (Binary3Path G s v u x y ∧ Favorable s x y c)))) (hitXTime20 p n s.length ys.length) := by
  let env := [.nat x.val,hitXContext20 G s v c u ys]
  let found := ys.filter (fun y => decide (Binary3Path G s v u x y ∧ Favorable s x y c))
  obtain ⟨ty,ey,hY⟩ := hit_y_filter_execution20 p h0 h14 h20 h25 hf hb hp hy G s hs he v c u x ys
  have args : Evals p env [contextField 6,exprList [contextField 0,contextField 1,contextField 2,contextField 3,contextField 4,.var 0,contextField 5]]
      [listVal (ys.map fun y => .nat y.val),hitPairContext20 G s v c u x] 54 :=
    Evals.cons (Eval.fst (Eval.snd (Eval.snd (Eval.snd (Eval.snd (Eval.snd (Eval.snd (Eval.var rfl)))))))) (Evals.cons (Eval.pair (Eval.fst (Eval.var rfl)) (Eval.pair (Eval.fst (Eval.snd (Eval.var rfl))) (Eval.pair (Eval.fst (Eval.snd (Eval.snd (Eval.var rfl)))) (Eval.pair (Eval.fst (Eval.snd (Eval.snd (Eval.snd (Eval.var rfl))))) (Eval.pair (Eval.fst (Eval.snd (Eval.snd (Eval.snd (Eval.snd (Eval.var rfl)))))) (Eval.pair (Eval.var rfl) (Eval.pair (Eval.fst (Eval.snd (Eval.snd (Eval.snd (Eval.snd (Eval.snd (Eval.var rfl))))))) (Eval.nil env)))))))) (Evals.nil env))
  have callY : Eval p env (.call 9303 [contextField 6,exprList [contextField 0,contextField 1,contextField 2,contextField 3,contextField 4,.var 0,contextField 5]])
      (listVal (found.map fun y => .nat y.val)) (54+ty+p.length+1) := Eval.call args hy ey
  obtain ⟨tt,et,hT⟩ := nonempty_execution20 p found (fun y => Value.nat y.val) env
  refine ⟨54+ty+p.length+1+tt+1,?_,?_⟩
  · have run := Eval.letE callY et
    simpa only [hitXBody20,found,filtered_nonempty20] using run
  · unfold hitXTime20
    omega

def hitXFilterBody20 : Expr := filterLoopBody 9305 9304

def hitOuterTime20 (p : Program) (n L nx ny : Nat) : Nat := loopFactor p (hitXTime20 p n L ny)*(5*nx+1)

theorem hit_outer_execution20 {n : Nat} (p : Program) (h0 : lookup p 0=some memPairBody)
    (h14 : lookup p 14=some muScanBody) (h20 : lookup p 20=some ternaryBody15)
    (h25 : lookup p 25=some binaryBody15) (hf : lookup p 9300=some favorableBody20)
    (hb : lookup p 9301=some binary3Body20) (hp : lookup p 9302=some hitPairBody20)
    (hy : lookup p 9303=some hitYFilterBody20) (hx : lookup p 9304=some hitXBody20)
    (ho : lookup p 9305=some hitXFilterBody20) (G : EGraph n) (s : State n)
    (hs : s.length≤3*n) (he : G.edges.length≤n*n) (v : Fin n) (c : Color) (u : Fin n) (xs ys : List (Fin n)) :
    BoundedRun p [listVal (xs.map fun x => .nat x.val),hitXContext20 G s v c u ys] hitXFilterBody20
      (listVal ((xs.filter (fun x => ys.any (fun y => decide (Binary3Path G s v u x y ∧ Favorable s x y c)))).map fun x => .nat x.val))
      (hitOuterTime20 p n s.length xs.length ys.length) := by
  let f := fun x : Fin n => (ys.any (fun y => decide (Binary3Path G s v u x y ∧ Favorable s x y c)),1)
  obtain ⟨t,ht,hT⟩ := filter_loop_execution p 9305 9304 hitXBody20 ho hx
    (fun x : Fin n => Value.nat x.val) f xs (hitXContext20 G s v c u ys) (hitXTime20 p n s.length ys.length)
    (fun x _ => by simpa only [f,Nat.mul_one] using hit_x_execution20 p h0 h14 h20 h25 hf hb hp hy G s hs he v c u x ys)
  have count := Costed.filterM_bound f xs 1 (by intro x hx;rfl)
  refine ⟨t,?_,?_⟩
  · simpa only [hitXFilterBody20,Costed.filterM_value,f] using ht
  · exact hT.trans (Nat.mul_le_mul_left _ (by omega : (Costed.filterM f xs).2≤5*xs.length+1))

def hit3Body20 : Expr := .letE (.call 101 [.var 5])
  (.letE (.call 9305 [.var 0,exprList [.var 1,.var 2,.var 3,.var 4,.var 5,.var 6,.var 0]]) nonemptyBody20)

def hit3Program20 : Program := binary3Program20++
  [(9302,hitPairBody20),(9303,hitYFilterBody20),(9304,hitXBody20),(9305,hitXFilterBody20),(9306,hit3Body20)]

def hit3Time20 (p : Program) (n L : Nat) : Nat := Arithmetic.rangeTime p n+hitOuterTime20 p n L n n+2*p.length+100

theorem hit3_execution20 {n : Nat} (p : Program) (h0 : lookup p 0=some memPairBody)
    (h14 : lookup p 14=some muScanBody) (h20 : lookup p 20=some ternaryBody15)
    (h25 : lookup p 25=some binaryBody15) (hf : lookup p 9300=some favorableBody20)
    (hb : lookup p 9301=some binary3Body20) (hp : lookup p 9302=some hitPairBody20)
    (hy : lookup p 9303=some hitYFilterBody20) (hx : lookup p 9304=some hitXBody20)
    (ho : lookup p 9305=some hitXFilterBody20)
    (h100 : lookup p 100=some Arithmetic.appendBody) (h101 : lookup p 101=some Arithmetic.rangeBody)
    (G : EGraph n) (s : State n) (hs : s.length≤3*n) (he : G.edges.length≤n*n)
    (v : Fin n) (c : Color) (u : Fin n) :
    BoundedRun p [edgesVal G,stateVal s,.nat v.val,.nat c.val,.nat u.val,.nat n] hit3Body20
      (boolVal (decide (Hit3 G s v c u))) (hit3Time20 p n s.length) := by
  let env := [edgesVal G,stateVal s,.nat v.val,.nat c.val,.nat u.val,.nat n]
  let vs := List.finRange n
  let env1 := listVal (vs.map fun x => Value.nat x.val)::env
  let found := vs.filter (fun x => vs.any (fun y => decide (Binary3Path G s v u x y ∧ Favorable s x y c)))
  have range := Arithmetic.range_body_execution p h100 h101 n
  have rangeCall : Eval p env (.call 101 [.var 5]) (listVal (vs.map fun x => Value.nat x.val)) (8+Arithmetic.rangeTime p n+p.length+1) := by
    have raw := Eval.call (Evals.cons (Eval.var (show env[5]?=some (.nat n) from rfl)) (Evals.nil env)) h101 range
    simpa only [vs,←List.map_coe_finRange n,List.map_map,Function.comp_def] using raw
  obtain ⟨tf,ef,hF⟩ := hit_outer_execution20 p h0 h14 h20 h25 hf hb hp hy hx ho G s hs he v c u vs vs
  have args : Evals p env1 [.var 0,exprList [.var 1,.var 2,.var 3,.var 4,.var 5,.var 6,.var 0]]
      [listVal (vs.map fun x => Value.nat x.val),hitXContext20 G s v c u vs] 40 :=
    Evals.cons (Eval.var rfl) (Evals.cons (Eval.pair (Eval.var rfl) (Eval.pair (Eval.var rfl) (Eval.pair (Eval.var rfl) (Eval.pair (Eval.var rfl) (Eval.pair (Eval.var rfl) (Eval.pair (Eval.var rfl) (Eval.pair (Eval.var rfl) (Eval.nil env1)))))))) (Evals.nil env1))
  have filterCall := Eval.call args ho ef
  obtain ⟨tt,et,hT⟩ := nonempty_execution20 p found (fun x => Value.nat x.val) env1
  have value : (vs.any (fun x => vs.any (fun y => decide (Binary3Path G s v u x y ∧ Favorable s x y c))))=
      decide (Hit3 G s v c u) := by
    apply Bool.eq_iff_iff.mpr
    simp only [List.any_eq_true,decide_eq_true_eq,Hit3]
    constructor
    · rintro ⟨x,hx,y,hy,h⟩;exact ⟨x,y,h⟩
    · rintro ⟨x,y,h⟩;exact ⟨x,by simp [vs],y,by simp [vs],h⟩
  refine ⟨(8+Arithmetic.rangeTime p n+p.length+1)+(40+tf+p.length+1)+tt+2,?_,?_⟩
  · have run := Eval.letE rangeCall (Eval.letE filterCall et)
    simpa only [hit3Body20,found,filtered_nonempty20,value,Nat.add_assoc] using run
  · simp only [vs,List.length_finRange] at hF
    unfold hit3Time20
    omega

theorem concrete_hit3_execution20 {n : Nat} (G : EGraph n) (s : State n)
    (hs : s.length≤3*n) (he : G.edges.length≤n*n) (v : Fin n) (c : Color) (u : Fin n) :
    BoundedRun hit3Program20 [edgesVal G,stateVal s,.nat v.val,.nat c.val,.nat u.val,.nat n]
      hit3Body20 (boolVal (decide (Hit3 G s v c u))) (hit3Time20 hit3Program20 n s.length) :=
  hit3_execution20 hit3Program20 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl G s hs he v c u

theorem hit3_time_polynomial20 (p : Program) (n L : Nat) (hL : L≤3*n) :
    hit3Time20 p n L≤1000000000000000*(p.length+1)*(n+5)^10 := by
  have range := Arithmetic.rangeTime_bound p n
  have tern := ternaryTime_polynomial15 p n
  have fav := favorable_time_polynomial20 p n n L (le_refl n) hL
  have formula : hit3Time20 p n L=Arithmetic.rangeTime p n+
      (2*ternaryTime15 p n+favorableTime20 p n L+2*binaryTime15 p n+
        3*memFactor p (n+3)*(n*n+1)+eqBudget (n+3)+16*p.length+1200)*(5*n+1)^2+
      (5*p.length+200)*(5*n+1)+2*p.length+100 := by
    unfold hit3Time20 hitOuterTime20 hitXTime20 hitYTime20 hitPairTime20 binary3Time20 loopFactor
    ring
  rw [formula]
  calc
    _≤(n+1)^2*(3*p.length+50+2*Arithmetic.scalarCeiling n)+
      (2*(1000000*(p.length+1)*(n+5)^5)+(1000000*(p.length+1)*(n+5)^4)+2*binaryTime15 p n+
        3*memFactor p (n+3)*(n*n+1)+eqBudget (n+3)+16*p.length+1200)*(5*n+1)^2+
      (5*p.length+200)*(5*n+1)+2*p.length+100 := by gcongr
    _≤1000000000000000*(p.length+1)*(n+5)^10 := by
      unfold Arithmetic.scalarCeiling binaryTime15 memFactor eqBudget
      generalize p.length=P
      ring_nf
      omega

end SmallDiameterColoring.D3C65.Ordinary20
