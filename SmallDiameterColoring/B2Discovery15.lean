import SmallDiameterColoring.B1Selection15

namespace SmallDiameterColoring.SIM14.Propagation

@[simp] private theorem sizeTwo15 : Nat.size 2=2 := by
  change Nat.size (Nat.bit false 1)=2
  rw [Nat.size_bit (by decide),Nat.size_one]
@[simp] private theorem sizeThree15 : Nat.size 3=2 := by
  change Nat.size (Nat.bit true 1)=2
  rw [Nat.size_bit (by decide),Nat.size_one]

def binaryChecks15 : Expr := .bin .eq (.bin .add (.bin .add (.var 2) (.var 1)) (.var 0)) (.lit 2)
def binaryBody15 : Expr :=
  .letE (.call 0 [.pair (.var 1) (.lit 0),.var 0])
    (.letE (.call 0 [.pair (.var 2) (.lit 1),.var 1])
      (.letE (.call 0 [.pair (.var 3) (.lit 2),.var 2]) binaryChecks15))

def binaryFlags15 (a b c : Bool) := (a&&b&&!c)||(a&&!b&&c)||(!a&&b&&c)
def binaryTicks15 (a b c : Bool) :=
  let A := if a then 1 else 0
  let B := if b then 1 else 0
  let C := if c then 1 else 0
  3+2+scalarCost .add A B+1+scalarCost .add (A+B) C+(Nat.size 2+1)+scalarCost .eq (A+B+C) 2
def binaryTime15 (p : Program) (n : Nat) := 3*memFactor p (n+3)*(3*n+1)+3*p.length+20000

theorem binary_checks_execution15 (p : Program) (a b c : Bool) (state : Value) (u : Nat) :
    Eval p [boolVal c,boolVal b,boolVal a,state,.nat u] binaryChecks15
      (boolVal (binaryFlags15 a b c)) (binaryTicks15 a b c) := by
  let env := [boolVal c,boolVal b,boolVal a,state,.nat u]
  have hA : Eval p env (.var 2) (.nat (if a then 1 else 0)) 3 := Eval.var rfl
  have hB : Eval p env (.var 1) (.nat (if b then 1 else 0)) 2 := Eval.var rfl
  have hC : Eval p env (.var 0) (.nat (if c then 1 else 0)) 1 := Eval.var rfl
  have hh := Eval.bin .eq (Eval.bin .add (Eval.bin .add hA hB) hC) (Eval.lit env 2)
  cases a <;> cases b <;> cases c <;>
    simpa [binaryChecks15,binaryFlags15,binaryTicks15,boolVal,evalOp] using hh

theorem binary_ticks_bound15 (a b c : Bool) : binaryTicks15 a b c≤10000 := by
  cases a <;> cases b <;> cases c <;> norm_num [binaryTicks15,scalarCost,evalOp]

theorem source_color_query15 {n : Nat} (p : Program) (h0 : lookup p 0=some memPairBody)
    (s : Exec.State n) (hs : s.length≤3*n) (u : Fin n) (c : Color)
    (env : List Value) (i j : Nat) (hu : env[i]?=some (.nat u.val)) (hst : env[j]?=some (stateVal s)) :
    BoundedRun p env (.call 0 [.pair (.var i) (.lit c.val),.var j]) (boolVal (Exec.memC (u,c) s).1)
      (memFactor p (n+3)*(3*n+1)+p.length+i+j+20) := by
  have hxs : ∀x∈s.map indexPair,x.1≤n+3 ∧ x.2≤n+3 := by
    intro x hx; obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hx
    have h1 := a.1.isLt; have h2 := a.2.isLt
    simp only [indexPair]; omega
  obtain ⟨t,ht,hT⟩ := stateQuery_execution p h0 (s.map indexPair) u.val c.val (n+3)
    (by have := u.isLt; omega) (by have := c.isLt; omega) hxs env i j hu hst
  change Eval p env (.call 0 [.pair (.var i) (.lit c.val),.var j])
    (boolVal (Exec.memC (indexPair (u,c)) (s.map indexPair)).1) t at ht
  rw [memC_indexPair] at ht
  have hm := Exec.memC_bound (u.val,c.val) (s.map indexPair)
  have hb : (Exec.memC (u.val,c.val) (s.map indexPair)).2≤3*n+1 := by
    simp only [List.length_map] at hm
    omega
  have hc : c.val.size≤2 := by fin_cases c <;> norm_num
  refine ⟨t,ht,?_⟩
  have hx := Nat.mul_le_mul_left (memFactor p (n+3)) hb
  omega

theorem binary_source_execution15 {n : Nat} (p : Program) (h0 : lookup p 0=some memPairBody)
    (s : Exec.State n) (hs : s.length≤3*n) (u : Fin n) :
    BoundedRun p [stateVal s,.nat u.val] binaryBody15 (boolVal (Exec.binaryC s u).1)
      (binaryTime15 p n) := by
  let a := (Exec.memC (u,(0 : Color)) s).1
  let b := (Exec.memC (u,(1 : Color)) s).1
  let c := (Exec.memC (u,(2 : Color)) s).1
  let env0 := [stateVal s,.nat u.val]
  let envA := boolVal a::env0
  let envB := boolVal b::envA
  obtain ⟨ta,ha,hA⟩ := source_color_query15 p h0 s hs u 0 env0 1 0 rfl rfl
  obtain ⟨tb,hb,hB⟩ := source_color_query15 p h0 s hs u 1 envA 2 1 rfl rfl
  obtain ⟨tc,hc,hC⟩ := source_color_query15 p h0 s hs u 2 envB 3 2 rfl rfl
  have hcheck := binary_checks_execution15 p a b c (stateVal s) u.val
  have hcheckBound := binary_ticks_bound15 a b c
  have hall := Eval.letE ha (Eval.letE hb (Eval.letE hc hcheck))
  refine ⟨ta+(tb+(tc+binaryTicks15 a b c+1)+1)+1,?_,?_⟩
  · simpa only [binaryBody15,Exec.binaryC,binaryFlags15,a,b,c] using hall
  · unfold binaryTime15
    simp only [Nat.mul_assoc] at *
    omega

def pathChecks15 : Expr :=
  andExpr (.bin .eq (.bin .eq (.var 6) (.var 7)) (.lit 0))
    (andExpr (.var 3) (andExpr (.var 2) (andExpr (.var 1) (.var 0))))
-- Env: edges,state,v,u,x. Every query is evaluated before the final conjunction.
def pathBody15 : Expr :=
  .letE (.call 20 [.var 1,.var 3])
    (.letE (.call 25 [.var 2,.var 5])
      (.letE (.call 0 [.pair (.var 4) (.var 6),.var 2])
        (.letE (.call 0 [.pair (.var 7) (.var 6),.var 3]) pathChecks15)))

private theorem andBound15 {p : Program} {env : List Value} {a b : Expr} {x y : Bool} {A B : Nat}
    (ha : BoundedRun p env a (boolVal x) A) (hb : BoundedRun p env b (boolVal y) B) :
    BoundedRun p env (andExpr a b) (boolVal (x&&y)) (A+B+3) := by
  obtain ⟨ta,ha,hA⟩ := ha; obtain ⟨tb,hb,hB⟩ := hb
  cases x with
  | false => exact ⟨_,Eval.ite_zero (yes := b) ha (Eval.lit env 0),by simp; omega⟩
  | true => exact ⟨_,Eval.ite_pos (no := .lit 0) (by decide) ha hb,by simp; omega⟩

theorem path_checks_execution15 (p : Program) (n : Nat) (g s : Value) (v u x : Nat)
    (hv : v≤n+3) (hu : u≤n+3) (t b a d : Bool) :
    BoundedRun p [boolVal d,boolVal a,boolVal b,boolVal t,g,s,.nat v,.nat u,.nat x]
      pathChecks15 (boolVal (decide (u≠v)&&t&&b&&a&&d)) (eqBudget (n+3)+100) := by
  let env := [boolVal d,boolVal a,boolVal b,boolVal t,g,s,.nat v,.nat u,.nat x]
  have he : Eval p env (.bin .eq (.var 6) (.var 7)) (.nat (evalOp .eq v u)) (15+scalarCost .eq v u) :=
    Eval.bin .eq (Eval.var rfl) (Eval.var rfl)
  have hnot := Eval.bin .eq he (Eval.lit env 0)
  have hn : BoundedRun p env (.bin .eq (.bin .eq (.var 6) (.var 7)) (.lit 0)) (boolVal (decide (u≠v)))
      (eqBudget (n+3)+30) := by
    refine ⟨(15+scalarCost .eq v u)+(Nat.size 0+1)+scalarCost .eq (evalOp .eq v u) 0,?_,?_⟩
    · by_cases h : v=u <;> simpa [boolVal,evalOp,h,eq_comm] using hnot
    · have hh := eq_scalar_bound v u (n+3) hv hu
      have hsmall : scalarCost .eq (evalOp .eq v u) 0≤10 := by
        by_cases h : v=u <;> norm_num [evalOp,h,scalarCost]
      simp only [Nat.size_zero]
      omega
  have ht : BoundedRun p env (.var 3) (boolVal t) 4 := ⟨_,Eval.var rfl,le_rfl⟩
  have hb : BoundedRun p env (.var 2) (boolVal b) 3 := ⟨_,Eval.var rfl,le_rfl⟩
  have ha : BoundedRun p env (.var 1) (boolVal a) 2 := ⟨_,Eval.var rfl,le_rfl⟩
  have hd : BoundedRun p env (.var 0) (boolVal d) 1 := ⟨_,Eval.var rfl,le_rfl⟩
  obtain ⟨tc,hc,hC⟩ := andBound15 hn (andBound15 ht (andBound15 hb (andBound15 ha hd)))
  exact ⟨tc,by simpa only [pathChecks15,Bool.and_assoc] using hc,by omega⟩

def pathTime15 (p : Program) (n : Nat) := ternaryTime15 p n+binaryTime15 p n+
  2*memFactor p (n+3)*(n*n+1)+eqBudget (n+3)+10*p.length+1000

theorem path_source_execution15 {n : Nat} (p : Program) (h0 : lookup p 0=some memPairBody)
    (h14 : lookup p 14=some muScanBody) (h20 : lookup p 20=some ternaryBody15)
    (h25 : lookup p 25=some binaryBody15) (g : Exec.EGraph n) (s : Exec.State n)
    (hs : s.length≤3*n) (he : g.edges.length≤n*n) (v u x : Fin n) :
    BoundedRun p [edgesVal g,stateVal s,.nat v.val,.nat u.val,.nat x.val] pathBody15
      (boolVal (Exec.binaryPathC g s v u x).1) (pathTime15 p n) := by
  let t := (Exec.ternaryC s u).1
  let b := (Exec.binaryC s x).1
  let a := (Exec.memC (v,x) g.edges).1
  let d := (Exec.memC (x,u) g.edges).1
  let env0 := [edgesVal g,stateVal s,.nat v.val,.nat u.val,.nat x.val]
  let envT := boolVal t::env0
  let envB := boolVal b::envT
  let envA := boolVal a::envB
  obtain ⟨tt,ht,hT⟩ := ternary_body_execution15 p h0 h14 s hs u
  have htCall : Eval p env0 (.call 20 [.var 1,.var 3]) (boolVal t) (9+tt+p.length+1) :=
    Eval.call (Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl) (Evals.nil env0))) h20 ht
  obtain ⟨tb,hb,hB⟩ := binary_source_execution15 p h0 s hs x
  have hbCall : Eval p envT (.call 25 [.var 2,.var 5]) (boolVal b) (12+tb+p.length+1) :=
    Eval.call (Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl) (Evals.nil envT))) h25 hb
  obtain ⟨ta,ha,hA⟩ := edge_query_execution15 p h0 g he v x envB 4 6 2 rfl rfl rfl
  obtain ⟨td,hd,hD⟩ := edge_query_execution15 p h0 g he x u envA 7 6 3 rfl rfl rfl
  obtain ⟨tc,hc,hC⟩ := path_checks_execution15 p n (edgesVal g) (stateVal s) v.val u.val x.val
    (by have := v.isLt; omega) (by have := u.isLt; omega) t b a d
  have hall := Eval.letE htCall (Eval.letE hbCall (Eval.letE ha (Eval.letE hd hc)))
  refine ⟨9+tt+p.length+1+(12+tb+p.length+1+(ta+(td+tc+1)+1)+1)+1,?_,?_⟩
  · simpa only [pathBody15,Exec.binaryPathC,t,b,a,d,ne_eq,Fin.val_inj] using hall
  · unfold pathTime15
    simp only [Nat.mul_assoc] at *
    omega

def pathFindChoice15 : Expr := .ite (.var 0) (.pair (.var 1) .nil)
  (.call 27 [.var 2,.var 3,.var 4,.var 5,.snd (.var 6)])
def pathFindBody15 : Expr := .ite (.isnil (.var 4)) .nil
  (.letE (.fst (.var 4))
    (.letE (.call 26 [.var 1,.var 2,.var 3,.var 4,.var 0]) pathFindChoice15))
def pathSearchBody15 : Expr := .letE (.call 101 [.var 4])
  (.call 27 [.var 1,.var 2,.var 3,.var 4,.var 0])
def destBody15 : Expr := .letE (.call 28 [.var 0,.var 1,.var 2,.var 3,.var 4])
  (.bin .eq (.isnil (.var 0)) (.lit 0))
def witnessBody15 : Expr := .letE (.call 28 [.var 0,.var 1,.var 2,.var 3,.var 4])
  (.ite (.isnil (.var 0)) (.var 3) (.fst (.var 0)))

def pathFindStep15 (p : Program) (n : Nat) := pathTime15 p n+2*p.length+100
def pathSearchTime15 (p : Program) (n : Nat) :=
  Arithmetic.rangeTime p n+pathFindStep15 p n*(n+1)+2*p.length+50
def witnessTime15 (p : Program) (n : Nat) := pathSearchTime15 p n+p.length+50

set_option maxHeartbeats 3000000 in
theorem pathFind_execution15 {n : Nat} (p : Program) (h0 : lookup p 0=some memPairBody)
    (h14 : lookup p 14=some muScanBody) (h20 : lookup p 20=some ternaryBody15)
    (h25 : lookup p 25=some binaryBody15) (h26 : lookup p 26=some pathBody15)
    (h27 : lookup p 27=some pathFindBody15) (g : Exec.EGraph n) (s : Exec.State n)
    (hs : s.length≤3*n) (he : g.edges.length≤n*n) (v u : Fin n)
    (xs : List (Fin n)) (hlen : xs.length≤n) :
    BoundedRun p [edgesVal g,stateVal s,.nat v.val,.nat u.val,natsVal (xs.map Fin.val)] pathFindBody15
      (vertexOptionVal15 (xs.find? (fun x => (Exec.binaryPathC g s v u x).1)))
      (pathFindStep15 p n*(xs.length+1)) := by
  induction xs with
  | nil =>
    refine ⟨9,?_,?_⟩
    · simpa [pathFindBody15,vertexOptionVal15,natOptionVal15,Nat.size_one] using Eval.ite_pos
        (no := .letE (.fst (.var 4)) (.letE (.call 26 [.var 1,.var 2,.var 3,.var 4,.var 0]) pathFindChoice15))
        (by decide) (Eval.isnil_nil (Eval.var (p := p)
          (env := [edgesVal g,stateVal s,.nat v.val,.nat u.val,.nil]) (i := 4) rfl)) (Eval.nil _)
    · simp [pathFindStep15]
  | cons x xs ih =>
    obtain ⟨tr,hr,hR⟩ := ih (by have := hlen; simp only [List.length_cons] at this; omega)
    obtain ⟨tp,hp,hP⟩ := path_source_execution15 p h0 h14 h20 h25 g s hs he v u x
    let env0 := [edgesVal g,stateVal s,.nat v.val,.nat u.val,natsVal ((x::xs).map Fin.val)]
    let envX := Value.nat x.val::env0
    let envP := boolVal (Exec.binaryPathC g s v u x).1::envX
    have hn : Eval p env0 (.isnil (.var 4)) (.nat 0) 6 := Eval.isnil_pair (Eval.var rfl)
    have hx : Eval p env0 (.fst (.var 4)) (.nat x.val) 6 := Eval.fst (Eval.var rfl)
    have hpCall : Eval p envX (.call 26 [.var 1,.var 2,.var 3,.var 4,.var 0])
        (boolVal (Exec.binaryPathC g s v u x).1) (21+tp+p.length+1) :=
      Eval.call (Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl)
        (Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl) (Evals.nil envX)))))) h26 hp
    cases hb : (Exec.binaryPathC g s v u x).1 with
    | true =>
      have hc : Eval p envP (.var 0) (.nat 1) 1 := by simp only [envP,hb,boolVal]; exact Eval.var rfl
      have hout : Eval p envP (.pair (.var 1) .nil) (.pair (.nat x.val) .nil) 4 := Eval.pair (Eval.var rfl) (Eval.nil _)
      have hf := Eval.ite_pos (no := .call 27 [.var 2,.var 3,.var 4,.var 5,.snd (.var 6)]) (by decide) hc hout
      have hall := Eval.ite_zero (yes := .nil) hn (Eval.letE hx (Eval.letE hpCall hf))
      refine ⟨6+(6+(21+tp+p.length+1+(1+4+Nat.size 1+1)+1)+1)+1,?_,?_⟩
      · simpa [pathFindBody15,pathFindChoice15,vertexOptionVal15,natOptionVal15,List.find?_cons,hb] using hall
      · have hm : pathFindStep15 p n≤pathFindStep15 p n*((x::xs).length+1) := Nat.le_mul_of_pos_right _ (by simp)
        simp only [Nat.size_one]
        unfold pathFindStep15 at hm ⊢
        omega
    | false =>
      have hc : Eval p envP (.var 0) (.nat 0) 1 := by simp only [envP,hb,boolVal]; exact Eval.var rfl
      have hrCall : Eval p envP (.call 27 [.var 2,.var 3,.var 4,.var 5,.snd (.var 6)])
          (vertexOptionVal15 (xs.find? (fun x => (Exec.binaryPathC g s v u x).1))) (32+tr+p.length+1) :=
        Eval.call (Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl)
          (Evals.cons (Eval.var rfl) (Evals.cons (Eval.snd (Eval.var rfl)) (Evals.nil envP)))))) h27 hr
      have hf := Eval.ite_zero (yes := .pair (.var 1) .nil) hc hrCall
      have hall := Eval.ite_zero (yes := .nil) hn (Eval.letE hx (Eval.letE hpCall hf))
      refine ⟨6+(6+(21+tp+p.length+1+(1+(32+tr+p.length+1)+1)+1)+1)+1,?_,?_⟩
      · simpa [pathFindBody15,pathFindChoice15,vertexOptionVal15,natOptionVal15,List.find?_cons,hb] using hall
      · simp only [List.length_cons] at *
        unfold pathFindStep15 at *
        nlinarith

def sourcePathOption15 {n : Nat} (g : Exec.EGraph n) (s : Exec.State n) (v u : Fin n) : Option (Fin n) :=
  (Exec.findPC (Exec.binaryPathC g s v u) (Exec.ofFnC (fun x : Fin n => x)).1).1

theorem pathSearch_execution15 {n : Nat} (p : Program) (h0 : lookup p 0=some memPairBody)
    (h14 : lookup p 14=some muScanBody) (h20 : lookup p 20=some ternaryBody15)
    (h25 : lookup p 25=some binaryBody15) (h26 : lookup p 26=some pathBody15)
    (h27 : lookup p 27=some pathFindBody15)
    (h100 : lookup p 100=some Arithmetic.appendBody) (h101 : lookup p 101=some Arithmetic.rangeBody)
    (g : Exec.EGraph n) (s : Exec.State n) (hs : s.length≤3*n) (he : g.edges.length≤n*n) (v u : Fin n) :
    BoundedRun p [edgesVal g,stateVal s,.nat v.val,.nat u.val,.nat n] pathSearchBody15
      (vertexOptionVal15 (sourcePathOption15 g s v u)) (pathSearchTime15 p n) := by
  obtain ⟨t,ht,hT⟩ := pathFind_execution15 p h0 h14 h20 h25 h26 h27 g s hs he v u (List.finRange n) (by simp)
  rw [List.map_coe_finRange] at ht
  have ho : (List.finRange n).find? (fun x => (Exec.binaryPathC g s v u x).1)=sourcePathOption15 g s v u := by
    simp only [sourcePathOption15,Exec.findPC_value,(Exec.ofFnC_spec _).1]
    rfl
  rw [ho] at ht
  let env0 := [edgesVal g,stateVal s,.nat v.val,.nat u.val,.nat n]
  let envR := natsVal (List.range n)::env0
  have hrange := Arithmetic.range_body_execution p h100 h101 n
  have hr : Eval p env0 (.call 101 [.var 4]) (natsVal (List.range n))
      (7+Arithmetic.rangeTime p n+p.length+1) :=
    Eval.call (Evals.cons (Eval.var rfl) (Evals.nil env0)) h101 hrange
  have hc : Eval p envR (.call 27 [.var 1,.var 2,.var 3,.var 4,.var 0])
      (vertexOptionVal15 (sourcePathOption15 g s v u)) (21+t+p.length+1) :=
    Eval.call (Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl)
      (Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl) (Evals.nil envR)))))) h27 ht
  refine ⟨_,Eval.letE hr hc,?_⟩
  simp only [List.length_finRange] at hT
  unfold pathSearchTime15
  omega

theorem dest_source_execution15 {n : Nat} (p : Program) (h0 : lookup p 0=some memPairBody)
    (h14 : lookup p 14=some muScanBody) (h20 : lookup p 20=some ternaryBody15)
    (h25 : lookup p 25=some binaryBody15) (h26 : lookup p 26=some pathBody15)
    (h27 : lookup p 27=some pathFindBody15) (h28 : lookup p 28=some pathSearchBody15)
    (h100 : lookup p 100=some Arithmetic.appendBody) (h101 : lookup p 101=some Arithmetic.rangeBody)
    (g : Exec.EGraph n) (s : Exec.State n) (hs : s.length≤3*n) (he : g.edges.length≤n*n) (v u : Fin n) :
    BoundedRun p [edgesVal g,stateVal s,.nat v.val,.nat u.val,.nat n] destBody15
      (boolVal (Exec.destC g s v u).1) (witnessTime15 p n) := by
  obtain ⟨t,ht,hT⟩ := pathSearch_execution15 p h0 h14 h20 h25 h26 h27 h100 h101 g s hs he v u
  let env0 := [edgesVal g,stateVal s,.nat v.val,.nat u.val,.nat n]
  let result := vertexOptionVal15 (sourcePathOption15 g s v u)
  let envR := result::env0
  have hr : Eval p env0 (.call 28 [.var 0,.var 1,.var 2,.var 3,.var 4]) result (21+t+p.length+1) :=
    Eval.call (Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl)
      (Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl) (Evals.nil env0)))))) h28 ht
  have hfinish : Eval p envR (.bin .eq (.isnil (.var 0)) (.lit 0))
      (boolVal (sourcePathOption15 g s v u).isSome) 12 := by
    cases ho : sourcePathOption15 g s v u with
    | none =>
      have hn : Eval p envR (.isnil (.var 0)) (.nat 1) 2 := by
        simp only [envR,result,ho,vertexOptionVal15,natOptionVal15,Option.map_none]
        exact Eval.isnil_nil (Eval.var rfl)
      simpa [boolVal,scalarCost,evalOp,ho] using Eval.bin .eq hn (Eval.lit envR 0)
    | some w =>
      have hn : Eval p envR (.isnil (.var 0)) (.nat 0) 2 := by
        simp only [envR,result,ho,vertexOptionVal15,natOptionVal15,Option.map_some]
        exact Eval.isnil_pair (Eval.var rfl)
      simpa [boolVal,scalarCost,evalOp,ho] using Eval.bin .eq hn (Eval.lit envR 0)
  have ho : (sourcePathOption15 g s v u).isSome=(Exec.destC g s v u).1 := rfl
  rw [ho] at hfinish
  refine ⟨_,Eval.letE hr hfinish,?_⟩
  unfold witnessTime15
  omega

theorem witness_source_execution15 {n : Nat} (p : Program) (h0 : lookup p 0=some memPairBody)
    (h14 : lookup p 14=some muScanBody) (h20 : lookup p 20=some ternaryBody15)
    (h25 : lookup p 25=some binaryBody15) (h26 : lookup p 26=some pathBody15)
    (h27 : lookup p 27=some pathFindBody15) (h28 : lookup p 28=some pathSearchBody15)
    (h100 : lookup p 100=some Arithmetic.appendBody) (h101 : lookup p 101=some Arithmetic.rangeBody)
    (g : Exec.EGraph n) (s : Exec.State n) (hs : s.length≤3*n) (he : g.edges.length≤n*n) (v u : Fin n) :
    BoundedRun p [edgesVal g,stateVal s,.nat v.val,.nat u.val,.nat n] witnessBody15
      (.nat (Exec.witnessC g s v u).1.val) (witnessTime15 p n) := by
  obtain ⟨t,ht,hT⟩ := pathSearch_execution15 p h0 h14 h20 h25 h26 h27 h100 h101 g s hs he v u
  let env0 := [edgesVal g,stateVal s,.nat v.val,.nat u.val,.nat n]
  let result := vertexOptionVal15 (sourcePathOption15 g s v u)
  let envR := result::env0
  have hr : Eval p env0 (.call 28 [.var 0,.var 1,.var 2,.var 3,.var 4]) result (21+t+p.length+1) :=
    Eval.call (Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl)
      (Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl) (Evals.nil env0)))))) h28 ht
  cases ho : sourcePathOption15 g s v u with
  | none =>
    have hn : Eval p envR (.isnil (.var 0)) (.nat 1) 2 := by
      simp only [envR,result,ho,vertexOptionVal15,natOptionVal15,Option.map_none]
      exact Eval.isnil_nil (Eval.var rfl)
    have hf := Eval.ite_pos (no := .fst (.var 0)) (by decide) hn (Eval.var (p := p) (env := envR) (i := 3) rfl)
    have hout : (Exec.witnessC g s v u).1=v := by change (sourcePathOption15 g s v u).getD v=v; simp [ho]
    rw [hout]
    refine ⟨_,Eval.letE hr hf,?_⟩
    unfold witnessTime15
    norm_num
    omega
  | some w =>
    have hn : Eval p envR (.isnil (.var 0)) (.nat 0) 2 := by
      simp only [envR,result,ho,vertexOptionVal15,natOptionVal15,Option.map_some]
      exact Eval.isnil_pair (Eval.var rfl)
    have hfst : Eval p envR (.fst (.var 0)) (.nat w.val) 2 := by
      simp only [envR,result,ho,vertexOptionVal15,natOptionVal15,Option.map_some]
      exact Eval.fst (Eval.var rfl)
    have hf := Eval.ite_zero (yes := .var 3) hn hfst
    have hout : (Exec.witnessC g s v u).1=w := by change (sourcePathOption15 g s v u).getD v=w; simp [ho]
    rw [hout]
    refine ⟨_,Eval.letE hr hf,?_⟩
    unfold witnessTime15
    omega

theorem witnessTime_polynomial15 (p : Program) (n : Nat) :
    witnessTime15 p n≤10000000*(p.length+1)*(n+5)^8 := by
  have hr := Arithmetic.rangeTime_bound p n
  unfold witnessTime15 pathSearchTime15 pathFindStep15 pathTime15 ternaryTime15 binaryTime15
    muScanStep memFactor eqBudget
  unfold Arithmetic.scalarCeiling at hr ⊢
  ring_nf at hr ⊢
  omega

end SmallDiameterColoring.SIM14.Propagation
