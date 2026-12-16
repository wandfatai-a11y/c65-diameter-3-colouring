import SmallDiameterColoring.BranchProgram14

namespace SmallDiameterColoring.SIM14.Propagation

-- The new bodies use only the shared first-order instruction set.
def ternaryBody15 : Expr := .call 14 [.var 0,.pair (.var 1) .nil]

def degreeFinish15 : Expr := .ite (andExpr (.var 1) (.var 2))
  (.bin .add (.var 0) (.lit 1)) (.var 0)
def degreeQueries15 : Expr :=
  .letE (.call 20 [.var 2,.var 0])
    (.letE (.call 0 [.pair (.var 4) (.var 1),.var 2])
      (.letE (.call 21 [.var 3,.var 4,.var 5,.snd (.var 6)]) degreeFinish15))
def degreeScanBody15 : Expr := .ite (.isnil (.var 3)) (.lit 0)
  (.letE (.fst (.var 3)) degreeQueries15)
def degreeBody15 : Expr := .letE (.call 101 [.var 3])
  (.call 21 [.var 1,.var 2,.var 3,.var 0])

def natOptionVal15 : Option Nat → Value
  | none => .nil
  | some v => .pair (.nat v) .nil
def vertexOptionVal15 {n : Nat} (o : Option (Fin n)) : Value := natOptionVal15 (o.map Fin.val)

def findB1Compare15 : Expr := .bin .le (.var 4) (.var 0)
def findB1Choice15 : Expr := .ite findB1Compare15 (.pair (.var 1) .nil)
  (.call 23 [.var 2,.var 3,.var 4,.snd (.var 5),.var 6])
def findB1ScanBody15 : Expr := .ite (.isnil (.var 3)) .nil
  (.letE (.fst (.var 3))
    (.letE (.call 22 [.var 1,.var 2,.var 0,.var 5]) findB1Choice15))
-- Env: edges, state, threshold, remaining vertices, n.
def findB1Body15 : Expr := .letE (.call 101 [.var 3])
  (.call 23 [.var 1,.var 2,.var 3,.var 0,.var 4])

private theorem bVar15 (p : Program) (env : List Value) (i : Nat) (v : Value)
    (h : env[i]?=some v) : BoundedRun p env (.var i) v (i+1) := ⟨_,Eval.var h,le_rfl⟩
private theorem bMono15 {p : Program} {env : List Value} {e : Expr} {v : Value} {A B : Nat}
    (h : BoundedRun p env e v A) (hab : A≤B) : BoundedRun p env e v B := by
  obtain ⟨t,h,ht⟩ := h; exact ⟨t,h,ht.trans hab⟩
private theorem bPair15 {p : Program} {env : List Value} {a b : Expr} {v w : Value} {A B : Nat}
    (ha : BoundedRun p env a v A) (hb : BoundedRun p env b w B) :
    BoundedRun p env (.pair a b) (.pair v w) (A+B+1) := by
  obtain ⟨ta,ha,hA⟩ := ha; obtain ⟨tb,hb,hB⟩ := hb
  exact ⟨_,Eval.pair ha hb,by omega⟩
private theorem bAnd15 {p : Program} {env : List Value} {a b : Expr} {x y : Bool} {A B : Nat}
    (ha : BoundedRun p env a (boolVal x) A) (hb : BoundedRun p env b (boolVal y) B) :
    BoundedRun p env (andExpr a b) (boolVal (x&&y)) (A+B+3) := by
  obtain ⟨ta,ha,hA⟩ := ha; obtain ⟨tb,hb,hB⟩ := hb
  cases x with
  | false => exact ⟨_,Eval.ite_zero (yes := b) ha (Eval.lit env 0),by simp; omega⟩
  | true => exact ⟨_,Eval.ite_pos (no := .lit 0) (by decide) ha hb,by simp; omega⟩

def ternaryTime15 (p : Program) (n : Nat) := 2*muScanStep p n+p.length+20
def degreeStep15 (p : Program) (n : Nat) :=
  ternaryTime15 p n+memFactor p (n+3)*(n*n+1)+Arithmetic.scalarCeiling (n+3)+10*p.length+200
def degreeTime15 (p : Program) (n : Nat) :=
  Arithmetic.rangeTime p n+degreeStep15 p n*(n+1)+2*p.length+30
def thresholdTariff15 (n d : Nat) := 1+(d.size+n+3)^3
def findB1Step15 (p : Program) (n d : Nat) := degreeTime15 p n+thresholdTariff15 n d+3*p.length+100
def findB1Time15 (p : Program) (n d : Nat) :=
  Arithmetic.rangeTime p n+findB1Step15 p n d*(n+1)+2*p.length+30

theorem ternary_body_execution15 {n : Nat} (p : Program) (h0 : lookup p 0=some memPairBody)
    (h14 : lookup p 14=some muScanBody) (s : Exec.State n) (hs : s.length≤3*n) (v : Fin n) :
    BoundedRun p [stateVal s,.nat v.val] ternaryBody15 (boolVal (Exec.ternaryC s v).1)
      (ternaryTime15 p n) := by
  obtain ⟨t,ht,hT⟩ := muScan_body_execution p h0 h14 s hs [v] (by have hv := v.isLt; simp; omega)
  have hc : Eval p [stateVal s,.nat v.val] (.call 14 [.var 0,.pair (.var 1) .nil])
      (.nat ([v].countP (fun w => (Exec.ternaryC s w).1))) (8+t+p.length+1) :=
    Eval.call (Evals.cons (Eval.var rfl) (Evals.cons (Eval.pair (Eval.var rfl) (Eval.nil _)) (Evals.nil _))) h14 ht
  refine ⟨8+t+p.length+1,?_,?_⟩
  · simpa [ternaryBody15,boolVal,List.countP_cons,List.countP_nil] using hc
  · simp only [List.length_cons,List.length_nil] at hT
    unfold ternaryTime15
    omega

theorem edge_query_execution15 {n : Nat} (p : Program) (h0 : lookup p 0=some memPairBody)
    (g : Exec.EGraph n) (he : g.edges.length≤n*n) (u v : Fin n)
    (env : List Value) (i j k : Nat)
    (hu : env[i]?=some (.nat u.val)) (hv : env[j]?=some (.nat v.val))
    (hg : env[k]?=some (edgesVal g)) :
    BoundedRun p env (.call 0 [.pair (.var i) (.var j),.var k])
      (boolVal (Exec.memC (u,v) g.edges).1)
      (memFactor p (n+3)*(n*n+1)+p.length+i+j+k+10) := by
  have hxs : ∀x∈g.edges.map indexPair,x.1≤n+3 ∧ x.2≤n+3 := by
    intro x hx; obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hx
    have h1 := a.1.isLt; have h2 := a.2.isLt
    simp only [indexPair]; omega
  obtain ⟨t,ht,hT⟩ := memPair_body_execution p h0 (indexPair (u,v)) (g.edges.map indexPair) (n+3)
    (by have h1 := u.isLt; have h2 := v.isLt; simp only [indexPair]; omega) hxs
  rw [memC_indexPair] at ht hT
  have hm := Exec.memC_bound (u,v) g.edges
  have hb : t≤memFactor p (n+3)*(n*n+1) :=
    hT.trans (Nat.mul_le_mul_left _ (hm.trans (by omega)))
  refine ⟨_,Eval.call (Evals.cons (Eval.pair (Eval.var hu) (Eval.var hv))
    (Evals.cons (Eval.var hg) (Evals.nil env))) h0 ht,?_⟩
  omega

set_option maxHeartbeats 3000000 in
theorem degreeScan_execution15 {n : Nat} (p : Program) (h0 : lookup p 0=some memPairBody)
    (h14 : lookup p 14=some muScanBody) (h20 : lookup p 20=some ternaryBody15)
    (h21 : lookup p 21=some degreeScanBody15) (g : Exec.EGraph n) (s : Exec.State n)
    (hs : s.length≤3*n) (he : g.edges.length≤n*n) (u : Fin n)
    (vs : List (Fin n)) (hlen : vs.length≤n) :
    BoundedRun p [edgesVal g,stateVal s,.nat u.val,natsVal (vs.map Fin.val)] degreeScanBody15
      (.nat (vs.countP (fun v => (Exec.memC (u,v) g.edges).1 && (Exec.ternaryC s v).1)))
      (degreeStep15 p n*(vs.length+1)) := by
  induction vs with
  | nil =>
    refine ⟨8,?_,?_⟩
    · simpa [degreeScanBody15,natsVal,Nat.size_one] using Eval.ite_pos
        (no := .letE (.fst (.var 3)) degreeQueries15) (by decide)
        (Eval.isnil_nil (Eval.var (p := p) (env := [edgesVal g,stateVal s,.nat u.val,.nil]) (i := 3) rfl))
        (Eval.lit _ 0)
    · simp [degreeStep15]
  | cons v vs ih =>
    obtain ⟨tr,hr,hR⟩ := ih (by simpa using (show vs.length≤n by simpa only [List.length_cons] using Nat.le_trans (Nat.le_succ _) hlen))
    let rest := vs.countP (fun w => (Exec.memC (u,w) g.edges).1 && (Exec.ternaryC s w).1)
    let env0 := [edgesVal g,stateVal s,.nat u.val,natsVal ((v::vs).map Fin.val)]
    let envV := Value.nat v.val::env0
    let envT := boolVal (Exec.ternaryC s v).1::envV
    let envE := boolVal (Exec.memC (u,v) g.edges).1::envT
    let envR := Value.nat rest::envE
    obtain ⟨tt,ht,hT⟩ := ternary_body_execution15 p h0 h14 s hs v
    have htCall : Eval p envV (.call 20 [.var 2,.var 0]) (boolVal (Exec.ternaryC s v).1)
        (7+tt+p.length+1) :=
      Eval.call (Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl) (Evals.nil envV))) h20 ht
    obtain ⟨te,hE,hEB⟩ := edge_query_execution15 p h0 g he u v envT 4 1 2 rfl rfl rfl
    have hrCall : Eval p envE (.call 21 [.var 3,.var 4,.var 5,.snd (.var 6)]) (.nat rest)
        (28+tr+p.length+1) :=
      Eval.call (Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl)
        (Evals.cons (Eval.snd (Eval.var rfl)) (Evals.nil envE))))) h21 hr
    obtain ⟨tc,hc,hC⟩ := bAnd15
      (bVar15 p envR 1 _ rfl) (bVar15 p envR 2 _ rfl)
    have hrest : rest≤n := (show rest≤vs.length from List.countP_le_length).trans
      (by have := hlen; simp only [List.length_cons] at this; omega)
    have hAddBound : scalarCost .add rest 1≤Arithmetic.scalarCeiling (n+3) := by
      apply Arithmetic.scalarCost_bound <;> (try simp only [evalOp]) <;> omega
    have hn : Eval p env0 (.isnil (.var 3)) (.nat 0) 5 := Eval.isnil_pair (Eval.var rfl)
    have hu : Eval p env0 (.fst (.var 3)) (.nat v.val) 5 := Eval.fst (Eval.var rfl)
    cases hb : ((Exec.memC (u,v) g.edges).1 && (Exec.ternaryC s v).1) with
    | false =>
      rw [hb] at hc
      have hf := Eval.ite_zero (yes := .bin .add (.var 0) (.lit 1)) hc (Eval.var (p := p) (env := envR) (i := 0) rfl)
      have hall := Eval.ite_zero (yes := .lit 0) hn (Eval.letE hu (Eval.letE htCall (Eval.letE hE (Eval.letE hrCall hf))))
      refine ⟨5+(5+(7+tt+p.length+1+(te+(28+tr+p.length+1+(tc+1+1)+1)+1)+1)+1)+1,?_,?_⟩
      · simpa only [degreeScanBody15,degreeQueries15,degreeFinish15,List.countP_cons,hb,ite_false] using hall
      · simp only [List.length_cons] at *
        unfold degreeStep15 at *
        nlinarith
    | true =>
      rw [hb] at hc
      have hadd : Eval p envR (.bin .add (.var 0) (.lit 1)) (.nat (rest+1))
          (3+scalarCost .add rest 1) := by
        simpa only [Nat.size_one] using Eval.bin .add (Eval.var (p := p) (env := envR) (i := 0) rfl) (Eval.lit envR 1)
      have hf := Eval.ite_pos (no := .var 0) (by decide) hc hadd
      have hall := Eval.ite_zero (yes := .lit 0) hn (Eval.letE hu (Eval.letE htCall (Eval.letE hE (Eval.letE hrCall hf))))
      refine ⟨5+(5+(7+tt+p.length+1+(te+(28+tr+p.length+1+
        (tc+(3+scalarCost .add rest 1)+Nat.size 1+1)+1)+1)+1)+1)+1,?_,?_⟩
      · simpa only [degreeScanBody15,degreeQueries15,degreeFinish15,List.countP_cons,hb,ite_true] using hall
      · simp only [List.length_cons,Nat.size_one] at *
        unfold degreeStep15 at *
        nlinarith

theorem degree_source_execution15 {n : Nat} (p : Program) (h0 : lookup p 0=some memPairBody)
    (h14 : lookup p 14=some muScanBody) (h20 : lookup p 20=some ternaryBody15)
    (h21 : lookup p 21=some degreeScanBody15) (h100 : lookup p 100=some Arithmetic.appendBody)
    (h101 : lookup p 101=some Arithmetic.rangeBody)
    (g : Exec.EGraph n) (s : Exec.State n) (hs : s.length≤3*n) (he : g.edges.length≤n*n) (u : Fin n) :
    BoundedRun p [edgesVal g,stateVal s,.nat u.val,.nat n] degreeBody15 (.nat (Exec.degreeUC g s u).1)
      (degreeTime15 p n) := by
  obtain ⟨ts,ht,hT⟩ := degreeScan_execution15 p h0 h14 h20 h21 g s hs he u (List.finRange n) (by simp)
  rw [List.map_coe_finRange] at ht
  have hout : (List.finRange n).countP (fun v => (Exec.memC (u,v) g.edges).1 && (Exec.ternaryC s v).1)=(Exec.degreeUC g s u).1 := by
    simp only [Exec.degreeUC,Exec.countPC_value,(Exec.ofFnC_spec _).1]
    rfl
  rw [hout] at ht
  have hrange := Arithmetic.range_body_execution p h100 h101 n
  let env0 := [edgesVal g,stateVal s,.nat u.val,.nat n]
  let env1 := natsVal (List.range n)::env0
  have hr : Eval p env0 (.call 101 [.var 3]) (natsVal (List.range n))
      (6+Arithmetic.rangeTime p n+p.length+1) :=
    Eval.call (Evals.cons (Eval.var rfl) (Evals.nil env0)) h101 hrange
  have hc : Eval p env1 (.call 21 [.var 1,.var 2,.var 3,.var 0]) (.nat (Exec.degreeUC g s u).1)
      (15+ts+p.length+1) :=
    Eval.call (Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl)
      (Evals.cons (Eval.var rfl) (Evals.nil env1))))) h21 ht
  refine ⟨_,Eval.letE hr hc,?_⟩
  simp only [List.length_finRange] at hT
  unfold degreeTime15
  omega

theorem degree_value_le15 {n : Nat} (g : Exec.EGraph n) (s : Exec.State n) (u : Fin n) :
    (Exec.degreeUC g s u).1≤n := by
  rw [Exec.degreeUC_value]
  unfold Exec.degreeU
  exact List.countP_le_length.trans (by simp [List.finRange])

theorem threshold_scalar_bound15 (n d r : Nat) (hr : r≤n) :
    scalarCost .le d r≤thresholdTariff15 n d := by
  have hs : r.size≤r := Nat.size_le.mpr (Nat.lt_two_pow_self (n := r))
  have hres : (evalOp .le d r).size≤1 := by by_cases h : d≤r <;> simp [evalOp,h]
  unfold scalarCost thresholdTariff15
  exact Nat.add_le_add_left (Nat.pow_le_pow_left (by omega) 3) 1

set_option maxHeartbeats 3000000 in
theorem findB1Scan_execution15 {n : Nat} (p : Program) (h0 : lookup p 0=some memPairBody)
    (h14 : lookup p 14=some muScanBody) (h20 : lookup p 20=some ternaryBody15)
    (h21 : lookup p 21=some degreeScanBody15) (h22 : lookup p 22=some degreeBody15)
    (h23 : lookup p 23=some findB1ScanBody15)
    (h100 : lookup p 100=some Arithmetic.appendBody) (h101 : lookup p 101=some Arithmetic.rangeBody)
    (g : Exec.EGraph n) (s : Exec.State n) (hs : s.length≤3*n) (he : g.edges.length≤n*n)
    (d : Nat) (vs : List (Fin n)) (hlen : vs.length≤n) :
    BoundedRun p [edgesVal g,stateVal s,.nat d,natsVal (vs.map Fin.val),.nat n] findB1ScanBody15
      (vertexOptionVal15 (vs.find? (fun v => decide (d≤(Exec.degreeUC g s v).1))))
      (findB1Step15 p n d*(vs.length+1)) := by
  induction vs with
  | nil =>
    refine ⟨8,?_,?_⟩
    · simpa [findB1ScanBody15,vertexOptionVal15,natOptionVal15,Nat.size_one] using Eval.ite_pos
        (no := .letE (.fst (.var 3)) (.letE (.call 22 [.var 1,.var 2,.var 0,.var 5]) findB1Choice15))
        (by decide) (Eval.isnil_nil (Eval.var (p := p)
          (env := [edgesVal g,stateVal s,.nat d,.nil,.nat n]) (i := 3) rfl)) (Eval.nil _)
    · simp [findB1Step15]
  | cons v vs ih =>
    obtain ⟨tr,hr,hR⟩ := ih (by have := hlen; simp only [List.length_cons] at this; omega)
    obtain ⟨td,hd,hD⟩ := degree_source_execution15 p h0 h14 h20 h21 h100 h101 g s hs he v
    let deg := (Exec.degreeUC g s v).1
    let env0 := [edgesVal g,stateVal s,.nat d,natsVal ((v::vs).map Fin.val),.nat n]
    let envV := Value.nat v.val::env0
    let envD := Value.nat deg::envV
    have hn : Eval p env0 (.isnil (.var 3)) (.nat 0) 5 := Eval.isnil_pair (Eval.var rfl)
    have hv : Eval p env0 (.fst (.var 3)) (.nat v.val) 5 := Eval.fst (Eval.var rfl)
    have hdCall : Eval p envV (.call 22 [.var 1,.var 2,.var 0,.var 5]) (.nat deg)
        (17+td+p.length+1) :=
      Eval.call (Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl)
        (Evals.cons (Eval.var rfl) (Evals.nil envV))))) h22 hd
    have hc : Eval p envD findB1Compare15 (.nat (evalOp .le d deg)) (6+scalarCost .le d deg) :=
      Eval.bin .le (Eval.var rfl) (Eval.var rfl)
    have hC := threshold_scalar_bound15 n d deg (degree_value_le15 g s v)
    by_cases hyes : d≤deg
    · rw [show evalOp .le d deg=1 by simp [evalOp,hyes]] at hc
      have hvpair : Eval p envD (.pair (.var 1) .nil) (.pair (.nat v.val) .nil) 4 :=
        Eval.pair (Eval.var rfl) (Eval.nil _)
      have hf := Eval.ite_pos (no := .call 23 [.var 2,.var 3,.var 4,.snd (.var 5),.var 6]) (by decide) hc hvpair
      have hall := Eval.ite_zero (yes := .nil) hn (Eval.letE hv (Eval.letE hdCall hf))
      refine ⟨5+(5+(17+td+p.length+1+(6+scalarCost .le d deg+4+Nat.size 1+1)+1)+1)+1,?_,?_⟩
      · simpa [findB1ScanBody15,findB1Choice15,vertexOptionVal15,natOptionVal15,List.find?_cons,hyes,deg] using hall
      · simp only [Nat.size_one,List.length_cons]
        have hm : findB1Step15 p n d≤findB1Step15 p n d*(vs.length+1+1) :=
          Nat.le_mul_of_pos_right _ (by omega)
        unfold findB1Step15 at hm ⊢
        omega
    · rw [show evalOp .le d deg=0 by simp [evalOp,hyes]] at hc
      have hrCall : Eval p envD (.call 23 [.var 2,.var 3,.var 4,.snd (.var 5),.var 6])
          (vertexOptionVal15 (vs.find? (fun v => decide (d≤(Exec.degreeUC g s v).1))))
          (32+tr+p.length+1) :=
        Eval.call (Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl)
          (Evals.cons (Eval.snd (Eval.var rfl)) (Evals.cons (Eval.var rfl) (Evals.nil envD)))))) h23 hr
      have hf := Eval.ite_zero (yes := .pair (.var 1) .nil) hc hrCall
      have hall := Eval.ite_zero (yes := .nil) hn (Eval.letE hv (Eval.letE hdCall hf))
      refine ⟨5+(5+(17+td+p.length+1+(6+scalarCost .le d deg+(32+tr+p.length+1)+1)+1)+1)+1,?_,?_⟩
      · simpa [findB1ScanBody15,findB1Choice15,vertexOptionVal15,natOptionVal15,List.find?_cons,hyes,deg] using hall
      · simp only [List.length_cons] at *
        unfold findB1Step15 at *
        nlinarith

theorem findB1_source_execution15 {n : Nat} (p : Program) (h0 : lookup p 0=some memPairBody)
    (h14 : lookup p 14=some muScanBody) (h20 : lookup p 20=some ternaryBody15)
    (h21 : lookup p 21=some degreeScanBody15) (h22 : lookup p 22=some degreeBody15)
    (h23 : lookup p 23=some findB1ScanBody15)
    (h100 : lookup p 100=some Arithmetic.appendBody) (h101 : lookup p 101=some Arithmetic.rangeBody)
    (g : Exec.EGraph n) (s : Exec.State n) (hs : s.length≤3*n) (he : g.edges.length≤n*n) (d : Nat) :
    BoundedRun p [edgesVal g,stateVal s,.nat d,.nat n] findB1Body15
      (vertexOptionVal15 (Exec.findB1C g s d).1) (findB1Time15 p n d) := by
  obtain ⟨t,ht,hT⟩ := findB1Scan_execution15 p h0 h14 h20 h21 h22 h23 h100 h101 g s hs he d (List.finRange n) (by simp)
  rw [List.map_coe_finRange] at ht
  have hout : (List.finRange n).find? (fun v => decide (d≤(Exec.degreeUC g s v).1))=(Exec.findB1C g s d).1 := by
    simp only [Exec.findB1C,Exec.findPC_value,(Exec.ofFnC_spec _).1]
    rfl
  rw [hout] at ht
  let env0 := [edgesVal g,stateVal s,.nat d,.nat n]
  let envR := natsVal (List.range n)::env0
  have hrange := Arithmetic.range_body_execution p h100 h101 n
  have hr : Eval p env0 (.call 101 [.var 3]) (natsVal (List.range n))
      (6+Arithmetic.rangeTime p n+p.length+1) :=
    Eval.call (Evals.cons (Eval.var rfl) (Evals.nil env0)) h101 hrange
  have hc : Eval p envR (.call 23 [.var 1,.var 2,.var 3,.var 0,.var 4])
      (vertexOptionVal15 (Exec.findB1C g s d).1) (21+t+p.length+1) :=
    Eval.call (Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl)
      (Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl) (Evals.nil envR)))))) h23 ht
  refine ⟨_,Eval.letE hr hc,?_⟩
  simp only [List.length_finRange] at hT
  unfold findB1Time15
  omega

theorem degreeTime_polynomial15 (p : Program) (n : Nat) :
    degreeTime15 p n≤10000000*(p.length+1)*(n+5)^7 := by
  have hr := Arithmetic.rangeTime_bound p n
  unfold degreeTime15 degreeStep15 ternaryTime15 muScanStep memFactor eqBudget
  unfold Arithmetic.scalarCeiling at hr ⊢
  ring_nf at hr ⊢
  omega

set_option maxHeartbeats 3000000 in
theorem findB1Time_polynomial15 (p : Program) (n d : Nat) :
    findB1Time15 p n d≤100000000*(p.length+1)*(n+d.size+5)^8 := by
  have hd := degreeTime_polynomial15 p n
  have hr := Arithmetic.rangeTime_bound p n
  have hmajor : findB1Time15 p n d≤Arithmetic.rangeTime p n+
      (10000000*(p.length+1)*(n+5)^7+thresholdTariff15 n d+3*p.length+100)*(n+1)+2*p.length+30 := by
    unfold findB1Time15 findB1Step15
    gcongr
  apply hmajor.trans
  unfold thresholdTariff15
  unfold Arithmetic.scalarCeiling at hr
  ring_nf at hr ⊢
  omega

end SmallDiameterColoring.SIM14.Propagation
