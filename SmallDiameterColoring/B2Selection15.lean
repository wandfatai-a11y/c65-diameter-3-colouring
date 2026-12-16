import SmallDiameterColoring.B2Counts15

namespace SmallDiameterColoring.SIM14.Propagation

private theorem choiceAnd15 {p : Program} {env : List Value} {a b : Expr} {x y : Bool} {A B : Nat}
    (ha : BoundedRun p env a (boolVal x) A) (hb : BoundedRun p env b (boolVal y) B) :
    BoundedRun p env (andExpr a b) (boolVal (x&&y)) (A+B+3) := by
  obtain ⟨ta,ha,hA⟩ := ha; obtain ⟨tb,hb,hB⟩ := hb
  cases x with
  | false => exact ⟨_,Eval.ite_zero (yes := b) ha (Eval.lit env 0),by simp; omega⟩
  | true => exact ⟨_,Eval.ite_pos (no := .lit 0) (by decide) ha hb,by simp; omega⟩
private theorem choiceIf15 {p : Program} {env : List Value} {e yes no : Expr} {x : Bool} {v w : Value} {A B C : Nat}
    (he : BoundedRun p env e (boolVal x) A) (hy : BoundedRun p env yes v B) (hn : BoundedRun p env no w C) :
    BoundedRun p env (.ite e yes no) (if x then v else w) (A+B+C+3) := by
  obtain ⟨te,he,hA⟩ := he; obtain ⟨ty,hy,hB⟩ := hy; obtain ⟨tn,hn,hC⟩ := hn
  cases x with
  | false => exact ⟨_,Eval.ite_zero (yes := yes) he hn,by omega⟩
  | true => exact ⟨_,Eval.ite_pos (no := no) (by decide) he hy,by simp; omega⟩

def bestChecks15 : Expr :=
  .ite (andExpr (.bin .le (.var 1) (.var 2)) (.bin .le (.var 0) (.var 2))) (.lit 0)
    (.ite (.bin .le (.var 0) (.var 1)) (.lit 1) (.lit 2))
def bestColorBody15 : Expr :=
  .letE (.call 34 [.var 0,.var 1,.var 2,.lit 0,.var 3])
    (.letE (.call 34 [.var 1,.var 2,.var 3,.lit 1,.var 4])
      (.letE (.call 34 [.var 2,.var 3,.var 4,.lit 2,.var 5]) bestChecks15))
def bestColorTime15 (p : Program) (n : Nat) := 3*hitsTime15 p n+3*Arithmetic.scalarCeiling (n+3)+10*p.length+300

theorem best_checks_execution15 (p : Program) (n a b c : Nat) (ha : a≤n) (hb : b≤n) (hc : c≤n)
    (g s : Value) (v : Nat) :
    BoundedRun p [.nat c,.nat b,.nat a,g,s,.nat v,.nat n] bestChecks15
      (.nat (if b≤a ∧ c≤a then 0 else if c≤b then 1 else 2)) (3*Arithmetic.scalarCeiling (n+3)+100) := by
  let env := [Value.nat c,.nat b,.nat a,g,s,.nat v,.nat n]
  have hBA : BoundedRun p env (.bin .le (.var 1) (.var 2)) (boolVal (decide (b≤a)))
      (Arithmetic.scalarCeiling (n+3)+5) := by
    refine ⟨5+scalarCost .le b a,?_,?_⟩
    · simpa [evalOp,boolVal] using Eval.bin .le (Eval.var (p := p) (env := env) (i := 1) rfl) (Eval.var (i := 2) rfl)
    · have hh : scalarCost .le b a≤Arithmetic.scalarCeiling (n+3) := by
        apply Arithmetic.scalarCost_bound <;> (try simp only [evalOp]) <;> (try split) <;> omega
      omega
  have hCA : BoundedRun p env (.bin .le (.var 0) (.var 2)) (boolVal (decide (c≤a)))
      (Arithmetic.scalarCeiling (n+3)+4) := by
    refine ⟨4+scalarCost .le c a,?_,?_⟩
    · simpa [evalOp,boolVal] using Eval.bin .le (Eval.var (p := p) (env := env) (i := 0) rfl) (Eval.var (i := 2) rfl)
    · have hh : scalarCost .le c a≤Arithmetic.scalarCeiling (n+3) := by
        apply Arithmetic.scalarCost_bound <;> (try simp only [evalOp]) <;> (try split) <;> omega
      omega
  have hCB : BoundedRun p env (.bin .le (.var 0) (.var 1)) (boolVal (decide (c≤b)))
      (Arithmetic.scalarCeiling (n+3)+3) := by
    refine ⟨3+scalarCost .le c b,?_,?_⟩
    · simpa [evalOp,boolVal] using Eval.bin .le (Eval.var (p := p) (env := env) (i := 0) rfl) (Eval.var (i := 1) rfl)
    · have hh : scalarCost .le c b≤Arithmetic.scalarCeiling (n+3) := by
        apply Arithmetic.scalarCost_bound <;> (try simp only [evalOp]) <;> (try split) <;> omega
      omega
  have hzero : BoundedRun p env (.lit 0) (.nat 0) 1 := ⟨_,Eval.lit env 0,by simp⟩
  have hone : BoundedRun p env (.lit 1) (.nat 1) 2 := ⟨_,Eval.lit env 1,by simp⟩
  have htwo : BoundedRun p env (.lit 2) (.nat 2) 4 := by
    refine ⟨_,Eval.lit env 2,?_⟩
    have hsize : Nat.size 2≤2 := by exact Nat.size_le.mpr (by decide)
    omega
  obtain ⟨t,ht,hT⟩ := choiceIf15 (choiceAnd15 hBA hCA) hzero (choiceIf15 hCB hone htwo)
  refine ⟨t,?_,by omega⟩
  by_cases hab : b≤a ∧ c≤a <;> by_cases hcb : c≤b <;>
    simpa [bestChecks15,hab,hcb,Bool.and_eq_true] using ht

theorem bestColor_source_execution15 {n : Nat} (p : Program) (h0 : lookup p 0=some memPairBody)
    (h14 : lookup p 14=some muScanBody) (h20 : lookup p 20=some ternaryBody15)
    (h25 : lookup p 25=some binaryBody15) (h26 : lookup p 26=some pathBody15)
    (h27 : lookup p 27=some pathFindBody15) (h28 : lookup p 28=some pathSearchBody15)
    (h29 : lookup p 29=some destBody15) (h30 : lookup p 30=some witnessBody15)
    (h33 : lookup p 33=some hitsScanBody15) (h34 : lookup p 34=some hitsBody15)
    (h100 : lookup p 100=some Arithmetic.appendBody) (h101 : lookup p 101=some Arithmetic.rangeBody)
    (g : Exec.EGraph n) (s : Exec.State n) (hs : s.length≤3*n) (he : g.edges.length≤n*n) (v : Fin n) :
    BoundedRun p [edgesVal g,stateVal s,.nat v.val,.nat n] bestColorBody15
      (.nat (Exec.bestColorC g s v).1.val) (bestColorTime15 p n) := by
  let a := (Exec.hitsC g s v (0 : Color)).1
  let b := (Exec.hitsC g s v (1 : Color)).1
  let c := (Exec.hitsC g s v (2 : Color)).1
  let env0 := [edgesVal g,stateVal s,.nat v.val,.nat n]
  let envA := Value.nat a::env0
  let envB := Value.nat b::envA
  obtain ⟨ta,ha,hA⟩ := hits_source_execution15 p h0 h14 h20 h25 h26 h27 h28 h29 h30 h33 h100 h101 g s hs he v 0
  obtain ⟨tb,hb,hB⟩ := hits_source_execution15 p h0 h14 h20 h25 h26 h27 h28 h29 h30 h33 h100 h101 g s hs he v 1
  obtain ⟨tc,hc,hC⟩ := hits_source_execution15 p h0 h14 h20 h25 h26 h27 h28 h29 h30 h33 h100 h101 g s hs he v 2
  have haCall : Eval p env0 (.call 34 [.var 0,.var 1,.var 2,.lit 0,.var 3]) (.nat a) (17+ta+p.length+1) := by
    simpa only [Nat.size_zero] using Eval.call (Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl)
      (Evals.cons (Eval.lit env0 0) (Evals.cons (Eval.var rfl) (Evals.nil env0)))))) h34 ha
  have hbCall : Eval p envA (.call 34 [.var 1,.var 2,.var 3,.lit 1,.var 4]) (.nat b) (22+tb+p.length+1) := by
    simpa only [Nat.size_one] using Eval.call (Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl)
      (Evals.cons (Eval.var rfl) (Evals.cons (Eval.lit envA 1) (Evals.cons (Eval.var rfl) (Evals.nil envA)))))) h34 hb
  have hcCall : Eval p envB (.call 34 [.var 2,.var 3,.var 4,.lit 2,.var 5]) (.nat c)
      (27+tc+p.length+1) := by
    have h2 : Nat.size 2=2 := by simpa using (Nat.size_pow (n := 1))
    have hE : Eval p envB (.var 2) (edgesVal g) 3 := Eval.var rfl
    have hS : Eval p envB (.var 3) (stateVal s) 4 := Eval.var rfl
    have hV : Eval p envB (.var 4) (.nat v.val) 5 := Eval.var rfl
    have hN : Eval p envB (.var 5) (.nat n) 6 := Eval.var rfl
    have hargs := Evals.cons hE (Evals.cons hS (Evals.cons hV
      (Evals.cons (Eval.lit envB 2) (Evals.cons hN (Evals.nil envB)))))
    have hcall := Eval.call hargs h34 hc
    convert hcall using 1 <;> simp [h2] <;> omega
  obtain ⟨tf,hf,hF⟩ := best_checks_execution15 p n a b c (hits_value_le15 g s v 0)
    (hits_value_le15 g s v 1) (hits_value_le15 g s v 2) (edgesVal g) (stateVal s) v.val
  have hall := Eval.letE haCall (Eval.letE hbCall (Eval.letE hcCall hf))
  refine ⟨17+ta+p.length+1+(22+tb+p.length+1+
    (27+tc+p.length+1+tf+1)+1)+1,?_,?_⟩
  · convert hall using 1
    simp only [Exec.bestColorC]
    split_ifs <;> rfl
  · have hsize : Nat.size 2≤2 := Nat.size_le.mpr (by decide)
    unfold bestColorTime15
    omega

def findB2Check15 : Expr := andExpr (.var 1) (.bin .le (.var 5) (.var 0))
def findB2Choice15 : Expr := .ite findB2Check15 (.pair (.var 2) .nil)
  (.call 36 [.var 3,.var 4,.var 5,.snd (.var 6),.var 7])
def findB2ScanBody15 : Expr := .ite (.isnil (.var 3)) .nil
  (.letE (.fst (.var 3))
    (.letE (.call 20 [.var 2,.var 0])
      (.letE (.call 32 [.var 2,.var 3,.var 1,.var 6]) findB2Choice15)))
def findB2Body15 : Expr := .letE (.call 101 [.var 3])
  (.call 36 [.var 1,.var 2,.var 3,.var 0,.var 4])
def findB2Step15 (p : Program) (n e : Nat) := ternaryTime15 p n+destCountTime15 p n+
  thresholdTariff15 n e+4*p.length+300
def findB2Time15 (p : Program) (n e : Nat) :=
  Arithmetic.rangeTime p n+findB2Step15 p n e*(n+1)+2*p.length+50

def sourceB2Flag15 {n : Nat} (g : Exec.EGraph n) (s : Exec.State n) (e : Nat) (v : Fin n) :=
  (Exec.ternaryC s v).1 && decide (e≤(Exec.destCountC g s v).1)

set_option maxHeartbeats 4000000 in
theorem findB2Scan_execution15 {n : Nat} (p : Program) (h0 : lookup p 0=some memPairBody)
    (h14 : lookup p 14=some muScanBody) (h20 : lookup p 20=some ternaryBody15)
    (h25 : lookup p 25=some binaryBody15) (h26 : lookup p 26=some pathBody15)
    (h27 : lookup p 27=some pathFindBody15) (h28 : lookup p 28=some pathSearchBody15)
    (h29 : lookup p 29=some destBody15) (h31 : lookup p 31=some destCountScanBody15)
    (h32 : lookup p 32=some destCountBody15) (h36 : lookup p 36=some findB2ScanBody15)
    (h100 : lookup p 100=some Arithmetic.appendBody) (h101 : lookup p 101=some Arithmetic.rangeBody)
    (g : Exec.EGraph n) (s : Exec.State n) (hs : s.length≤3*n) (he : g.edges.length≤n*n)
    (e : Nat) (vs : List (Fin n)) (hlen : vs.length≤n) :
    BoundedRun p [edgesVal g,stateVal s,.nat e,natsVal (vs.map Fin.val),.nat n] findB2ScanBody15
      (vertexOptionVal15 (vs.find? (sourceB2Flag15 g s e))) (findB2Step15 p n e*(vs.length+1)) := by
  induction vs with
  | nil =>
    have hn : Eval p [edgesVal g,stateVal s,.nat e,.nil,.nat n] (.isnil (.var 3)) (.nat 1) 5 := Eval.isnil_nil (Eval.var rfl)
    refine ⟨8,?_,?_⟩
    · simpa [findB2ScanBody15,vertexOptionVal15,natOptionVal15,Nat.size_one] using Eval.ite_pos
        (no := .letE (.fst (.var 3)) (.letE (.call 20 [.var 2,.var 0])
          (.letE (.call 32 [.var 2,.var 3,.var 1,.var 6]) findB2Choice15))) (by decide) hn (Eval.nil _)
    · simp [findB2Step15]
  | cons v vs ih =>
    obtain ⟨tr,hr,hR⟩ := ih (by have := hlen; simp only [List.length_cons] at this; omega)
    obtain ⟨tt,ht,hT⟩ := ternary_body_execution15 p h0 h14 s hs v
    obtain ⟨td,hd,hD⟩ := destCount_source_execution15 p h0 h14 h20 h25 h26 h27 h28 h29 h31 h100 h101 g s hs he v
    let count := (Exec.destCountC g s v).1
    let env0 := [edgesVal g,stateVal s,.nat e,natsVal ((v::vs).map Fin.val),.nat n]
    let envV := Value.nat v.val::env0
    let envT := boolVal (Exec.ternaryC s v).1::envV
    let envD := Value.nat count::envT
    have hn : Eval p env0 (.isnil (.var 3)) (.nat 0) 5 := Eval.isnil_pair (Eval.var rfl)
    have hv : Eval p env0 (.fst (.var 3)) (.nat v.val) 5 := Eval.fst (Eval.var rfl)
    have htCall : Eval p envV (.call 20 [.var 2,.var 0]) (boolVal (Exec.ternaryC s v).1) (7+tt+p.length+1) :=
      Eval.call (Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl) (Evals.nil envV))) h20 ht
    have hdCall : Eval p envT (.call 32 [.var 2,.var 3,.var 1,.var 6]) (.nat count) (21+td+p.length+1) :=
      Eval.call (Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl)
        (Evals.cons (Eval.var rfl) (Evals.nil envT))))) h32 hd
    have hcmp : BoundedRun p envD (.bin .le (.var 5) (.var 0)) (boolVal (decide (e≤count)))
        (thresholdTariff15 n e+7) := by
      refine ⟨7+scalarCost .le e count,?_,?_⟩
      · simpa [evalOp,boolVal] using Eval.bin .le (Eval.var (p := p) (env := envD) (i := 5) rfl) (Eval.var (i := 0) rfl)
      · have hh := threshold_scalar_bound15 n e count (destCount_value_le15 g s v)
        omega
    have hternary : BoundedRun p envD (.var 1) (boolVal (Exec.ternaryC s v).1) 2 := ⟨_,Eval.var rfl,le_rfl⟩
    obtain ⟨tc,hc,hC⟩ := choiceAnd15 hternary hcmp
    change Eval p envD findB2Check15 (boolVal (sourceB2Flag15 g s e v)) tc at hc
    cases hb : sourceB2Flag15 g s e v with
    | true =>
      rw [hb] at hc
      have hout : Eval p envD (.pair (.var 2) .nil) (.pair (.nat v.val) .nil) 5 := Eval.pair (Eval.var rfl) (Eval.nil _)
      have hf := Eval.ite_pos (no := .call 36 [.var 3,.var 4,.var 5,.snd (.var 6),.var 7]) (by decide) hc hout
      have hall := Eval.ite_zero (yes := .nil) hn (Eval.letE hv (Eval.letE htCall (Eval.letE hdCall hf)))
      refine ⟨5+(5+(7+tt+p.length+1+(21+td+p.length+1+(tc+5+Nat.size 1+1)+1)+1)+1)+1,?_,?_⟩
      · simpa only [findB2ScanBody15,findB2Choice15,vertexOptionVal15,natOptionVal15,List.find?_cons,hb,
          ite_true,Option.map_some] using hall
      · have hm : findB2Step15 p n e≤findB2Step15 p n e*((v::vs).length+1) := Nat.le_mul_of_pos_right _ (by simp)
        simp only [Nat.size_one]
        unfold findB2Step15 at hm ⊢
        omega
    | false =>
      rw [hb] at hc
      have hrCall : Eval p envD (.call 36 [.var 3,.var 4,.var 5,.snd (.var 6),.var 7])
          (vertexOptionVal15 (vs.find? (sourceB2Flag15 g s e))) (37+tr+p.length+1) :=
        Eval.call (Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl)
          (Evals.cons (Eval.snd (Eval.var rfl)) (Evals.cons (Eval.var rfl) (Evals.nil envD)))))) h36 hr
      have hf := Eval.ite_zero (yes := .pair (.var 2) .nil) hc hrCall
      have hall := Eval.ite_zero (yes := .nil) hn (Eval.letE hv (Eval.letE htCall (Eval.letE hdCall hf)))
      refine ⟨5+(5+(7+tt+p.length+1+(21+td+p.length+1+(tc+(37+tr+p.length+1)+1)+1)+1)+1)+1,?_,?_⟩
      · simpa only [findB2ScanBody15,findB2Choice15,List.find?_cons,hb,Bool.false_eq_true,ite_false] using hall
      · simp only [List.length_cons] at *
        unfold findB2Step15 at *
        nlinarith

theorem findB2_source_execution15 {n : Nat} (p : Program) (h0 : lookup p 0=some memPairBody)
    (h14 : lookup p 14=some muScanBody) (h20 : lookup p 20=some ternaryBody15)
    (h25 : lookup p 25=some binaryBody15) (h26 : lookup p 26=some pathBody15)
    (h27 : lookup p 27=some pathFindBody15) (h28 : lookup p 28=some pathSearchBody15)
    (h29 : lookup p 29=some destBody15) (h31 : lookup p 31=some destCountScanBody15)
    (h32 : lookup p 32=some destCountBody15) (h36 : lookup p 36=some findB2ScanBody15)
    (h100 : lookup p 100=some Arithmetic.appendBody) (h101 : lookup p 101=some Arithmetic.rangeBody)
    (g : Exec.EGraph n) (s : Exec.State n) (hs : s.length≤3*n) (he : g.edges.length≤n*n) (e : Nat) :
    BoundedRun p [edgesVal g,stateVal s,.nat e,.nat n] findB2Body15
      (vertexOptionVal15 (Exec.findB2C g s e).1) (findB2Time15 p n e) := by
  obtain ⟨t,ht,hT⟩ := findB2Scan_execution15 p h0 h14 h20 h25 h26 h27 h28 h29 h31 h32 h36 h100 h101
    g s hs he e (List.finRange n) (by simp)
  rw [List.map_coe_finRange] at ht
  have ho : (List.finRange n).find? (sourceB2Flag15 g s e)=(Exec.findB2C g s e).1 := by
    simp only [sourceB2Flag15,Exec.findB2C,Exec.findPC_value,(Exec.ofFnC_spec _).1]
    rfl
  rw [ho] at ht
  let env0 := [edgesVal g,stateVal s,.nat e,.nat n]
  let envR := natsVal (List.range n)::env0
  have hrange := Arithmetic.range_body_execution p h100 h101 n
  have hr : Eval p env0 (.call 101 [.var 3]) (natsVal (List.range n)) (6+Arithmetic.rangeTime p n+p.length+1) :=
    Eval.call (Evals.cons (Eval.var rfl) (Evals.nil env0)) h101 hrange
  have hc : Eval p envR (.call 36 [.var 1,.var 2,.var 3,.var 0,.var 4])
      (vertexOptionVal15 (Exec.findB2C g s e).1) (21+t+p.length+1) :=
    Eval.call (Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl)
      (Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl) (Evals.nil envR)))))) h36 ht
  refine ⟨_,Eval.letE hr hc,?_⟩
  simp only [List.length_finRange] at hT
  unfold findB2Time15
  omega

theorem bestColorTime_polynomial15 (p : Program) (n : Nat) :
    bestColorTime15 p n≤100000000000*(p.length+1)*(n+5)^11 := by
  have hh := hitsTime_polynomial15 p n
  have hm : bestColorTime15 p n≤3*(1000000000*(p.length+1)*(n+5)^10)+
      3*Arithmetic.scalarCeiling (n+3)+10*p.length+300 := by
    unfold bestColorTime15
    gcongr
  apply hm.trans
  unfold Arithmetic.scalarCeiling
  ring_nf
  omega

theorem ternaryTime_polynomial15 (p : Program) (n : Nat) :
    ternaryTime15 p n≤1000000*(p.length+1)*(n+5)^5 := by
  unfold ternaryTime15 muScanStep memFactor eqBudget Arithmetic.scalarCeiling
  ring_nf
  omega

set_option maxHeartbeats 6000000 in
theorem findB2Time_polynomial15 (p : Program) (n e : Nat) :
    findB2Time15 p n e≤1000000000000*(p.length+1)*(n+5)^12*(e.size+5)^4 := by
  have hd := destCountTime_polynomial15 p n
  have ht := ternaryTime_polynomial15 p n
  have hr := Arithmetic.rangeTime_bound p n
  have hm : findB2Time15 p n e≤
      (n+1)^2*(3*p.length+50+2*Arithmetic.scalarCeiling n)+
      (1000000*(p.length+1)*(n+5)^5+1000000000*(p.length+1)*(n+5)^10+
        thresholdTariff15 n e+4*p.length+300)*(n+1)+2*p.length+50 := by
    unfold findB2Time15 findB2Step15
    gcongr
  apply hm.trans
  unfold thresholdTariff15 Arithmetic.scalarCeiling
  ring_nf
  omega

end SmallDiameterColoring.SIM14.Propagation
