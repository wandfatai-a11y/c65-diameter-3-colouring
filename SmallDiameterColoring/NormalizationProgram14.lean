import SmallDiameterColoring.PropagationProgram14
import SmallDiameterColoring.CandidatePipelineCost

namespace SmallDiameterColoring.SIM14.Propagation

private theorem normVar (p : Program) (env : List Value) (i : Nat) (v : Value)
    (h : env[i]?=some v) : BoundedRun p env (.var i) v (i+1) := ⟨_,Eval.var h,le_rfl⟩
private theorem normNot {p : Program} {env : List Value} {e : Expr} {b : Bool} {B : Nat}
    (h : BoundedRun p env e (boolVal b) B) :
    BoundedRun p env (.bin .eq e (.lit 0)) (boolVal (!b)) (B+10) := by
  obtain ⟨t,h,ht⟩ := h
  refine ⟨t+10,?_,by omega⟩
  cases b <;> simpa [boolVal,scalarCost,evalOp,Nat.add_assoc] using Eval.bin .eq h (Eval.lit env 0)
private theorem normAnd {p : Program} {env : List Value} {a b : Expr} {x y : Bool} {A B : Nat}
    (ha : BoundedRun p env a (boolVal x) A) (hb : BoundedRun p env b (boolVal y) B) :
    BoundedRun p env (andExpr a b) (boolVal (x&&y)) (A+B+3) := by
  obtain ⟨ta,ha,hA⟩ := ha
  obtain ⟨tb,hb,hB⟩ := hb
  cases x with
  | false =>
    refine ⟨ta+(Nat.size 0+1)+1,Eval.ite_zero (yes := b) ha (Eval.lit env 0),?_⟩
    norm_num
    omega
  | true =>
    refine ⟨ta+tb+Nat.size 1+1,Eval.ite_pos (no := .lit 0) (by decide) ha hb,?_⟩
    norm_num
    omega

theorem stateQuery_execution (p : Program) (h0 : lookup p 0=some memPairBody)
    (state : List (Nat × Nat)) (u c B : Nat) (hu : u≤B) (hc : c≤B)
    (hs : ∀x∈state,x.1≤B ∧ x.2≤B)
    (env : List Value) (i j : Nat) (hU : env[i]?=some (.nat u)) (hS : env[j]?=some (pairsVal state)) :
    BoundedRun p env (.call 0 [.pair (.var i) (.lit c),.var j])
      (boolVal (Exec.memC (u,c) state).1)
      (memFactor p B*(Exec.memC (u,c) state).2+p.length+i+j+c.size+8) := by
  obtain ⟨t,h,hT⟩ := memPair_body_execution p h0 (u,c) state B ⟨hu,hc⟩ hs
  have hQ : Eval p env (.pair (.var i) (.lit c)) (pairVal (u,c)) (i+1+(c.size+1)+1) :=
    Eval.pair (Eval.var hU) (Eval.lit env c)
  have hargs := Evals.cons hQ (Evals.cons (Eval.var hS) (Evals.nil env))
  refine ⟨(i+1+(c.size+1)+1)+(j+1+1+1)+1+t+p.length+1,Eval.call hargs h0 h,?_⟩
  omega

def emptyChecks : Expr := andExpr (.bin .eq (.var 2) (.lit 0))
  (andExpr (.bin .eq (.var 1) (.lit 0)) (.bin .eq (.var 0) (.lit 0)))
def emptyAtBody : Expr :=
  .letE (.call 0 [.pair (.var 1) (.lit 0),.var 0])
    (.letE (.call 0 [.pair (.var 2) (.lit 1),.var 1])
      (.letE (.call 0 [.pair (.var 3) (.lit 2),.var 2]) emptyChecks))
def rawEmptyAtC (state : List (Nat × Nat)) (u : Nat) : Bool × Nat :=
  let a := Exec.memC (u,0) state
  let b := Exec.memC (u,1) state
  let c := Exec.memC (u,2) state
  (!a.1 && !b.1 && !c.1,10+a.2+b.2+c.2)
def emptyAtFactor (p : Program) (B : Nat) : Nat := memFactor p B+p.length+1000

theorem empty_checks_execution (p : Program) (state : Value) (u : Nat) (a b c : Bool) :
    BoundedRun p [boolVal c,boolVal b,boolVal a,state,.nat u] emptyChecks
      (boolVal (!a && !b && !c)) 100 := by
  let env := [boolVal c,boolVal b,boolVal a,state,.nat u]
  have ha := normNot (normVar p env 2 _ rfl)
  have hb := normNot (normVar p env 1 _ rfl)
  have hc := normNot (normVar p env 0 _ rfl)
  obtain ⟨ticks,ht,hT⟩ := normAnd ha (normAnd hb hc)
  refine ⟨ticks,?_,by omega⟩
  simpa only [emptyChecks,Bool.and_assoc] using ht

theorem emptyAt_body_execution (p : Program) (h0 : lookup p 0=some memPairBody)
    (state : List (Nat × Nat)) (u B : Nat) (hB : 2≤B) (hu : u≤B)
    (hs : ∀x∈state,x.1≤B ∧ x.2≤B) :
    BoundedRun p [pairsVal state,.nat u] emptyAtBody (boolVal (rawEmptyAtC state u).1)
      (emptyAtFactor p B*(rawEmptyAtC state u).2) := by
  let a := Exec.memC (u,0) state
  let b := Exec.memC (u,1) state
  let c := Exec.memC (u,2) state
  let env0 := [pairsVal state,.nat u]
  let env1 := boolVal a.1::env0
  let env2 := boolVal b.1::env1
  obtain ⟨ta,ha,hA⟩ := stateQuery_execution p h0 state u 0 B hu (by omega) hs env0 1 0 rfl rfl
  obtain ⟨tb,hb,hBnd⟩ := stateQuery_execution p h0 state u 1 B hu (by omega) hs env1 2 1 rfl rfl
  obtain ⟨tc,hc,hC⟩ := stateQuery_execution p h0 state u 2 B hu (by omega) hs env2 3 2 rfl rfl
  obtain ⟨tt,ht,hT⟩ := empty_checks_execution p (pairsVal state) u a.1 b.1 c.1
  have hall := Eval.letE ha (Eval.letE hb (Eval.letE hc ht))
  refine ⟨ta+(tb+(tc+tt+1)+1)+1,?_,?_⟩
  · simpa only [emptyAtBody,rawEmptyAtC] using hall
  · change ta+(tb+(tc+tt+1)+1)+1≤emptyAtFactor p B*(10+a.2+b.2+c.2)
    have htwo : Nat.size 2=2 := by
      change Nat.size (Nat.bit false 1)=2
      rw [Nat.size_bit (by decide),Nat.size_one]
    simp only [Nat.size_zero,Nat.size_one,htwo] at hA hBnd hC
    unfold emptyAtFactor
    dsimp only [a,b,c]
    nlinarith

theorem rawEmptyAtC_source {n : Nat} (s : Exec.State n) (v : Fin n) :
    rawEmptyAtC (s.map indexPair) v.val=Exec.emptyAtC s v := by
  have h0 := memC_indexPair (v,(0 : Color)) s
  have h1 := memC_indexPair (v,(1 : Color)) s
  have h2 := memC_indexPair (v,(2 : Color)) s
  simp only [indexPair] at h0 h1 h2
  norm_num at h0 h1 h2
  unfold rawEmptyAtC Exec.emptyAtC
  rw [h0,h1,h2]

private theorem sourceState_bound {n : Nat} (s : Exec.State n) :
    ∀x∈s.map indexPair,x.1≤n+3 ∧ x.2≤n+3 := by
  intro x hx
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hx
  have h1 := a.1.isLt
  have h2 := a.2.isLt
  simp only [indexPair]
  omega

theorem emptyAt_source_execution {n : Nat} (p : Program) (h0 : lookup p 0=some memPairBody)
    (s : Exec.State n) (v : Fin n) :
    BoundedRun p [stateVal s,.nat v.val] emptyAtBody (boolVal (Exec.emptyAtC s v).1)
      (emptyAtFactor p (n+3)*(Exec.emptyAtC s v).2) := by
  have hv := v.isLt
  have h := emptyAt_body_execution p h0 (s.map indexPair) v.val (n+3) (by omega) (by omega) (sourceState_bound s)
  rw [rawEmptyAtC_source] at h
  exact h

def emptyScanRecurse : Expr := .call 11 [.var 0,.snd (.var 1)]
def emptyScanNonempty : Expr := .ite (.call 10 [.var 0,.fst (.var 1)]) (.lit 1) emptyScanRecurse
def emptyScanBody : Expr := .ite (.isnil (.var 1)) (.lit 0) emptyScanNonempty
def rawEmptyScanC (state : List (Nat × Nat)) : List Nat → Bool × Nat
  | [] => (false,1)
  | u::us => let test := rawEmptyAtC state u
    if test.1 then (true,test.2+1)
    else let rest := rawEmptyScanC state us; (rest.1,test.2+1+rest.2)
def emptyScanFactor (p : Program) (B : Nat) : Nat := emptyAtFactor p B+2*p.length+100

theorem emptyScan_body_execution (p : Program) (h0 : lookup p 0=some memPairBody)
    (h10 : lookup p 10=some emptyAtBody) (h11 : lookup p 11=some emptyScanBody)
    (state : List (Nat × Nat)) (vertices : List Nat) (B : Nat) (hB : 2≤B)
    (hs : ∀x∈state,x.1≤B ∧ x.2≤B) (hv : ∀u∈vertices,u≤B) :
    BoundedRun p [pairsVal state,natsVal vertices] emptyScanBody (boolVal (rawEmptyScanC state vertices).1)
      (emptyScanFactor p B*(rawEmptyScanC state vertices).2) := by
  induction vertices with
  | nil =>
    have hn : Eval p [pairsVal state,natsVal []] (.isnil (.var 1)) (.nat 1) 3 :=
      Eval.isnil_nil (Eval.var rfl)
    refine ⟨6,?_,?_⟩
    · simpa [emptyScanBody,rawEmptyScanC,boolVal,Nat.size_one] using
        Eval.ite_pos (no := emptyScanNonempty) (by decide) hn (Eval.lit _ 0)
    · simp [emptyScanFactor,emptyAtFactor,memFactor,rawEmptyScanC]
  | cons u us ih =>
    obtain ⟨tr,hr,hR⟩ := ih (by intro x hx; exact hv x (by simp [hx]))
    obtain ⟨te,he,hE⟩ := emptyAt_body_execution p h0 state u B hB (hv u (by simp)) hs
    let env := [pairsVal state,natsVal (u::us)]
    have hTest : Eval p env (.call 10 [.var 0,.fst (.var 1)])
        (boolVal (rawEmptyAtC state u).1) (7+te+p.length+1) :=
      Eval.call (Evals.cons (Eval.var rfl) (Evals.cons (Eval.fst (Eval.var rfl)) (Evals.nil _))) h10 he
    have hRec : Eval p env emptyScanRecurse (boolVal (rawEmptyScanC state us).1) (7+tr+p.length+1) :=
      Eval.call (Evals.cons (Eval.var rfl) (Evals.cons (Eval.snd (Eval.var rfl)) (Evals.nil _))) h11 hr
    have hn : Eval p env (.isnil (.var 1)) (.nat 0) 3 := Eval.isnil_pair (Eval.var rfl)
    cases htest : (rawEmptyAtC state u).1 with
    | false =>
      simp only [htest,boolVal,Bool.false_eq_true,ite_false] at hTest
      have hall := Eval.ite_zero (yes := .lit 0) hn (Eval.ite_zero (yes := .lit 1) hTest hRec)
      refine ⟨3+(7+te+p.length+1+(7+tr+p.length+1)+1)+1,?_,?_⟩
      · simpa only [emptyScanBody,emptyScanNonempty,rawEmptyScanC,htest,Bool.false_eq_true,ite_false] using hall
      · simp only [rawEmptyScanC,htest,Bool.false_eq_true,ite_false]
        unfold emptyScanFactor at *
        nlinarith
    | true =>
      simp only [htest,boolVal,ite_true] at hTest
      have hall := Eval.ite_zero (yes := .lit 0) hn
        (Eval.ite_pos (no := emptyScanRecurse) (by decide) hTest (Eval.lit _ 1))
      refine ⟨3+(7+te+p.length+1+(Nat.size 1+1)+Nat.size 1+1)+1,?_,?_⟩
      · simpa only [emptyScanBody,emptyScanNonempty,rawEmptyScanC,htest,boolVal,ite_true] using hall
      · simp only [rawEmptyScanC,htest,ite_true,Nat.size_one]
        unfold emptyScanFactor
        nlinarith

theorem rawEmptyScanC_source {n : Nat} (s : Exec.State n) (vs : List (Fin n)) :
    rawEmptyScanC (s.map indexPair) (vs.map Fin.val)=Exec.emptyScanC s vs := by
  induction vs with
  | nil => rfl
  | cons v vs ih =>
    simp only [List.map_cons,rawEmptyScanC,Exec.emptyScanC,rawEmptyAtC_source]
    cases ht : (Exec.emptyAtC s v).1 <;> simp [ht,ih]

theorem emptyScan_source_execution {n : Nat} (p : Program) (h0 : lookup p 0=some memPairBody)
    (h10 : lookup p 10=some emptyAtBody) (h11 : lookup p 11=some emptyScanBody)
    (s : Exec.State n) (vs : List (Fin n)) :
    BoundedRun p [stateVal s,natsVal (vs.map Fin.val)] emptyScanBody (boolVal (Exec.emptyScanC s vs).1)
      (emptyScanFactor p (n+3)*(Exec.emptyScanC s vs).2) := by
  have hvs : ∀u∈vs.map Fin.val,u≤n+3 := by
    intro u hu
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hu
    have hlt := v.isLt
    omega
  have h := emptyScan_body_execution p h0 h10 h11 (s.map indexPair) (vs.map Fin.val) (n+3)
    (by omega) (sourceState_bound s) hvs
  rw [rawEmptyScanC_source] at h
  exact h

def rejectBody : Expr := .letE (.call 101 [.var 1]) (.call 11 [.var 1,.var 0])
def rejectFactor (p : Program) (n : Nat) : Nat :=
  Arithmetic.rangeTime p n+emptyScanFactor p (n+3)+6*p.length+100

theorem reject_source_execution {n : Nat} (p : Program) (h0 : lookup p 0=some memPairBody)
    (h10 : lookup p 10=some emptyAtBody) (h11 : lookup p 11=some emptyScanBody)
    (h100 : lookup p 100=some Arithmetic.appendBody) (h101 : lookup p 101=some Arithmetic.rangeBody)
    (s : Exec.State n) :
    BoundedRun p [stateVal s,.nat n] rejectBody (boolVal (Exec.rejectC s).1)
      (rejectFactor p n*(Exec.rejectC s).2) := by
  let env0 := [stateVal s,.nat n]
  let env1 := natsVal (List.range n)::env0
  have hRange := Arithmetic.range_body_execution p h100 h101 n
  have hrCall : Eval p env0 (.call 101 [.var 1]) (natsVal (List.range n))
      (4+Arithmetic.rangeTime p n+p.length+1) :=
    Eval.call (Evals.cons (Eval.var rfl) (Evals.nil env0)) h101 hRange
  obtain ⟨ts,hs,hS⟩ := emptyScan_source_execution p h0 h10 h11 s (List.finRange n)
  rw [List.map_coe_finRange] at hs
  have hsCall : Eval p env1 (.call 11 [.var 1,.var 0])
      (boolVal (Exec.emptyScanC s (List.finRange n)).1) (6+ts+p.length+1) :=
    Eval.call (Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl) (Evals.nil env1))) h11 hs
  have hall := Eval.letE hrCall hsCall
  have hsource : Exec.rejectC s=
      ((Exec.emptyScanC s (List.finRange n)).1,n+1+(Exec.emptyScanC s (List.finRange n)).2+1) := by
    simp only [Exec.rejectC,(Exec.ofFnC_spec _).1,(Exec.ofFnC_spec _).2]
    rfl
  simp only [hsource]
  refine ⟨4+Arithmetic.rangeTime p n+p.length+1+(6+ts+p.length+1)+1,?_,?_⟩
  · simpa only [rejectBody] using hall
  · unfold rejectFactor
    nlinarith

def stateOptionVal {n : Nat} : Option (Exec.State n) → Value
  | none => .nil
  | some s => .pair (stateVal s) .nil
def normalizeAfter : Expr := .ite (.var 0) .nil (.pair (.var 1) .nil)
def normalizeBody : Expr := .letE (.call 5 [.var 0,.var 1,.var 2])
  (.letE (.call 12 [.var 0,.var 3]) normalizeAfter)
def normalizeFactor (p : Program) (n : Nat) : Nat :=
  saturateFactor p n+2*rejectFactor p n+20*p.length+200

theorem normalize_source_execution {n : Nat} (p : Program)
    (h0 : lookup p 0=some memPairBody) (h1 : lookup p 1=some eligibleBody)
    (h2 : lookup p 2=some findBody) (h3 : lookup p 3=some eraseBody)
    (h4 : lookup p 4=some movesBody) (h5 : lookup p 5=some saturateBody)
    (h7 : lookup p 7=some moveTargetsBody) (h8 : lookup p 8=some moveColorsBody)
    (h9 : lookup p 9=some moveOriginsBody) (h10 : lookup p 10=some emptyAtBody)
    (h11 : lookup p 11=some emptyScanBody) (h12 : lookup p 12=some rejectBody)
    (h100 : lookup p 100=some Arithmetic.appendBody) (h101 : lookup p 101=some Arithmetic.rangeBody)
    (g : Exec.EGraph n) (s : Exec.State n) :
    BoundedRun p [edgesVal g,stateVal s,.nat n] normalizeBody (stateOptionVal (Exec.normalizeC g s).1)
      (normalizeFactor p n*(Exec.normalizeC g s).2) := by
  let env0 := [edgesVal g,stateVal s,.nat n]
  let env1 := stateVal (Exec.saturateC g s).1::env0
  let current := (Exec.saturateC g s).1
  obtain ⟨ts,hs,hS⟩ := saturate_source_execution p h0 h1 h2 h3 h4 h5 h7 h8 h9 h100 h101 g s
  have hsCall : Eval p env0 (.call 5 [.var 0,.var 1,.var 2]) (stateVal current) (10+ts+p.length+1) :=
    Eval.call (Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl)
      (Evals.cons (Eval.var rfl) (Evals.nil env0)))) h5 hs
  obtain ⟨tr,hr,hR⟩ := reject_source_execution p h0 h10 h11 h100 h101 current
  have hrCall : Eval p env1 (.call 12 [.var 0,.var 3]) (boolVal (Exec.rejectC current).1) (8+tr+p.length+1) :=
    Eval.call (Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl) (Evals.nil env1))) h12 hr
  have hNormVal : (Exec.normalizeC g s).1=
      if (Exec.rejectC current).1 then none else some current := rfl
  have hNpos : 1≤(Exec.normalizeC g s).2 := by
    simp only [Exec.normalizeC,(Exec.ofFnC_spec _).2]
    omega
  have hSatCost : (Exec.saturateC g s).2≤(Exec.normalizeC g s).2 := by
    simp only [Exec.normalizeC]
    omega
  have hRejectCost : (Exec.rejectC current).2≤(Exec.normalizeC g s).2+1 := by
    dsimp only [Exec.rejectC,Exec.normalizeC,current]
    omega
  have hsPay : ts≤saturateFactor p n*(Exec.normalizeC g s).2 :=
    hS.trans (Nat.mul_le_mul_left _ hSatCost)
  have hrPay : tr≤2*rejectFactor p n*(Exec.normalizeC g s).2 := by
    have h := hR.trans (Nat.mul_le_mul_left (rejectFactor p n) hRejectCost)
    nlinarith
  have hOverhead : 2*p.length+28≤(20*p.length+200)*(Exec.normalizeC g s).2 := by nlinarith
  cases he : (Exec.rejectC current).1 with
  | false =>
    simp only [he,boolVal,Bool.false_eq_true,ite_false] at hrCall
    let env2 := Value.nat 0::env1
    have hpost : Eval p env2 normalizeAfter (stateOptionVal (some current)) 6 :=
      Eval.ite_zero (yes := .nil) (Eval.var rfl) (Eval.pair (Eval.var rfl) (Eval.nil env2))
    have hall := Eval.letE hsCall (Eval.letE hrCall hpost)
    refine ⟨10+ts+p.length+1+(8+tr+p.length+1+6+1)+1,?_,?_⟩
    · rw [hNormVal,he]
      simpa only [normalizeBody] using hall
    · unfold normalizeFactor
      nlinarith
  | true =>
    simp only [he,boolVal,ite_true] at hrCall
    let env2 := Value.nat 1::env1
    have hpost : Eval p env2 normalizeAfter (stateOptionVal (none : Option (Exec.State n))) 4 := by
      simpa [normalizeAfter,Nat.size_one] using
        Eval.ite_pos (no := .pair (.var 1) .nil) (by decide) (Eval.var (env := env2) (i := 0) rfl) (Eval.nil env2)
    have hall := Eval.letE hsCall (Eval.letE hrCall hpost)
    refine ⟨10+ts+p.length+1+(8+tr+p.length+1+4+1)+1,?_,?_⟩
    · rw [hNormVal,he]
      simpa only [normalizeBody] using hall
    · unfold normalizeFactor
      nlinarith

theorem normalizeFactor_polynomial (p : Program) (n : Nat) :
    normalizeFactor p n≤1000000*(p.length+1)*(n+5)^5 := by
  have hs := saturateFactor_polynomial p n
  have hr := Arithmetic.rangeTime_bound p n
  unfold normalizeFactor rejectFactor emptyScanFactor emptyAtFactor memFactor eqBudget
  unfold Arithmetic.scalarCeiling at hr
  ring_nf at hs hr ⊢
  omega

theorem source_normalize_polynomial (n : Nat) : Exec.totalPolynomial n≤1000*(n+5)^5 := by
  unfold Exec.totalPolynomial Exec.polynomial Exec.roundBudget Exec.generation
  ring_nf
  omega

theorem normalize_operational_polynomial {n : Nat} (p : Program)
    (h0 : lookup p 0=some memPairBody) (h1 : lookup p 1=some eligibleBody)
    (h2 : lookup p 2=some findBody) (h3 : lookup p 3=some eraseBody)
    (h4 : lookup p 4=some movesBody) (h5 : lookup p 5=some saturateBody)
    (h7 : lookup p 7=some moveTargetsBody) (h8 : lookup p 8=some moveColorsBody)
    (h9 : lookup p 9=some moveOriginsBody) (h10 : lookup p 10=some emptyAtBody)
    (h11 : lookup p 11=some emptyScanBody) (h12 : lookup p 12=some rejectBody)
    (h100 : lookup p 100=some Arithmetic.appendBody) (h101 : lookup p 101=some Arithmetic.rangeBody)
    (g : Exec.EGraph n) (s : Exec.State n) (hs : s.length≤3*n) (he : g.edges.length≤n*n) :
    ∃ ticks, Eval p [edgesVal g,stateVal s,.nat n] normalizeBody (stateOptionVal (Exec.normalizeC g s).1) ticks ∧
      ticks≤1000000000*(p.length+1)*(n+5)^10 := by
  obtain ⟨t,ht,hT⟩ := normalize_source_execution p h0 h1 h2 h3 h4 h5 h7 h8 h9 h10 h11 h12 h100 h101 g s
  refine ⟨t,ht,?_⟩
  calc
    t≤normalizeFactor p n*(Exec.normalizeC g s).2 := hT
    _≤(1000000*(p.length+1)*(n+5)^5)*(1000*(n+5)^5) :=
      Nat.mul_le_mul (normalizeFactor_polynomial p n)
        ((Exec.normalizeC_bound g s hs he).trans (source_normalize_polynomial n))
    _=1000000000*(p.length+1)*(n+5)^10 := by ring

end SmallDiameterColoring.SIM14.Propagation
