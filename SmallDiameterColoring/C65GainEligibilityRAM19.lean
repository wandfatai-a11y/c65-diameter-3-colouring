import SmallDiameterColoring.C65GainPhysicalChildren19
import SmallDiameterColoring.ArithmeticPrograms14

namespace SmallDiameterColoring.D3C65.Gain.Physical19
open Exec SIM14 SIM14.Propagation
set_option maxRecDepth 10000
set_option maxHeartbeats 1600000

private theorem bv (p : Program) (env : List Value) (i : Nat) (v : Value)
    (h : env[i]?=some v) : BoundedRun p env (.var i) v (i+1) := ⟨_,Eval.var h,le_rfl⟩
private theorem bl (p : Program) (env : List Value) (n : Nat) :
    BoundedRun p env (.lit n) (.nat n) (n.size+1) := ⟨_,Eval.lit env n,le_rfl⟩
private theorem bp {p : Program} {env : List Value} {a b : Expr} {v w : Value} {A B : Nat}
    (ha : BoundedRun p env a v A) (hb : BoundedRun p env b w B) :
    BoundedRun p env (.pair a b) (.pair v w) (A+B+1) := by
  obtain ⟨ta,ha,hA⟩:=ha; obtain ⟨tb,hb,hB⟩:=hb
  exact ⟨_,Eval.pair ha hb,by omega⟩
private theorem bb {p : Program} {env : List Value} {a b : Expr} {x y A B : Nat}
    (op : BinOp) (ha : BoundedRun p env a (.nat x) A) (hb : BoundedRun p env b (.nat y) B) :
    BoundedRun p env (.bin op a b) (.nat (evalOp op x y)) (A+B+scalarCost op x y) := by
  obtain ⟨ta,ha,hA⟩:=ha; obtain ⟨tb,hb,hB⟩:=hb
  exact ⟨_,Eval.bin op ha hb,by omega⟩
private theorem be {p : Program} {env : List Value} {a b : Expr} {v w : Value} {A B : Nat}
    (ha : BoundedRun p env a v A) (hb : BoundedRun p (v::env) b w B) :
    BoundedRun p env (.letE a b) w (A+B+1) := by
  obtain ⟨ta,ha,hA⟩:=ha; obtain ⟨tb,hb,hB⟩:=hb
  exact ⟨_,Eval.letE ha hb,by omega⟩

private theorem bm {p : Program} (h0 : lookup p 0=some memPairBody)
    (query : Nat×Nat) (xs : List (Nat×Nat)) (B : Nat)
    (hq : query.1≤B ∧ query.2≤B) (hs : ∀x∈xs,x.1≤B ∧ x.2≤B)
    {env : List Value} {q s : Expr} {Q S : Nat}
    (hQ : BoundedRun p env q (pairVal query) Q) (hS : BoundedRun p env s (pairsVal xs) S) :
    BoundedRun p env (.call 0 [q,s]) (boolVal (memC query xs).1)
      (Q+S+3+p.length+1+memFactor p B*(memC query xs).2) := by
  obtain ⟨t,run,cost⟩ := memPair_body_execution p h0 query xs B hq hs
  obtain ⟨tq,hq,eq⟩:=hQ; obtain ⟨ts,hs,es⟩:=hS
  exact ⟨_,Eval.call (Evals.cons hq (Evals.cons hs (Evals.nil _))) h0 run,by omega⟩

def keyExpr19 (u c : Expr) : Expr := .bin .add (.bin .mul (.lit 3) u) c

def eligibilityBody19 : Expr :=
  .letE (.call 0 [.pair (.var 0) (.lit 0),.var 4])
    (.letE (.call 0 [.pair (.var 1) (.lit 1),.var 5])
      (.letE (.call 0 [.pair (.var 2) (.lit 2),.var 6])
        (.letE (.call 0 [.pair (keyExpr19 (.var 3) (.var 4)) (keyExpr19 (.var 5) (.var 6)),.var 8])
          (.letE (.call 0 [.pair (.var 6) (.var 7),.var 8])
            (.call 9001 [.var 0,.var 1,.var 2,.var 3,.var 4,.var 10,.var 9,
              .pair (.var 5) (.pair (.var 6) (.var 7))])))))

def rawEligible19 (tables domains : List (Nat×Nat)) (u a v b : Nat) : Bool×Nat :=
  let x0:=memC (u,0) domains
  let x1:=memC (u,1) domains
  let x2:=memC (u,2) domains
  let z:=memC (v,b) domains
  let t:=memC (3*u+a,3*v+b) tables
  ((x0.1==decide (0=a))&&(x1.1==decide (1=a))&&(x2.1==decide (2=a))&&z.1&&t.1,
    40+x0.2+x1.2+x2.2+z.2+t.2)

def eligibilityFee19 (p : Program) (B : Nat) := memFactor p B+10*(1+(3*B+1)^3)+p.length+10000

theorem raw_eligibility_execution19 (p : Program) (h0 : lookup p 0=some memPairBody)
    (hchecks : lookup p 9001=some eligibleChecks)
    (tables domains : List (Nat×Nat)) (u a v b B : Nat)
    (hB : 3≤B) (hu : 3*u+a≤B) (hv : 3*v+b≤B) (ha : a≤2) (hb : b≤2)
    (ht : ∀x∈tables,x.1≤B ∧ x.2≤B) (hd : ∀x∈domains,x.1≤B ∧ x.2≤B) :
    BoundedRun p [.nat u,.nat a,.nat v,.nat b,pairsVal domains,pairsVal tables]
      eligibilityBody19 (boolVal (rawEligible19 tables domains u a v b).1)
      (eligibilityFee19 p B*(rawEligible19 tables domains u a v b).2) := by
  let x0:=memC (u,0) domains
  let x1:=memC (u,1) domains
  let x2:=memC (u,2) domains
  let z:=memC (v,b) domains
  let t:=memC (3*u+a,3*v+b) tables
  let env0:=[.nat u,.nat a,.nat v,.nat b,pairsVal domains,pairsVal tables]
  let env1:=boolVal x0.1::env0
  let env2:=boolVal x1.1::env1
  let env3:=boolVal x2.1::env2
  let env4:=boolVal t.1::env3
  let env5:=boolVal z.1::env4
  have q0:=bm h0 (u,0) domains B (by omega) hd
    (bp (bv p env0 0 _ rfl) (bl p env0 0)) (bv p env0 4 _ rfl)
  have q1:=bm h0 (u,1) domains B (by omega) hd
    (bp (bv p env1 1 _ rfl) (bl p env1 1)) (bv p env1 5 _ rfl)
  have q2:=bm h0 (u,2) domains B (by omega) hd
    (bp (bv p env2 2 _ rfl) (bl p env2 2)) (bv p env2 6 _ rfl)
  have ku:=bb BinOp.add (bb BinOp.mul (bl p env3 3) (bv p env3 3 _ rfl)) (bv p env3 4 _ rfl)
  have kv:=bb BinOp.add (bb BinOp.mul (bl p env3 3) (bv p env3 5 _ rfl)) (bv p env3 6 _ rfl)
  have qt:=bm h0 (3*u+a,3*v+b) tables B ⟨hu,hv⟩ ht (bp ku kv) (bv p env3 8 _ rfl)
  have qz:=bm h0 (v,b) domains B (by omega) hd (bp (bv p env4 6 _ rfl) (bv p env4 7 _ rfl)) (bv p env4 8 _ rfl)
  obtain ⟨tc,hc,hT⟩:=eligible_checks_execution p (pairsVal tables) (pairsVal domains) u a v ha x0.1 x1.1 x2.1 t.1 z.1
  have args : Evals p env5 [.var 0,.var 1,.var 2,.var 3,.var 4,.var 10,.var 9,.pair (.var 5) (.pair (.var 6) (.var 7))]
      [boolVal z.1,boolVal t.1,boolVal x2.1,boolVal x1.1,boolVal x0.1,pairsVal tables,pairsVal domains,moveVal (u,a,v)] 68 := by
    exact Evals.cons (Eval.var (p:=p) (env:=env5) (i:=0) rfl)
      (Evals.cons (Eval.var (p:=p) (env:=env5) (i:=1) rfl)
      (Evals.cons (Eval.var (p:=p) (env:=env5) (i:=2) rfl)
      (Evals.cons (Eval.var (p:=p) (env:=env5) (i:=3) rfl)
      (Evals.cons (Eval.var (p:=p) (env:=env5) (i:=4) rfl)
      (Evals.cons (Eval.var (p:=p) (env:=env5) (i:=10) rfl)
      (Evals.cons (Eval.var (p:=p) (env:=env5) (i:=9) rfl)
      (Evals.cons (Eval.pair (Eval.var (p:=p) (env:=env5) (i:=5) rfl)
        (Eval.pair (Eval.var (p:=p) (env:=env5) (i:=6) rfl) (Eval.var (p:=p) (env:=env5) (i:=7) rfl)))
        (Evals.nil _))))))))

  have final : BoundedRun p env5 (.call 9001 [.var 0,.var 1,.var 2,.var 3,.var 4,.var 10,.var 9,.pair (.var 5) (.pair (.var 6) (.var 7))])
      (boolVal ((x0.1==decide (0=a))&&(x1.1==decide (1=a))&&(x2.1==decide (2=a))&&t.1&&z.1)) (2069+p.length) :=
    ⟨_,Eval.call args hchecks hc,by omega⟩
  have all:=be q0 (be q1 (be q2 (be qt (be qz final))))
  obtain ⟨ticks,run,cost⟩:=all
  refine ⟨ticks,?_,?_⟩
  · simpa only [eligibilityBody19,keyExpr19,evalOp,rawEligible19,Bool.and_comm,Bool.and_left_comm,Bool.and_assoc] using run
  · have mulU:=Arithmetic.scalarCost_bound BinOp.mul 3 u B hB (by omega) (by simpa only [evalOp] using (show 3*u≤B by omega))
    have mulV:=Arithmetic.scalarCost_bound BinOp.mul 3 v B hB (by omega) (by simpa only [evalOp] using (show 3*v≤B by omega))
    have addU:=Arithmetic.scalarCost_bound BinOp.add (3*u) a B (by omega) (by omega) (by simpa only [evalOp] using hu)
    have addV:=Arithmetic.scalarCost_bound BinOp.add (3*v) b B (by omega) (by omega) (by simpa only [evalOp] using hv)
    unfold eligibilityFee19 rawEligible19
    dsimp only [x0,x1,x2,z,t] at *
    norm_num only [Nat.size_zero,Nat.size_one] at cost
    have size3 : (3:Nat).size=2 := by
      change Nat.size (Nat.bit true 1)=2
      rw [Nat.size_bit (by decide),Nat.size_one]
    have size2 : (2:Nat).size=2 := by
      change Nat.size (Nat.bit false 1)=2
      rw [Nat.size_bit (by decide),Nat.size_one]
    rw [size3,size2] at cost
    simp only [evalOp] at cost
    nlinarith

theorem rawEligible_source19 {n : Nat} (s : Flat19 n) (m : ClosureMove n) :
    rawEligible19 s.tables (s.domains.map indexPair) m.1.val m.2.1.val m.2.2.1.val m.2.2.2.val=eligibleC19 s m := by
  have h0:=memC_indexPair (m.1,(0:Color)) s.domains
  have h1:=memC_indexPair (m.1,(1:Color)) s.domains
  have h2:=memC_indexPair (m.1,(2:Color)) s.domains
  have hz:=memC_indexPair (m.2.2.1,m.2.2.2) s.domains
  have hc0 : decide ((0:Color)=m.2.1)=decide (0=m.2.1.val) := by simp [Fin.ext_iff]
  have hc1 : decide ((1:Color)=m.2.1)=decide (1=m.2.1.val) := by simp [Fin.ext_iff]
  have hc2 : decide ((2:Color)=m.2.1)=decide (2=m.2.1.val) := by simp [Fin.ext_iff]
  unfold rawEligible19 eligibleC19 domQueryC19 tableQueryC19 atomKey19
  simp only [indexPair] at h0 h1 h2 hz ⊢
  norm_num at h0 h1 h2
  rw [h0,h1,h2,hz,hc0,hc1,hc2]

theorem eligibility_source_execution19 {n : Nat} (p : Program)
    (h0 : lookup p 0=some memPairBody) (hchecks : lookup p 9001=some eligibleChecks)
    (s : Flat19 n) (bound : ∀x∈s.tables,x.1≤3*n+3 ∧ x.2≤3*n+3) (m : ClosureMove n) :
    BoundedRun p [.nat m.1.val,.nat m.2.1.val,.nat m.2.2.1.val,.nat m.2.2.2.val,stateVal s.domains,pairsVal s.tables]
      eligibilityBody19 (boolVal (eligibleC19 s m).1) (eligibilityFee19 p (3*n+3)*(eligibleC19 s m).2) := by
  have hu:=m.1.isLt
  have ha:=m.2.1.isLt
  have hv:=m.2.2.1.isLt
  have hb:=m.2.2.2.isLt
  have result:=raw_eligibility_execution19 p h0 hchecks s.tables (s.domains.map indexPair)
    m.1.val m.2.1.val m.2.2.1.val m.2.2.2.val (3*n+3) (by omega) (by omega) (by omega) (by omega) (by omega) bound
    (by intro x hx; obtain ⟨⟨v,c⟩,_,eq⟩:=List.mem_map.mp hx; subst x; have hv:=v.isLt; have hc:=c.isLt; dsimp [indexPair]; omega)
  simpa only [rawEligible_source19,stateVal] using result

end SmallDiameterColoring.D3C65.Gain.Physical19
