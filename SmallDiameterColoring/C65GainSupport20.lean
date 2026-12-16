import SmallDiameterColoring.C65GainQuotientQueriesRAM19
import SmallDiameterColoring.C65GainSelection18

namespace SmallDiameterColoring.D3C65.Gain.Physical20
open Exec SIM14 SIM14.Propagation Physical19
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

abbrev Triple20 := Color×Color×Color

def triples20 : List Triple20 := [(0,1,2),(1,0,2),(2,1,0),(0,2,1),(2,0,1),(1,2,0)]
def tripleOf20 (g : Palette) : Triple20 := (g 0,g 1,g 2)
def palettes20 : List Palette := Phase18.palettes18

theorem palette_words20 : palettes20.map tripleOf20=triples20 := by decide

theorem triple_complete20 (g : Palette) : tripleOf20 g∈triples20 := by
  have h01 : g 0≠g 1 := g.injective.ne (by decide)
  have h02 : g 0≠g 2 := g.injective.ne (by decide)
  have h12 : g 1≠g 2 := g.injective.ne (by decide)
  unfold tripleOf20
  generalize ha:g 0=a at *
  generalize hb:g 1=b at *
  generalize hc:g 2=c at *
  change (a,b,c)∈triples20
  fin_cases a <;> fin_cases b <;> fin_cases c <;> simp_all [triples20]

theorem triple_realized20 (t : Triple20) (ht : t∈triples20) : ∃g : Palette,tripleOf20 g=t := by
  rw [←palette_words20] at ht
  obtain ⟨g,_,eq⟩:=List.mem_map.mp ht
  exact ⟨g,eq⟩

def witness20 {n : Nat} (s : Flat19 n) (u v : Fin n) (t : Triple20) : Bool :=
  (tableQueryC19 s u v 0 t.1).1 && (tableQueryC19 s u v 1 t.2.1).1 && (tableQueryC19 s u v 2 t.2.2).1

theorem witness_spec20 {n : Nat} (s : Flat19 n) (u v : Fin n) (g : Palette) :
    witness20 s u v (tripleOf20 g)=decide (StrongWitness ((decode19 s).forbidden u v) g) := by
  apply Bool.eq_iff_iff.mpr
  simp only [witness20,tripleOf20,tableQueryC19,memC_result,Bool.and_eq_true,decide_eq_true_eq,
    StrongWitness,forall_colors,decode_table19,and_assoc]

-- A closed body querying three forbidden cells. Its environment contains only
-- vertex words, palette words and an explicit list of table values.
def witnessBody20 : Expr :=
  .letE (.call 0 [.pair (keyExpr19 (.var 0) (.lit 0)) (keyExpr19 (.var 1) (.var 2)),.var 5])
    (.letE (.call 0 [.pair (keyExpr19 (.var 1) (.lit 1)) (keyExpr19 (.var 2) (.var 4)),.var 6])
      (.letE (.call 0 [.pair (keyExpr19 (.var 2) (.lit 2)) (keyExpr19 (.var 3) (.var 6)),.var 7])
        (.ite (.var 2) (.ite (.var 1) (.var 0) (.lit 0)) (.lit 0))))

private theorem variable20 (p : Program) (env : List Value) (i : Nat) (v : Value)
    (h : env[i]?=some v) : BoundedRun p env (.var i) v (i+1) := ⟨_,Eval.var h,le_rfl⟩
private theorem literal20 (p : Program) (env : List Value) (n : Nat) :
    BoundedRun p env (.lit n) (.nat n) (n.size+1) := ⟨_,Eval.lit env n,le_rfl⟩
private theorem pair20 {p : Program} {env : List Value} {a b : Expr} {v w : Value} {A B : Nat}
    (ha : BoundedRun p env a v A) (hb : BoundedRun p env b w B) :
    BoundedRun p env (.pair a b) (.pair v w) (A+B+1) := by
  obtain ⟨ta,ha,hA⟩:=ha;obtain ⟨tb,hb,hB⟩:=hb
  exact ⟨_,Eval.pair ha hb,by omega⟩
private theorem binary20 {p : Program} {env : List Value} {a b : Expr} {x y A B : Nat}
    (op : BinOp) (ha : BoundedRun p env a (.nat x) A) (hb : BoundedRun p env b (.nat y) B) :
    BoundedRun p env (.bin op a b) (.nat (evalOp op x y)) (A+B+scalarCost op x y) := by
  obtain ⟨ta,ha,hA⟩:=ha;obtain ⟨tb,hb,hB⟩:=hb
  exact ⟨_,Eval.bin op ha hb,by omega⟩
private theorem let20 {p : Program} {env : List Value} {a b : Expr} {v w : Value} {A B : Nat}
    (ha : BoundedRun p env a v A) (hb : BoundedRun p (v::env) b w B) :
    BoundedRun p env (.letE a b) w (A+B+1) := by
  obtain ⟨ta,ha,hA⟩:=ha;obtain ⟨tb,hb,hB⟩:=hb
  exact ⟨_,Eval.letE ha hb,by omega⟩
private theorem membership20 {p : Program} (h0 : lookup p 0=some memPairBody)
    (query : Nat×Nat) (xs : List (Nat×Nat)) (B : Nat)
    (hq : query.1≤B ∧ query.2≤B) (hs : ∀x∈xs,x.1≤B ∧ x.2≤B)
    {env : List Value} {q s : Expr} {Q S : Nat}
    (hQ : BoundedRun p env q (pairVal query) Q) (hS : BoundedRun p env s (pairsVal xs) S) :
    BoundedRun p env (.call 0 [q,s]) (boolVal (memC query xs).1)
      (Q+S+3+p.length+1+memFactor p B*(memC query xs).2) := by
  obtain ⟨t,run,cost⟩:=memPair_body_execution p h0 query xs B hq hs
  obtain ⟨tq,hq,eq⟩:=hQ;obtain ⟨ts,hs,es⟩:=hS
  exact ⟨_,Eval.call (Evals.cons hq (Evals.cons hs (Evals.nil _))) h0 run,by omega⟩

def witnessFee20 (p : Program) (n : Nat) : Nat :=
  3*memFactor p (3*n+3)+12*(1+(3*(3*n+3)+1)^3)+3*p.length+1000

theorem witness_execution20 {n : Nat} (p : Program) (h0 : lookup p 0=some memPairBody)
    (s : Flat19 n) (bound : ∀x∈s.tables,x.1≤3*n+3 ∧ x.2≤3*n+3) (u v : Fin n) (t : Triple20) :
    BoundedRun p [.nat u.val,.nat v.val,.nat t.1.val,.nat t.2.1.val,.nat t.2.2.val,pairsVal s.tables]
      witnessBody20 (boolVal (witness20 s u v t)) (witnessFee20 p n*(s.tables.length+1)) := by
  let q0:=tableQueryC19 s u v 0 t.1
  let q1:=tableQueryC19 s u v 1 t.2.1
  let q2:=tableQueryC19 s u v 2 t.2.2
  let env0:=[.nat u.val,.nat v.val,.nat t.1.val,.nat t.2.1.val,.nat t.2.2.val,pairsVal s.tables]
  let env1:=boolVal q0.1::env0
  let env2:=boolVal q1.1::env1
  let env3:=boolVal q2.1::env2
  let B:=3*n+3
  have hu:=u.isLt;have hv:=v.isLt;have h0c:=t.1.isLt;have h1c:=t.2.1.isLt;have h2c:=t.2.2.isLt
  have left0:=binary20 BinOp.add (binary20 BinOp.mul (literal20 p env0 3) (variable20 p env0 0 _ rfl)) (literal20 p env0 0)
  have right0:=binary20 BinOp.add (binary20 BinOp.mul (literal20 p env0 3) (variable20 p env0 1 _ rfl)) (variable20 p env0 2 _ rfl)
  have run0:=membership20 h0 (atomKey19 u 0,atomKey19 v t.1) s.tables B
    (by dsimp only [atomKey19,B];omega) bound (pair20 left0 right0) (variable20 p env0 5 _ rfl)
  have left1:=binary20 BinOp.add (binary20 BinOp.mul (literal20 p env1 3) (variable20 p env1 1 _ rfl)) (literal20 p env1 1)
  have right1:=binary20 BinOp.add (binary20 BinOp.mul (literal20 p env1 3) (variable20 p env1 2 _ rfl)) (variable20 p env1 4 _ rfl)
  have run1:=membership20 h0 (atomKey19 u 1,atomKey19 v t.2.1) s.tables B
    (by dsimp only [atomKey19,B];omega) bound (pair20 left1 right1) (variable20 p env1 6 _ rfl)
  have left2:=binary20 BinOp.add (binary20 BinOp.mul (literal20 p env2 3) (variable20 p env2 2 _ rfl)) (literal20 p env2 2)
  have right2:=binary20 BinOp.add (binary20 BinOp.mul (literal20 p env2 3) (variable20 p env2 3 _ rfl)) (variable20 p env2 6 _ rfl)
  have run2:=membership20 h0 (atomKey19 u 2,atomKey19 v t.2.2) s.tables B
    (by dsimp only [atomKey19,B];omega) bound (pair20 left2 right2) (variable20 p env2 7 _ rfl)
  have finish : BoundedRun p env3 (.ite (.var 2) (.ite (.var 1) (.var 0) (.lit 0)) (.lit 0))
      (boolVal (q0.1&&q1.1&&q2.1)) 20 := by
    have v0 : Eval p env3 (.var 2) (boolVal q0.1) 3 := Eval.var rfl
    have v1 : Eval p env3 (.var 1) (boolVal q1.1) 2 := Eval.var rfl
    have v2 : Eval p env3 (.var 0) (boolVal q2.1) 1 := Eval.var rfl
    cases h0:q0.1 with
    | false =>
      have cond : Eval p env3 (.var 2) (.nat 0) 3 := by simpa only [h0,boolVal] using v0
      refine ⟨5,?_,by omega⟩
      simpa only [h0,Bool.false_and,boolVal,Nat.size_zero] using
        (Eval.ite_zero (yes:=.ite (.var 1) (.var 0) (.lit 0)) cond (Eval.lit env3 0))
    | true =>
      have cond : Eval p env3 (.var 2) (.nat 1) 3 := by simpa only [h0,boolVal] using v0
      cases h1:q1.1 with
      | false =>
        have cond1 : Eval p env3 (.var 1) (.nat 0) 2 := by simpa only [h1,boolVal] using v1
        refine ⟨9,?_,by omega⟩
        simpa only [h0,h1,Bool.true_and,Bool.false_and,boolVal,Nat.size_zero,Nat.size_one] using
          (Eval.ite_pos (no:=.lit 0) (by decide : (1:Nat)≠0) cond
            (Eval.ite_zero (yes:=.var 0) cond1 (Eval.lit env3 0)))
      | true =>
        have cond1 : Eval p env3 (.var 1) (.nat 1) 2 := by simpa only [h1,boolVal] using v1
        refine ⟨10,?_,by omega⟩
        simpa only [h0,h1,Bool.true_and,Nat.size_one] using
          (Eval.ite_pos (no:=.lit 0) (by decide : (1:Nat)≠0) cond
            (Eval.ite_pos (no:=.lit 0) (by decide : (1:Nat)≠0) cond1 v2))
  obtain ⟨ticks,run,cost⟩:=let20 run0 (let20 run1 (let20 run2 finish))
  refine ⟨ticks,?_,?_⟩
  · simpa only [witnessBody20,keyExpr19,evalOp,witness20,q0,q1,q2,atomKey19] using run
  · have small : ∀op a b, a≤B → b≤B → evalOp op a b≤B → scalarCost op a b≤1+(3*B+1)^3 :=
      fun op a b ha hb hr => Arithmetic.scalarCost_bound op a b B ha hb hr
    have mu:=small .mul 3 u.val (by dsimp [B];omega) (by dsimp [B];omega) (by simp only [evalOp];dsimp [B];omega)
    have mv:=small .mul 3 v.val (by dsimp [B];omega) (by dsimp [B];omega) (by simp only [evalOp];dsimp [B];omega)
    have au0:=small .add (3*u.val) 0 (by dsimp [B];omega) (by dsimp [B];omega) (by simp only [evalOp];dsimp [B];omega)
    have au1:=small .add (3*u.val) 1 (by dsimp [B];omega) (by dsimp [B];omega) (by simp only [evalOp];dsimp [B];omega)
    have au2:=small .add (3*u.val) 2 (by dsimp [B];omega) (by dsimp [B];omega) (by simp only [evalOp];dsimp [B];omega)
    have av0:=small .add (3*v.val) t.1.val (by dsimp [B];omega) (by dsimp [B];omega) (by simp only [evalOp];dsimp [B];omega)
    have av1:=small .add (3*v.val) t.2.1.val (by dsimp [B];omega) (by dsimp [B];omega) (by simp only [evalOp];dsimp [B];omega)
    have av2:=small .add (3*v.val) t.2.2.val (by dsimp [B];omega) (by dsimp [B];omega) (by simp only [evalOp];dsimp [B];omega)
    have c0:=memC_bound (atomKey19 u 0,atomKey19 v t.1) s.tables
    have c1:=memC_bound (atomKey19 u 1,atomKey19 v t.2.1) s.tables
    have c2:=memC_bound (atomKey19 u 2,atomKey19 v t.2.2) s.tables
    have sumCost:=Nat.mul_le_mul_left (memFactor p B) (show (memC (atomKey19 u 0,atomKey19 v t.1) s.tables).2+
      (memC (atomKey19 u 1,atomKey19 v t.2.1) s.tables).2+(memC (atomKey19 u 2,atomKey19 v t.2.2) s.tables).2≤3*(s.tables.length+1) by omega)
    have size3 : (3:Nat).size=2 := by change Nat.size (Nat.bit true 1)=2;rw [Nat.size_bit (by decide),Nat.size_one]
    have size2 : (2:Nat).size=2 := by change Nat.size (Nat.bit false 1)=2;rw [Nat.size_bit (by decide),Nat.size_one]
    simp only [Nat.size_zero,Nat.size_one,size2,size3,evalOp] at cost
    unfold witnessFee20
    dsimp only [B] at *
    nlinarith

end SmallDiameterColoring.D3C65.Gain.Physical20
