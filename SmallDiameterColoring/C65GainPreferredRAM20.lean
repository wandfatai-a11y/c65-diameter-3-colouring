import SmallDiameterColoring.C65GainMatching20

namespace SmallDiameterColoring.D3C65.Gain.Physical20
open Exec SIM14 SIM14.Propagation Physical19
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

def tripleExpr20 (t : Triple20) : Expr := .pair (.lit t.1.val) (.pair (.lit t.2.1.val) (.lit t.2.2.val))
def triplesExpr20 : List Triple20 → Expr
  | [] => .nil
  | t::ts => .pair (tripleExpr20 t) (triplesExpr20 ts)
def tripleTime20 (t : Triple20) : Nat := t.1.val.size+t.2.1.val.size+t.2.2.val.size+5
def triplesTime20 : List Triple20 → Nat
  | [] => 1
  | t::ts => tripleTime20 t+triplesTime20 ts+1

theorem triple_literal_execution20 (p : Program) (env : List Value) (t : Triple20) :
    Eval p env (tripleExpr20 t) (tripleValue20 t) (tripleTime20 t) := by
  convert Eval.pair (Eval.lit env t.1.val) (Eval.pair (Eval.lit env t.2.1.val) (Eval.lit env t.2.2.val)) using 1 <;>
    simp only [tripleExpr20,tripleValue20,moveVal,tripleTime20] <;> omega

theorem triples_literal_execution20 (p : Program) (env : List Value) (ts : List Triple20) :
    Eval p env (triplesExpr20 ts) (triplesValue20 ts) (triplesTime20 ts) := by
  induction ts with
  | nil => exact Eval.nil _
  | cons t ts ih => exact Eval.pair (triple_literal_execution20 p env t) ih

theorem triples_literal_cost20 (ts : List Triple20) : triplesTime20 ts≤12*ts.length+1 := by
  have small (a : Color) : a.val.size≤2 := Nat.size_le.mpr (by have:=a.isLt;norm_num;omega)
  induction ts with
  | nil => simp [triplesTime20]
  | cons t ts ih =>
    have h0:=small t.1;have h1:=small t.2.1;have h2:=small t.2.2
    simp only [triplesTime20,tripleTime20,List.length_cons]
    omega

def preferredBody20 : Expr := .call 9601 [.var 0,.var 1,triplesExpr20 triples20,.var 2]

def adjacencyBody20 : Expr :=
  .letE (.call 9602 [.var 0,.var 1,.var 2])
    (.ite (.bin .eq (.var 1) (.var 2)) (.lit 0)
      (.ite (.isnil (.var 0)) (.lit 0) (.lit 1)))

def supportProgram20 : Program := completeClosureProgram19++
  [(9600,witnessBody20),(9601,findMatchingBody20),(9602,preferredBody20),(9603,adjacencyBody20)]

theorem preferred_execution20 {n : Nat} (s : Flat19 n)
    (bound : ∀x∈s.tables,x.1≤3*n+3 ∧ x.2≤3*n+3) (u v : Fin n) :
    BoundedRun supportProgram20 [.nat u.val,.nat v.val,pairsVal s.tables] preferredBody20
      (matchingValue20 (matching20 s u v)) (100000000*(n+3)^3*(s.tables.length+1)) := by
  let p:=supportProgram20
  let env:=[Value.nat u.val,.nat v.val,pairsVal s.tables]
  obtain ⟨tf,found,fCost⟩:=find_matching_execution20 p rfl rfl rfl s bound u v triples20
  have literals:=triples_literal_execution20 p env triples20
  have args : Evals p env [.var 0,.var 1,triplesExpr20 triples20,.var 2]
      [.nat u.val,.nat v.val,triplesValue20 triples20,pairsVal s.tables] (triplesTime20 triples20+11) := by
    have all:=Evals.cons (Eval.var (p:=p) (env:=env) (i:=0) rfl)
      (Evals.cons (Eval.var (p:=p) (env:=env) (i:=1) rfl)
        (Evals.cons literals (Evals.cons (Eval.var (p:=p) (env:=env) (i:=2) rfl) (Evals.nil _))))
    convert all using 1 <;> omega
  have call:=Eval.call args (show lookup p 9601=some findMatchingBody20 from rfl) found
  refine ⟨triplesTime20 triples20+11+tf+p.length+1,call,?_⟩
  have litCost:=triples_literal_cost20 triples20
  have len : triples20.length=6:=rfl
  rw [len] at fCost litCost
  have plen : p.length=21:=rfl
  have tariff : 7*findFee20 p n+200≤100000000*(n+3)^3 := by
    unfold findFee20 witnessFee20 memFactor eqBudget
    rw [plen]
    ring_nf
    omega
  have paid:=Nat.mul_le_mul_right (s.tables.length+1) tariff
  rw [plen]
  nlinarith

def strongAdjacency20 {n : Nat} (s : Flat19 n) (u v : Fin n) : Bool :=
  decide (u≠v) && (matching20 s u v).isSome

theorem strong_adjacency_spec20 {n : Nat} (s : Flat19 n) (u v : Fin n) :
    strongAdjacency20 s u v=decide ((strongShadow (decode19 s)).Adj u v) := by
  apply Bool.eq_iff_iff.mpr
  simp only [strongAdjacency20,Bool.and_eq_true,decide_eq_true_eq,matching_complete20,strongShadow]

theorem strong_adjacency_execution20 {n : Nat} (s : Flat19 n)
    (bound : ∀x∈s.tables,x.1≤3*n+3 ∧ x.2≤3*n+3) (u v : Fin n) :
    BoundedRun supportProgram20 [.nat u.val,.nat v.val,pairsVal s.tables] adjacencyBody20
      (boolVal (strongAdjacency20 s u v)) (100001000*(n+3)^3*(s.tables.length+1)) := by
  let p:=supportProgram20
  let env:=[Value.nat u.val,.nat v.val,pairsVal s.tables]
  obtain ⟨tf,find,fCost⟩:=preferred_execution20 s bound u v
  have args : Evals p env [.var 0,.var 1,.var 2] [.nat u.val,.nat v.val,pairsVal s.tables] 10 :=
    Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl) (Evals.nil _)))
  have call:=Eval.call args (show lookup p 9602=some preferredBody20 from rfl) find
  let env1:=matchingValue20 (matching20 s u v)::env
  have eqRun : Eval p env1 (.bin .eq (.var 1) (.var 2)) (.nat (evalOp .eq u.val v.val))
      (5+scalarCost .eq u.val v.val) := Eval.bin .eq (Eval.var rfl) (Eval.var rfl)
  have rest : ∃tr,Eval p env1
      (.ite (.bin .eq (.var 1) (.var 2)) (.lit 0) (.ite (.isnil (.var 0)) (.lit 0) (.lit 1)))
      (boolVal (strongAdjacency20 s u v)) tr ∧ tr≤scalarCost .eq u.val v.val+20 := by
    by_cases eq:u=v
    · subst v
      have cond : Eval p env1 (.bin .eq (.var 1) (.var 2)) (.nat 1) (5+scalarCost .eq u.val u.val) := by simpa only [evalOp,ite_true] using eqRun
      refine ⟨5+scalarCost .eq u.val u.val+1+Nat.size 1+1,?_,?_⟩
      · simpa only [strongAdjacency20,ne_eq,not_true_eq_false,decide_false,Bool.false_and,boolVal,Nat.size_zero,ite_false,ite_true] using
          (Eval.ite_pos (no:=.ite (.isnil (.var 0)) (.lit 0) (.lit 1)) (by decide : (1:Nat)≠0) cond (Eval.lit env1 0))
      · norm_num only [Nat.size_one,Nat.size_zero];omega
    · have neq : u.val≠v.val:=fun h=>eq (Fin.ext h)
      have neBool : decide (u≠v)=true:=decide_eq_true eq
      have cond : Eval p env1 (.bin .eq (.var 1) (.var 2)) (.nat 0) (5+scalarCost .eq u.val v.val) := by simpa only [evalOp,if_neg neq] using eqRun
      cases matching:matching20 s u v with
      | none =>
        have nilTest : Eval p env1 (.isnil (.var 0)) (.nat 1) 2 := by
          simpa only [env1,matching,matchingValue20] using (Eval.isnil_nil (Eval.var (p:=p) (env:=[Value.nil,.nat u.val,.nat v.val,pairsVal s.tables]) (i:=0) rfl))
        have endRun:=Eval.ite_zero (yes:=.lit 0) cond
          (Eval.ite_pos (no:=.lit 1) (by decide : (1:Nat)≠0) nilTest (Eval.lit env1 0))
        refine ⟨(5+scalarCost .eq u.val v.val)+(2+1+Nat.size 1+1)+1,?_,?_⟩
        · simpa only [strongAdjacency20,neBool,matching,Option.isSome_none,Bool.true_and,boolVal,Nat.size_zero,Nat.size_one,ite_false,ite_true] using endRun
        · norm_num only [Nat.size_one,Nat.size_zero];omega
      | some t =>
        have nilTest : Eval p env1 (.isnil (.var 0)) (.nat 0) 2 := by
          simpa only [env1,matching,matchingValue20] using (Eval.isnil_pair (Eval.var (p:=p) (env:=[Value.pair (tripleValue20 t) .nil,.nat u.val,.nat v.val,pairsVal s.tables]) (i:=0) rfl))
        have endRun:=Eval.ite_zero (yes:=.lit 0) cond (Eval.ite_zero (yes:=.lit 0) nilTest (Eval.lit env1 1))
        refine ⟨(5+scalarCost .eq u.val v.val)+(2+2+1)+1,?_,?_⟩
        · simpa only [strongAdjacency20,neBool,matching,Option.isSome_some,Bool.true_and,boolVal,Nat.size_zero,Nat.size_one,ite_false,ite_true] using endRun
        · norm_num only [Nat.size_one];omega
  obtain ⟨tr,rest,rCost⟩:=rest
  refine ⟨10+tf+p.length+1+tr+1,Eval.letE call rest,?_⟩
  have eqBound:=Arithmetic.scalarCost_bound .eq u.val v.val (n+3) (by omega) (by omega) (by simp only [evalOp];split <;> omega)
  have numerical : 10+21+1+(1+(3*(n+3)+1)^3)+20+1≤1000*(n+3)^3 := by ring_nf;omega
  have plen : p.length=21:=rfl
  rw [plen]
  nlinarith

end SmallDiameterColoring.D3C65.Gain.Physical20
