import SmallDiameterColoring.B2Discovery15
import SmallDiameterColoring.SATEvaluation14

set_option maxHeartbeats 8000000

namespace SmallDiameterColoring.SIM14.SAT
open Propagation

def domainVal : TwoSAT.Domain → Value
  | .empty => .nil
  | .single c => .pair (.nat c.val) .nil
  | .pair a b _ => .pair (.nat a.val) (.pair (.nat b.val) .nil)

def domainFlags (a b c : Bool) : TwoSAT.Domain :=
  if a then if b then .pair 0 1 (by decide) else if c then .pair 0 2 (by decide) else .single 0
  else if b then if c then .pair 1 2 (by decide) else .single 1
  else if c then .single 2 else .empty

def colorList0 : Expr := .pair (.lit 0) .nil
def colorList1 : Expr := .pair (.lit 1) .nil
def colorList2 : Expr := .pair (.lit 2) .nil
def domainChecks : Expr :=
  .ite (.var 2) (.ite (.var 1) (.pair (.lit 0) colorList1)
    (.ite (.var 0) (.pair (.lit 0) colorList2) colorList0))
    (.ite (.var 1) (.ite (.var 0) (.pair (.lit 1) colorList2) colorList1)
      (.ite (.var 0) colorList2 .nil))

def viewBody15 : Expr :=
  .letE (.call 0 [.pair (.var 1) (.lit 0),.var 0])
    (.letE (.call 0 [.pair (.var 2) (.lit 1),.var 1])
      (.letE (.call 0 [.pair (.var 3) (.lit 2),.var 2]) domainChecks))

private theorem color_list_one (p : Program) (env : List Value) (c : Nat) :
    Eval p env (.pair (.lit c) .nil) (.pair (.nat c) .nil) (c.size+3) := by
  convert Eval.pair (Eval.lit (p := p) env c) (Eval.nil env) using 1 <;> omega

private theorem color_list_two (p : Program) (env : List Value) (a b : Nat) :
    Eval p env (.pair (.lit a) (.pair (.lit b) .nil))
      (.pair (.nat a) (.pair (.nat b) .nil)) (a.size+b.size+5) := by
  convert Eval.pair (Eval.lit (p := p) env a) (color_list_one p env b) using 1 <;> omega

def domainTicks15 (a b c : Bool) : Nat :=
  if a then if b then 15 else if c then 18 else 13
  else if b then if c then 19 else 14 else if c then 15 else 10

private theorem domain_checks_exact (p : Program) (a b c : Bool) (s : Value) (u : Nat) :
    Eval p [boolVal c,boolVal b,boolVal a,s,.nat u] domainChecks
      (domainVal (domainFlags a b c)) (domainTicks15 a b c) := by
  have hA : Eval p [boolVal c,boolVal b,boolVal a,s,.nat u] (.var 2) (boolVal a) 3 := Eval.var rfl
  have hB : Eval p [boolVal c,boolVal b,boolVal a,s,.nat u] (.var 1) (boolVal b) 2 := Eval.var rfl
  have hC : Eval p [boolVal c,boolVal b,boolVal a,s,.nat u] (.var 0) (boolVal c) 1 := Eval.var rfl
  have sizeTwo : (2 : Nat).size=2 := by simpa using Nat.size_pow (n := 1)
  cases a <;> cases b <;> cases c
  all_goals first
    | (convert Eval.ite_zero hA (Eval.ite_zero hB (Eval.ite_zero hC (Eval.nil _))) using 1 <;> norm_num [domainChecks,domainTicks15,domainFlags,domainVal,boolVal])
    | (convert Eval.ite_zero hA (Eval.ite_zero hB (Eval.ite_pos (by decide) hC (color_list_one p _ 2))) using 1 <;> norm_num [domainChecks,domainTicks15,domainFlags,domainVal,boolVal,colorList2,sizeTwo])
    | (convert Eval.ite_zero hA (Eval.ite_pos (by decide) hB (Eval.ite_zero hC (color_list_one p _ 1))) using 1 <;> norm_num [domainChecks,domainTicks15,domainFlags,domainVal,boolVal,colorList1])
    | (convert Eval.ite_zero hA (Eval.ite_pos (by decide) hB (Eval.ite_pos (by decide) hC (color_list_two p _ 1 2))) using 1 <;> norm_num [domainChecks,domainTicks15,domainFlags,domainVal,boolVal,colorList2,sizeTwo])
    | (convert Eval.ite_pos (by decide) hA (Eval.ite_zero hB (Eval.ite_zero hC (color_list_one p _ 0))) using 1 <;> norm_num [domainChecks,domainTicks15,domainFlags,domainVal,boolVal,colorList0])
    | (convert Eval.ite_pos (by decide) hA (Eval.ite_zero hB (Eval.ite_pos (by decide) hC (color_list_two p _ 0 2))) using 1 <;> norm_num [domainChecks,domainTicks15,domainFlags,domainVal,boolVal,colorList2,sizeTwo])
    | (convert Eval.ite_pos (by decide) hA (Eval.ite_pos (by decide) hB (color_list_two p _ 0 1)) using 1 <;> norm_num [domainChecks,domainTicks15,domainFlags,domainVal,boolVal,colorList1])

theorem domain_checks_execution (p : Program) (a b c : Bool) (s : Value) (u : Nat) :
    BoundedRun p [boolVal c,boolVal b,boolVal a,s,.nat u] domainChecks
      (domainVal (domainFlags a b c)) 100 := by
  refine ⟨domainTicks15 a b c,domain_checks_exact p a b c s u,?_⟩
  cases a <;> cases b <;> cases c <;> decide

def viewTime15 (p : Program) (n : Nat) : Nat :=
  3*(memFactor p (n+3)*(3*n+1))+3*p.length+300

theorem view_source_execution15 {n : Nat} (p : Program) (h0 : lookup p 0=some memPairBody)
    (s : Exec.State n) (hs : s.length≤3*n) (u : Fin n) :
    BoundedRun p [stateVal s,.nat u.val] viewBody15 (domainVal (TwoSAT.viewC s u).1) (viewTime15 p n) := by
  let a := (Exec.memC (u,(0 : Color)) s).1
  let b := (Exec.memC (u,(1 : Color)) s).1
  let c := (Exec.memC (u,(2 : Color)) s).1
  obtain ⟨ta,ea,hba⟩ := source_color_query15 p h0 s hs u 0 [stateVal s,.nat u.val] 1 0 rfl rfl
  obtain ⟨tb,eb,hbb⟩ := source_color_query15 p h0 s hs u 1 [boolVal a,stateVal s,.nat u.val] 2 1 rfl rfl
  obtain ⟨tc,ec,hbc⟩ := source_color_query15 p h0 s hs u 2 [boolVal b,boolVal a,stateVal s,.nat u.val] 3 2 rfl rfl
  obtain ⟨td,ed,hbd⟩ := domain_checks_execution p a b c (stateVal s) u.val
  have result := Eval.letE ea (Eval.letE eb (Eval.letE ec ed))
  refine ⟨ta+(tb+(tc+td+1)+1)+1,?_,?_⟩
  · simpa only [viewBody15,TwoSAT.viewC,domainFlags,a,b,c] using result
  · unfold viewTime15
    omega

def constantFalseExpr : Expr := .pair (.lit 0) (.lit 0)
def constantTrueExpr : Expr := .pair (.lit 0) (.lit 1)
def literalTrueExpr : Expr := .pair (.lit 1) (.pair (.var 1) (.lit 1))
def literalFalseExpr : Expr := .pair (.lit 1) (.pair (.var 1) (.lit 0))

def avoidBody15 : Expr :=
  .ite (.isnil (.var 0)) constantFalseExpr
    (.ite (.isnil (.snd (.var 0)))
      (.pair (.lit 0) (.ite (.bin .eq (.fst (.var 0)) (.var 2)) (.lit 0) (.lit 1)))
      (.ite (.bin .eq (.var 2) (.fst (.var 0))) literalTrueExpr
        (.ite (.bin .eq (.var 2) (.fst (.snd (.var 0)))) literalFalseExpr constantTrueExpr)))

private def finiteCert15 (env : List Value) : Expr → Option (Value × Nat)
  | .var i => (env[i]?).map fun v => (v,i+1)
  | .lit n => some (.nat n,n.size+1)
  | .nil => some (.nil,1)
  | .pair a b => match finiteCert15 env a,finiteCert15 env b with
    | some (v,ta),some (w,tb) => some (.pair v w,ta+tb+1)
    | _,_ => none
  | .fst e => match finiteCert15 env e with
    | some (.pair v _,t) => some (v,t+1)
    | _ => none
  | .snd e => match finiteCert15 env e with
    | some (.pair _ w,t) => some (w,t+1)
    | _ => none
  | .isnil e => match finiteCert15 env e with
    | some (.nil,t) => some (.nat 1,t+1)
    | some (_,t) => some (.nat 0,t+1)
    | _ => none
  | .bin op a b => match finiteCert15 env a,finiteCert15 env b with
    | some (.nat x,ta),some (.nat y,tb) => some (.nat (evalOp op x y),ta+tb+scalarCost op x y)
    | _,_ => none
  | .ite c yes no => match finiteCert15 env c with
    | some (.nat k,tc) =>
      if k=0 then (finiteCert15 env no).map fun r => (r.1,tc+r.2+1)
      else (finiteCert15 env yes).map fun r => (r.1,tc+r.2+k.size+1)
    | _ => none
  | .letE e body => match finiteCert15 env e with
    | some (v,te) => (finiteCert15 (v::env) body).map fun r => (r.1,te+r.2+1)
    | _ => none
  | .call _ _ => none

private theorem finiteCert15_sound (p : Program) (env : List Value) (e : Expr) (v : Value) (t : Nat)
    (h : finiteCert15 env e=some (v,t)) : Eval p env e v t := by
  cases e with
  | var i =>
    cases he : env[i]? with
    | none => simp [finiteCert15,he] at h
    | some w =>
      simp only [finiteCert15,he,Option.map_some,Option.some.injEq,Prod.mk.injEq] at h
      rcases h with ⟨rfl,rfl⟩
      exact Eval.var he
  | lit n => cases h; exact Eval.lit _ _
  | nil => cases h; exact Eval.nil _
  | pair a b =>
    cases ha : finiteCert15 env a with
    | none => simp [finiteCert15,ha] at h
    | some ra =>
      rcases ra with ⟨va,ta⟩
      cases hb : finiteCert15 env b with
      | none => simp [finiteCert15,ha,hb] at h
      | some rb =>
        rcases rb with ⟨vb,tb⟩
        simp only [finiteCert15,ha,hb,Option.some.injEq,Prod.mk.injEq] at h
        rcases h with ⟨rfl,rfl⟩
        exact Eval.pair (finiteCert15_sound p env a _ _ ha) (finiteCert15_sound p env b _ _ hb)
  | fst e =>
    cases he : finiteCert15 env e with
    | none => simp [finiteCert15,he] at h
    | some r =>
      rcases r with ⟨value,t0⟩
      cases value with
      | nat n => simp [finiteCert15,he] at h
      | nil => simp [finiteCert15,he] at h
      | pair a b =>
        simp only [finiteCert15,he,Option.some.injEq,Prod.mk.injEq] at h
        rcases h with ⟨rfl,rfl⟩
        exact Eval.fst (finiteCert15_sound p env e _ _ he)
  | snd e =>
    cases he : finiteCert15 env e with
    | none => simp [finiteCert15,he] at h
    | some r =>
      rcases r with ⟨value,t0⟩
      cases value with
      | nat n => simp [finiteCert15,he] at h
      | nil => simp [finiteCert15,he] at h
      | pair a b =>
        simp only [finiteCert15,he,Option.some.injEq,Prod.mk.injEq] at h
        rcases h with ⟨rfl,rfl⟩
        exact Eval.snd (finiteCert15_sound p env e _ _ he)
  | isnil e =>
    cases he : finiteCert15 env e with
    | none => simp [finiteCert15,he] at h
    | some r =>
      rcases r with ⟨value,t0⟩
      cases value with
      | nil =>
        simp only [finiteCert15,he,Option.some.injEq,Prod.mk.injEq] at h
        rcases h with ⟨rfl,rfl⟩
        exact Eval.isnil_nil (finiteCert15_sound p env e _ _ he)
      | nat n =>
        simp only [finiteCert15,he,Option.some.injEq,Prod.mk.injEq] at h
        rcases h with ⟨rfl,rfl⟩
        exact Eval.isnil_nat (finiteCert15_sound p env e _ _ he)
      | pair a b =>
        simp only [finiteCert15,he,Option.some.injEq,Prod.mk.injEq] at h
        rcases h with ⟨rfl,rfl⟩
        exact Eval.isnil_pair (finiteCert15_sound p env e _ _ he)
  | bin op a b =>
    cases ha : finiteCert15 env a with
    | none => simp [finiteCert15,ha] at h
    | some ra =>
      rcases ra with ⟨va,ta⟩
      cases va with
      | nil => simp [finiteCert15,ha] at h
      | pair x y => simp [finiteCert15,ha] at h
      | nat x =>
        cases hb : finiteCert15 env b with
        | none => simp [finiteCert15,ha,hb] at h
        | some rb =>
          rcases rb with ⟨vb,tb⟩
          cases vb with
          | nil => simp [finiteCert15,ha,hb] at h
          | pair x y => simp [finiteCert15,ha,hb] at h
          | nat y =>
            simp only [finiteCert15,ha,hb,Option.some.injEq,Prod.mk.injEq] at h
            rcases h with ⟨rfl,rfl⟩
            exact Eval.bin op (finiteCert15_sound p env a _ _ ha) (finiteCert15_sound p env b _ _ hb)
  | ite c yes no =>
    cases hc : finiteCert15 env c with
    | none => simp [finiteCert15,hc] at h
    | some rc =>
      rcases rc with ⟨vc,tc⟩
      cases vc with
      | nil => simp [finiteCert15,hc] at h
      | pair x y => simp [finiteCert15,hc] at h
      | nat k =>
        by_cases hk : k=0
        · subst k
          cases hn : finiteCert15 env no with
          | none => simp [finiteCert15,hc,hn] at h
          | some rn =>
            rcases rn with ⟨vn,tn⟩
            simp only [finiteCert15,hc,ite_true,hn,Option.map_some,Option.some.injEq,Prod.mk.injEq] at h
            rcases h with ⟨rfl,rfl⟩
            exact Eval.ite_zero (finiteCert15_sound p env c _ _ hc) (finiteCert15_sound p env no _ _ hn)
        · cases hy : finiteCert15 env yes with
          | none => simp [finiteCert15,hc,hy,hk] at h
          | some ry =>
            rcases ry with ⟨vy,ty⟩
            simp only [finiteCert15,hc,if_neg hk,hy,Option.map_some,Option.some.injEq,Prod.mk.injEq] at h
            rcases h with ⟨rfl,rfl⟩
            exact Eval.ite_pos hk (finiteCert15_sound p env c _ _ hc) (finiteCert15_sound p env yes _ _ hy)
  | letE e body =>
    cases he : finiteCert15 env e with
    | none => simp [finiteCert15,he] at h
    | some re =>
      rcases re with ⟨ve,te⟩
      cases hb : finiteCert15 (ve::env) body with
      | none => simp [finiteCert15,he,hb] at h
      | some rb =>
        rcases rb with ⟨vb,tb⟩
        simp only [finiteCert15,he,hb,Option.map_some,Option.some.injEq,Prod.mk.injEq] at h
        rcases h with ⟨rfl,rfl⟩
        exact Eval.letE (finiteCert15_sound p env e _ _ he) (finiteCert15_sound p (ve::env) body _ _ hb)
  | call label args => simp [finiteCert15] at h
termination_by sizeOf e
decreasing_by all_goals subst_vars <;> simp_wf <;> omega


private theorem avoid_certificate_value {n : Nat} (d : TwoSAT.Domain) (u : Fin n) (c : Color) :
    (finiteCert15 [domainVal d,.nat u.val,.nat c.val] avoidBody15).map Prod.fst =
      some (atomVal (TwoSAT.avoidC d u c).1) := by
  cases d with
  | empty => rfl
  | single k => fin_cases k <;> fin_cases c <;> rfl
  | pair a b different => fin_cases a <;> fin_cases b <;> fin_cases c <;> rfl

private theorem avoid_certificate_bound {n : Nat} (d : TwoSAT.Domain) (u : Fin n) (c : Color) :
    ((finiteCert15 [domainVal d,.nat u.val,.nat c.val] avoidBody15).map Prod.snd).getD 0 ≤ 10000 := by
  have sizeTwo : (2 : Nat).size=2 := by simpa using Nat.size_pow (n := 1)
  cases d with
  | empty => norm_num [finiteCert15,avoidBody15,constantFalseExpr,domainVal]
  | single k =>
    fin_cases k <;> fin_cases c <;>
      norm_num [finiteCert15,avoidBody15,constantFalseExpr,constantTrueExpr,literalTrueExpr,literalFalseExpr,
        domainVal,evalOp,scalarCost,Nat.size_one,Nat.size_zero,sizeTwo]
  | pair a b different =>
    fin_cases a <;> fin_cases b <;> fin_cases c <;>
      norm_num [finiteCert15,avoidBody15,constantFalseExpr,constantTrueExpr,literalTrueExpr,literalFalseExpr,
        domainVal,evalOp,scalarCost,Nat.size_one,Nat.size_zero,sizeTwo]

theorem avoid_source_execution15 {n : Nat} (p : Program) (d : TwoSAT.Domain) (u : Fin n) (c : Color) :
    BoundedRun p [domainVal d,.nat u.val,.nat c.val] avoidBody15
      (atomVal (TwoSAT.avoidC d u c).1) 10000 := by
  have hv := avoid_certificate_value d u c
  have hb := avoid_certificate_bound d u c
  cases he : finiteCert15 [domainVal d,.nat u.val,.nat c.val] avoidBody15 with
  | none => simp only [he,Option.map_none] at hv; contradiction
  | some result =>
    rcases result with ⟨v,t⟩
    have eqv : v=atomVal (TwoSAT.avoidC d u c).1 := by simpa [he] using hv
    subst v
    exact ⟨t,finiteCert15_sound p _ _ _ _ he,by simpa [he] using hb⟩

end SmallDiameterColoring.SIM14.SAT
