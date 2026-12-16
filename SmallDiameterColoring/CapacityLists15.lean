import SmallDiameterColoring.IncidenceProgram15
import SmallDiameterColoring.B2Discovery15
import SmallDiameterColoring.CapacityOperationalCost

namespace SmallDiameterColoring.SIM14.Capacity15

open Propagation Arithmetic Family15

private theorem capAnd15 {p : Program} {env : List Value} {a b : Expr} {x y : Bool} {A B : Nat}
    (ha : BoundedRun p env a (boolVal x) A) (hb : BoundedRun p env b (boolVal y) B) :
    BoundedRun p env (andExpr a b) (boolVal (x&&y)) (A+B+3) := by
  obtain ⟨ta,ha,hA⟩ := ha; obtain ⟨tb,hb,hB⟩ := hb
  cases x with
  | false => exact ⟨_,Eval.ite_zero (yes := b) ha (Eval.lit env 0),by simp; omega⟩
  | true => exact ⟨_,Eval.ite_pos (no := .lit 0) (by decide) ha hb,by simp; omega⟩

def originFlag15 {n : Nat} (s : Exec.State n) (w u : Fin n) : Costed.Run Bool :=
  let t := Exec.ternaryC s u
  (t.1 && decide (u≠w),t.2+1)
def originFlagBody15 : Expr := .letE (.call 20 [.fst (.var 1),.var 0])
  (andExpr (.var 0) (.bin .eq (.bin .eq (.var 1) (.snd (.var 2))) (.lit 0)))
def originFilterBody15 : Expr := filterLoopBody 301 300
def originBody15 : Expr := .letE (.call 101 [.var 2])
  (.letE (.pair (.var 1) (.var 2)) (.call 301 [.var 1,.var 0]))
def originFlagFactor15 (p : Program) (n : Nat) := ternaryTime15 p n+eqBudget (n+3)+p.length+100
def originFactor15 (p : Program) (n : Nat) :=
  rangeTime p n+loopFactor p (originFlagFactor15 p n)+10*p.length+100

theorem origin_flag_execution15 {n : Nat} (p : Program) (h0 : lookup p 0=some memPairBody)
    (h14 : lookup p 14=some muScanBody) (h20 : lookup p 20=some ternaryBody15)
    (s : Exec.State n) (hs : s.length≤3*n) (w u : Fin n) :
    BoundedRun p [.nat u.val,.pair (stateVal s) (.nat w.val)] originFlagBody15
      (boolVal (originFlag15 s w u).1) (originFlagFactor15 p n*(originFlag15 s w u).2) := by
  let env0 := [Value.nat u.val,.pair (stateVal s) (.nat w.val)]
  let envT := boolVal (Exec.ternaryC s u).1::env0
  obtain ⟨tt,ht,hT⟩ := ternary_body_execution15 p h0 h14 s hs u
  have htCall : Eval p env0 (.call 20 [.fst (.var 1),.var 0]) (boolVal (Exec.ternaryC s u).1)
      (7+tt+p.length+1) :=
    Eval.call (Evals.cons (Eval.fst (Eval.var rfl)) (Evals.cons (Eval.var rfl) (Evals.nil env0))) h20 ht
  have heq : Eval p envT (.bin .eq (.var 1) (.snd (.var 2))) (.nat (evalOp .eq u.val w.val))
      (6+scalarCost .eq u.val w.val) := Eval.bin .eq (Eval.var rfl) (Eval.snd (Eval.var rfl))
  have hnot : BoundedRun p envT (.bin .eq (.bin .eq (.var 1) (.snd (.var 2))) (.lit 0))
      (boolVal (decide (u≠w))) (eqBudget (n+3)+30) := by
    refine ⟨6+scalarCost .eq u.val w.val+(Nat.size 0+1)+scalarCost .eq (evalOp .eq u.val w.val) 0,?_,?_⟩
    · have hh := Eval.bin .eq heq (Eval.lit envT 0)
      by_cases h : u=w
      · have hv : u.val=w.val := congrArg Fin.val h
        simpa [evalOp,boolVal,h,hv] using hh
      · have hv : u.val≠w.val := by intro he; exact h (Fin.ext he)
        simpa [evalOp,boolVal,h,hv] using hh
    · have he := eq_scalar_bound u.val w.val (n+3) (by have := u.isLt; omega) (by have := w.isLt; omega)
      have hb : scalarCost .eq (evalOp .eq u.val w.val) 0≤10 := by
        by_cases h : u.val=w.val <;> norm_num [evalOp,scalarCost,h]
      simp only [Nat.size_zero]
      omega
  have hflag : BoundedRun p envT (.var 0) (boolVal (Exec.ternaryC s u).1) 1 := ⟨_,Eval.var rfl,le_rfl⟩
  obtain ⟨tf,hf,hF⟩ := capAnd15 hflag hnot
  have hall := Eval.letE htCall hf
  have hp : 1≤(originFlag15 s w u).2 := by simp only [originFlag15]; omega
  have hbound : 7+tt+p.length+1+tf+1≤originFlagFactor15 p n := by unfold originFlagFactor15; omega
  refine ⟨_,hall,?_⟩
  exact hbound.trans (by simpa only [Nat.mul_one] using Nat.mul_le_mul_left (originFlagFactor15 p n) hp)

theorem origin_source_execution15 {n : Nat} (p : Program) (h0 : lookup p 0=some memPairBody)
    (h14 : lookup p 14=some muScanBody) (h20 : lookup p 20=some ternaryBody15)
    (h300 : lookup p 300=some originFlagBody15) (h301 : lookup p 301=some originFilterBody15)
    (h100 : lookup p 100=some appendBody) (h101 : lookup p 101=some rangeBody)
    (s : Exec.State n) (hs : s.length≤3*n) (w : Fin n) :
    BoundedRun p [stateVal s,.nat w.val,.nat n] originBody15
      (natsVal ((Exec.originListC s w).1.map Fin.val)) (originFactor15 p n*(Exec.originListC s w).2) := by
  let ctx := Value.pair (stateVal s) (.nat w.val)
  let f := originFlag15 s w
  obtain ⟨tf,hf,hF⟩ := filter_loop_execution p 301 300 originFlagBody15 h301 h300
    (fun u : Fin n => Value.nat u.val) f (List.finRange n) ctx (originFlagFactor15 p n)
    (by intro u hu; exact origin_flag_execution15 p h0 h14 h20 s hs w u)
  have hx : listVal ((List.finRange n).map (fun u => Value.nat u.val))=natsVal (List.range n) := by
    simpa only [natsVal,List.map_map] using congrArg (fun xs : List Nat => listVal (xs.map Value.nat)) (List.map_coe_finRange n)
  rw [hx] at hf
  have hsource : Exec.originListC s w = ((Costed.filterM f (List.finRange n)).1,
      (Exec.ofFnC (fun v : Fin n => v)).2+(Costed.filterM f (List.finRange n)).2+1) := by
    simp only [Exec.originListC,(Exec.ofFnC_spec _).1,f,originFlag15]
    rfl
  have ho : (Costed.filterM f (List.finRange n)).1=(Exec.originListC s w).1 := by rw [hsource]
  have hvalue : listVal ((Costed.filterM f (List.finRange n)).1.map (fun u => Value.nat u.val))=
      natsVal ((Exec.originListC s w).1.map Fin.val) := by rw [ho]; simp only [natsVal,List.map_map,Function.comp_def]
  rw [hvalue] at hf
  let env0 := [stateVal s,.nat w.val,.nat n]
  let envR := natsVal (List.range n)::env0
  let envC := ctx::envR
  have hrange := range_body_execution p h100 h101 n
  have hr : Eval p env0 (.call 101 [.var 2]) (natsVal (List.range n)) (5+rangeTime p n+p.length+1) :=
    Eval.call (Evals.cons (Eval.var rfl) (Evals.nil env0)) h101 hrange
  have hc : Eval p envR (.pair (.var 1) (.var 2)) ctx 6 := Eval.pair (Eval.var rfl) (Eval.var rfl)
  have hfCall : Eval p envC (.call 301 [.var 1,.var 0]) (natsVal ((Exec.originListC s w).1.map Fin.val))
      (6+tf+p.length+1) :=
    Eval.call (Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl) (Evals.nil envC))) h301 hf
  have hp : 1≤(Exec.originListC s w).2 := by simp only [Exec.originListC]; omega
  have hfilter : (Costed.filterM f (List.finRange n)).2≤(Exec.originListC s w).2 := by
    rw [hsource]
    omega
  refine ⟨_,Eval.letE hr (Eval.letE hc hfCall),?_⟩
  have hFpay := hF.trans (Nat.mul_le_mul_left (loopFactor p (originFlagFactor15 p n)) hfilter)
  have hsmall := Nat.mul_le_mul_left (rangeTime p n+10*p.length+100) hp
  unfold originFactor15
  nlinarith

def anchorFlag15 {n : Nat} (g : Exec.EGraph n) (s : Exec.State n) (r z : Fin n) : Costed.Run Bool :=
  let t := Exec.ternaryC s z
  let e := Exec.memC (r,z) g.edges
  (t.1 && e.1,t.2+e.2+1)
def anchorFlagBody15 : Expr :=
  .letE (.fst (.var 1))
    (.letE (.fst (.snd (.var 2)))
      (.letE (.snd (.snd (.var 3)))
        (.letE (.call 20 [.var 1,.var 3])
          (.letE (.call 0 [.pair (.var 1) (.var 4),.var 3]) (andExpr (.var 1) (.var 0))))))
def anchorFilterBody15 : Expr := filterLoopBody 304 303
def anchorBody15 : Expr := .letE (.call 101 [.var 3])
  (.letE (.pair (.var 1) (.pair (.var 2) (.var 3))) (.call 304 [.var 1,.var 0]))
def anchorFlagFactor15 (p : Program) (n : Nat) :=
  ternaryTime15 p n+memFactor p (n+3)*(n*n+1)+2*p.length+200
def anchorFactor15 (p : Program) (n : Nat) :=
  rangeTime p n+loopFactor p (anchorFlagFactor15 p n)+10*p.length+100

theorem anchor_flag_execution15 {n : Nat} (p : Program) (h0 : lookup p 0=some memPairBody)
    (h14 : lookup p 14=some muScanBody) (h20 : lookup p 20=some ternaryBody15)
    (g : Exec.EGraph n) (s : Exec.State n) (hs : s.length≤3*n) (he : g.edges.length≤n*n) (r z : Fin n) :
    BoundedRun p [.nat z.val,.pair (edgesVal g) (.pair (stateVal s) (.nat r.val))] anchorFlagBody15
      (boolVal (anchorFlag15 g s r z).1) (anchorFlagFactor15 p n*(anchorFlag15 g s r z).2) := by
  let ctx := Value.pair (edgesVal g) (.pair (stateVal s) (.nat r.val))
  let env0 := [Value.nat z.val,ctx]
  let envE := edgesVal g::env0
  let envS := stateVal s::envE
  let envR := Value.nat r.val::envS
  let envT := boolVal (Exec.ternaryC s z).1::envR
  let envF := boolVal (Exec.memC (r,z) g.edges).1::envT
  have hEdge : Eval p env0 (.fst (.var 1)) (edgesVal g) 3 := Eval.fst (Eval.var rfl)
  have hState : Eval p envE (.fst (.snd (.var 2))) (stateVal s) 5 := Eval.fst (Eval.snd (Eval.var rfl))
  have hR : Eval p envS (.snd (.snd (.var 3))) (.nat r.val) 6 := Eval.snd (Eval.snd (Eval.var rfl))
  obtain ⟨tt,ht,hT⟩ := ternary_body_execution15 p h0 h14 s hs z
  have htCall : Eval p envR (.call 20 [.var 1,.var 3]) (boolVal (Exec.ternaryC s z).1) (9+tt+p.length+1) :=
    Eval.call (Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl) (Evals.nil envR))) h20 ht
  obtain ⟨te,heval,hE⟩ := edge_query_execution15 p h0 g he r z envT 1 4 3 rfl rfl rfl
  have h1 : BoundedRun p envF (.var 1) (boolVal (Exec.ternaryC s z).1) 2 := ⟨_,Eval.var rfl,le_rfl⟩
  have h2 : BoundedRun p envF (.var 0) (boolVal (Exec.memC (r,z) g.edges).1) 1 := ⟨_,Eval.var rfl,le_rfl⟩
  obtain ⟨tf,hf,hF⟩ := capAnd15 h1 h2
  have hall := Eval.letE hEdge (Eval.letE hState (Eval.letE hR (Eval.letE htCall (Eval.letE heval hf))))
  have hp : 1≤(anchorFlag15 g s r z).2 := by simp only [anchorFlag15]; omega
  have hbound : 3+(5+(6+(9+tt+p.length+1+(te+tf+1)+1)+1)+1)+1≤anchorFlagFactor15 p n := by
    unfold anchorFlagFactor15
    omega
  refine ⟨_,hall,?_⟩
  exact hbound.trans (by simpa only [Nat.mul_one] using Nat.mul_le_mul_left (anchorFlagFactor15 p n) hp)

theorem anchor_source_execution15 {n : Nat} (p : Program) (h0 : lookup p 0=some memPairBody)
    (h14 : lookup p 14=some muScanBody) (h20 : lookup p 20=some ternaryBody15)
    (h303 : lookup p 303=some anchorFlagBody15) (h304 : lookup p 304=some anchorFilterBody15)
    (h100 : lookup p 100=some appendBody) (h101 : lookup p 101=some rangeBody)
    (g : Exec.EGraph n) (s : Exec.State n) (hs : s.length≤3*n) (he : g.edges.length≤n*n) (r : Fin n) :
    BoundedRun p [edgesVal g,stateVal s,.nat r.val,.nat n] anchorBody15
      (natsVal ((Exec.anchorListC g s r).1.map Fin.val)) (anchorFactor15 p n*(Exec.anchorListC g s r).2) := by
  let ctx := Value.pair (edgesVal g) (.pair (stateVal s) (.nat r.val))
  let f := anchorFlag15 g s r
  obtain ⟨tf,hf,hF⟩ := filter_loop_execution p 304 303 anchorFlagBody15 h304 h303
    (fun u : Fin n => Value.nat u.val) f (List.finRange n) ctx (anchorFlagFactor15 p n)
    (by intro z hz; exact anchor_flag_execution15 p h0 h14 h20 g s hs he r z)
  have hx : listVal ((List.finRange n).map (fun u => Value.nat u.val))=natsVal (List.range n) := by
    simpa only [natsVal,List.map_map] using congrArg (fun xs : List Nat => listVal (xs.map Value.nat)) (List.map_coe_finRange n)
  rw [hx] at hf
  have hsource : Exec.anchorListC g s r = ((Costed.filterM f (List.finRange n)).1,
      (Exec.ofFnC (fun v : Fin n => v)).2+(Costed.filterM f (List.finRange n)).2+1) := by
    simp only [Exec.anchorListC,(Exec.ofFnC_spec _).1,f,anchorFlag15]
    rfl
  have ho : (Costed.filterM f (List.finRange n)).1=(Exec.anchorListC g s r).1 := by rw [hsource]
  have hvalue : listVal ((Costed.filterM f (List.finRange n)).1.map (fun u => Value.nat u.val))=
      natsVal ((Exec.anchorListC g s r).1.map Fin.val) := by rw [ho]; simp only [natsVal,List.map_map,Function.comp_def]
  rw [hvalue] at hf
  let env0 := [edgesVal g,stateVal s,.nat r.val,.nat n]
  let envR := natsVal (List.range n)::env0
  let envC := ctx::envR
  have hrange := range_body_execution p h100 h101 n
  have hr : Eval p env0 (.call 101 [.var 3]) (natsVal (List.range n)) (6+rangeTime p n+p.length+1) :=
    Eval.call (Evals.cons (Eval.var rfl) (Evals.nil env0)) h101 hrange
  have hc : Eval p envR (.pair (.var 1) (.pair (.var 2) (.var 3))) ctx 11 :=
    Eval.pair (Eval.var rfl) (Eval.pair (Eval.var rfl) (Eval.var rfl))
  have hfCall : Eval p envC (.call 304 [.var 1,.var 0]) (natsVal ((Exec.anchorListC g s r).1.map Fin.val))
      (6+tf+p.length+1) :=
    Eval.call (Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl) (Evals.nil envC))) h304 hf
  have hp : 1≤(Exec.anchorListC g s r).2 := by simp only [Exec.anchorListC]; omega
  have hfilter : (Costed.filterM f (List.finRange n)).2≤(Exec.anchorListC g s r).2 := by
    rw [hsource]
    omega
  refine ⟨_,Eval.letE hr (Eval.letE hc hfCall),?_⟩
  have hFpay := hF.trans (Nat.mul_le_mul_left (loopFactor p (anchorFlagFactor15 p n)) hfilter)
  have hsmall := Nat.mul_le_mul_left (rangeTime p n+10*p.length+100) hp
  unfold anchorFactor15
  nlinarith

theorem originFactor_polynomial15 (p : Program) (n : Nat) :
    originFactor15 p n≤1000000000*(p.length+1)*(n+5)^8 := by
  have hr := rangeTime_bound p n
  unfold originFactor15 originFlagFactor15 loopFactor ternaryTime15 muScanStep memFactor eqBudget
  unfold scalarCeiling at hr ⊢
  ring_nf at hr ⊢
  omega

theorem anchorFactor_polynomial15 (p : Program) (n : Nat) :
    anchorFactor15 p n≤1000000000*(p.length+1)*(n+5)^8 := by
  have hr := rangeTime_bound p n
  unfold anchorFactor15 anchorFlagFactor15 loopFactor ternaryTime15 muScanStep memFactor eqBudget
  unfold scalarCeiling at hr ⊢
  ring_nf at hr ⊢
  omega

end SmallDiameterColoring.SIM14.Capacity15
