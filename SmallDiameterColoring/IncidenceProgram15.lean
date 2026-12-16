import SmallDiameterColoring.CandidatesProgram15
import SmallDiameterColoring.B1Selection15

namespace SmallDiameterColoring.SIM14.Family15

open Propagation Arithmetic

private theorem andBound {p : Program} {env : List Value} {a b : Expr} {x y : Bool} {A B : Nat}
    (ha : BoundedRun p env a (boolVal x) A) (hb : BoundedRun p env b (boolVal y) B) :
    BoundedRun p env (andExpr a b) (boolVal (x&&y)) (A+B+3) := by
  obtain ⟨ta,ha,hA⟩ := ha
  obtain ⟨tb,hb,hB⟩ := hb
  cases x with
  | false => exact ⟨_,Eval.ite_zero (yes := b) ha (Eval.lit env 0),by simp; omega⟩
  | true => exact ⟨_,Eval.ite_pos (no := .lit 0) (by decide) ha hb,by simp; omega⟩

private def orExpr15 (a b : Expr) : Expr := .ite a (.lit 1) b

private theorem orBound {p : Program} {env : List Value} {a b : Expr} {x y : Bool} {A B : Nat}
    (ha : BoundedRun p env a (boolVal x) A) (hb : BoundedRun p env b (boolVal y) B) :
    BoundedRun p env (orExpr15 a b) (boolVal (x||y)) (A+B+4) := by
  obtain ⟨ta,ha,hA⟩ := ha
  obtain ⟨tb,hb,hB⟩ := hb
  cases x with
  | false => exact ⟨_,Eval.ite_zero (yes := .lit 1) ha hb,by omega⟩
  | true => exact ⟨_,Eval.ite_pos (no := b) (by decide) ha (Eval.lit env 1),by simp; omega⟩

private theorem flagBound (p : Program) (env : List Value) (i : Nat) (x : Bool)
    (h : env[i]?=some (boolVal x)) : BoundedRun p env (.var i) (boolVal x) (i+1) :=
  ⟨_,Eval.var h,le_rfl⟩

def routeFinishBody : Expr := andExpr (.var 3) (andExpr (.var 2) (andExpr (.var 1)
  (orExpr15 (.bin .eq (.var 9) (.var 8)) (.var 0))))

def routeBody : Expr :=
  .letE (.call 20 [.var 1,.var 5])
    (.letE (.call 0 [.pair (.var 6) (.var 3),.var 1])
      (.letE (.call 0 [.pair (.var 7) (.var 5),.var 2])
        (.letE (.call 0 [.pair (.var 7) (.var 8),.var 3]) routeFinishBody)))

def edgeBudget (p : Program) (n : Nat) := memFactor p (n+3)*(n*n+1)
def routeTime (p : Program) (n : Nat) :=
  ternaryTime15 p n+3*edgeBudget p n+eqBudget (n+3)+4*p.length+200

theorem route_body_execution (p : Program) (h0 : lookup p 0=some memPairBody)
    (h14 : lookup p 14=some muScanBody) (h20 : lookup p 20=some ternaryBody15)
    {n : Nat} (g : Exec.EGraph n) (s : Exec.State n) (hs : s.length≤3*n) (he : g.edges.length≤n*n)
    (u w z x : Fin n) :
    BoundedRun p [edgesVal g,stateVal s,.nat u.val,.nat w.val,.nat z.val,.nat x.val]
      routeBody (boolVal (Exec.routeC g s u w z x).1) (routeTime p n) := by
  let t := (Exec.ternaryC s x).1
  let a := (Exec.memC (x,u) g.edges).1
  let b := (Exec.memC (x,w) g.edges).1
  let c := (Exec.memC (z,x) g.edges).1
  let env0 := [edgesVal g,stateVal s,.nat u.val,.nat w.val,.nat z.val,.nat x.val]
  let env1 := boolVal t::env0
  let env2 := boolVal a::env1
  let env3 := boolVal b::env2
  let env4 := boolVal c::env3
  obtain ⟨tt,ht,hT⟩ := ternary_body_execution15 p h0 h14 s hs x
  have argsT : Evals p env0 [.var 1,.var 5] [stateVal s,.nat x.val] 11 :=
    Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl) (Evals.nil _))
  have runT := Eval.call argsT h20 ht
  obtain ⟨ta,ha,hA⟩ := edge_query_execution15 p h0 g he x u env1 6 3 1 rfl rfl rfl
  obtain ⟨tb,hb,hB⟩ := edge_query_execution15 p h0 g he x w env2 7 5 2 rfl rfl rfl
  obtain ⟨tc,hc,hC⟩ := edge_query_execution15 p h0 g he z x env3 7 8 3 rfl rfl rfl
  have eqRun : Eval p env4 (.bin .eq (.var 9) (.var 8)) (boolVal (decide (x=z)))
      (19+scalarCost .eq x.val z.val) := by
    simpa [evalOp,boolVal,Fin.ext_iff] using Eval.bin BinOp.eq
      (Eval.var (p := p) (env := env4) (i := 9) rfl) (Eval.var (p := p) (env := env4) (i := 8) rfl)
  have eqB := eq_scalar_bound x.val z.val (n+3) (by have hx := x.isLt; omega) (by have hz := z.isLt; omega)
  have eqBound : BoundedRun p env4 (.bin .eq (.var 9) (.var 8)) (boolVal (decide (x=z)))
      (19+eqBudget (n+3)) := ⟨_,eqRun,by omega⟩
  have f0 := flagBound p env4 0 c rfl
  have f1 := flagBound p env4 1 b rfl
  have f2 := flagBound p env4 2 a rfl
  have f3 := flagBound p env4 3 t rfl
  obtain ⟨tf,hf,hF⟩ := andBound f3 (andBound f2 (andBound f1 (orBound eqBound f0)))
  have hall := Eval.letE runT (Eval.letE ha (Eval.letE hb (Eval.letE hc hf)))
  refine ⟨11+tt+p.length+1+(ta+(tb+(tc+tf+1)+1)+1)+1,?_,?_⟩
  · simpa only [routeBody,routeFinishBody,Exec.routeC,env0,env1,env2,env3,env4,t,a,b,c,Bool.and_assoc] using hall
  · unfold routeTime edgeBudget
    omega

def routeScanFinish : Expr := .ite (.var 0) (.lit 1)
  (.call 271 [.var 1,.var 2,.var 3,.var 4,.var 5,.snd (.var 6)])
def routeScanBody : Expr := .ite (.isnil (.var 5)) (.lit 0)
  (.letE (.call 270 [.var 0,.var 1,.var 2,.var 3,.var 4,.fst (.var 5)]) routeScanFinish)
def routeScanUnit (p : Program) (n : Nat) := routeTime p n+2*p.length+100

theorem routeScan_body_execution (p : Program) (h0 : lookup p 0=some memPairBody)
    (h14 : lookup p 14=some muScanBody) (h20 : lookup p 20=some ternaryBody15)
    (h270 : lookup p 270=some routeBody) (h271 : lookup p 271=some routeScanBody)
    {n : Nat} (g : Exec.EGraph n) (s : Exec.State n) (hs : s.length≤3*n) (he : g.edges.length≤n*n)
    (u w z : Fin n) (xs : List (Fin n)) :
    BoundedRun p [edgesVal g,stateVal s,.nat u.val,.nat w.val,.nat z.val,natsVal (xs.map Fin.val)]
      routeScanBody (boolVal (Exec.routeScanC g s u w z xs).1) (routeScanUnit p n*(xs.length+1)) := by
  induction xs with
  | nil =>
    have hn : Eval p [edgesVal g,stateVal s,.nat u.val,.nat w.val,.nat z.val,natsVal []]
        (.isnil (.var 5)) (.nat 1) 7 := Eval.isnil_nil (Eval.var rfl)
    have hall := Eval.ite_pos (no := .letE (.call 270 [.var 0,.var 1,.var 2,.var 3,.var 4,.fst (.var 5)]) routeScanFinish)
      (by decide : (1:Nat)≠0) hn (Eval.lit (p := p) _ 0)
    refine ⟨10,?_,?_⟩
    · simpa [routeScanBody,Exec.routeScanC,boolVal,Nat.size_one] using hall
    · simp [routeScanUnit]
  | cons x xs ih =>
    obtain ⟨tt,ht,hT⟩ := route_body_execution p h0 h14 h20 g s hs he u w z x
    obtain ⟨tr,hr,hR⟩ := ih
    let env0 := [edgesVal g,stateVal s,.nat u.val,.nat w.val,.nat z.val,natsVal ((x::xs).map Fin.val)]
    let env1 := boolVal (Exec.routeC g s u w z x).1::env0
    have argsT : Evals p env0 [.var 0,.var 1,.var 2,.var 3,.var 4,.fst (.var 5)]
        [edgesVal g,stateVal s,.nat u.val,.nat w.val,.nat z.val,.nat x.val] 29 :=
      Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl)
        (Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl) (Evals.cons (Eval.fst (Eval.var rfl)) (Evals.nil _))))))
    have runT := Eval.call argsT h270 ht
    have hn : Eval p env0 (.isnil (.var 5)) (.nat 0) 7 := Eval.isnil_pair (Eval.var rfl)
    cases hb : (Exec.routeC g s u w z x).1 with
    | false =>
      have hf : Eval p env1 (.var 0) (.nat 0) 1 := by simpa only [env1,hb,boolVal,Bool.false_eq_true,ite_false] using (Eval.var (p := p) (env := env1) (i := 0) rfl)
      have argsR : Evals p env1 [.var 1,.var 2,.var 3,.var 4,.var 5,.snd (.var 6)]
          [edgesVal g,stateVal s,.nat u.val,.nat w.val,.nat z.val,natsVal (xs.map Fin.val)] 35 :=
        Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl)
          (Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl) (Evals.cons (Eval.snd (Eval.var rfl)) (Evals.nil _))))))
      have runR := Eval.call argsR h271 hr
      have finish := Eval.ite_zero (yes := .lit 1) hf runR
      have hall := Eval.ite_zero (yes := .lit 0) hn (Eval.letE runT finish)
      refine ⟨7+(29+tt+p.length+1+(1+(35+tr+p.length+1)+1)+1)+1,?_,?_⟩
      · simpa only [routeScanBody,routeScanFinish,Exec.routeScanC,hb,Bool.false_eq_true,ite_false,env0,env1] using hall
      · simp only [List.length_cons] at *
        unfold routeScanUnit at *
        nlinarith
    | true =>
      have hf : Eval p env1 (.var 0) (.nat 1) 1 := by simpa only [env1,hb,boolVal,ite_true] using (Eval.var (p := p) (env := env1) (i := 0) rfl)
      have finish := Eval.ite_pos (no := .call 271 [.var 1,.var 2,.var 3,.var 4,.var 5,.snd (.var 6)])
        (by decide : (1:Nat)≠0) hf (Eval.lit (p := p) env1 1)
      have hall := Eval.ite_zero (yes := .lit 0) hn (Eval.letE runT finish)
      refine ⟨7+(29+tt+p.length+1+(1+(Nat.size 1+1)+Nat.size 1+1)+1)+1,?_,?_⟩
      · simpa only [routeScanBody,routeScanFinish,Exec.routeScanC,hb,ite_true,env0,env1] using hall
      · simp only [Nat.size_one,List.length_cons]
        have hm : routeScanUnit p n≤routeScanUnit p n*(xs.length+1+1) := Nat.le_mul_of_pos_right _ (by omega)
        unfold routeScanUnit at *
        omega

def incidenceNeq : Expr := .ite (.bin .eq (.var 11) (.var 10)) (.lit 0) (.lit 1)
def incidenceFinish : Expr := andExpr incidenceNeq (andExpr (.var 6) (andExpr (.var 5)
  (andExpr (.var 4) (andExpr (.var 3) (andExpr (.var 2) (.var 0))))))
def incidenceBody : Expr :=
  .letE (.call 20 [.var 1,.var 4])
    (.letE (.call 20 [.var 2,.var 4])
      (.letE (.call 20 [.var 3,.var 4])
        (.letE (.call 20 [.var 4,.var 8])
          (.letE (.call 0 [.pair (.var 6) (.var 9),.var 4])
            (.letE (.call 101 [.var 11])
              (.letE (.call 271 [.var 6,.var 7,.var 10,.var 9,.var 11,.var 0]) incidenceFinish))))))

def incidenceTime (p : Program) (n : Nat) := 4*ternaryTime15 p n+edgeBudget p n+
  rangeTime p n+routeScanUnit p n*(n+1)+eqBudget (n+3)+10*p.length+500

theorem incidence_body_execution (p : Program) (h0 : lookup p 0=some memPairBody)
    (h14 : lookup p 14=some muScanBody) (h20 : lookup p 20=some ternaryBody15)
    (h100 : lookup p 100=some appendBody) (h101 : lookup p 101=some rangeBody)
    (h270 : lookup p 270=some routeBody) (h271 : lookup p 271=some routeScanBody)
    {n : Nat} (g : Exec.EGraph n) (s : Exec.State n) (hs : s.length≤3*n) (he : g.edges.length≤n*n)
    (r w u z : Fin n) :
    BoundedRun p [edgesVal g,stateVal s,.nat r.val,.nat w.val,.nat u.val,.nat z.val,.nat n]
      incidenceBody (boolVal (Exec.incidenceC g s r w u z).1) (incidenceTime p n) := by
  let tu := (Exec.ternaryC s u).1
  let tw := (Exec.ternaryC s w).1
  let tr := (Exec.ternaryC s r).1
  let tz := (Exec.ternaryC s z).1
  let edge := (Exec.memC (r,z) g.edges).1
  let vs := List.finRange n
  let paths := (Exec.routeScanC g s u w z vs).1
  let env0 := [edgesVal g,stateVal s,.nat r.val,.nat w.val,.nat u.val,.nat z.val,.nat n]
  let env1 := boolVal tu::env0
  let env2 := boolVal tw::env1
  let env3 := boolVal tr::env2
  let env4 := boolVal tz::env3
  let env5 := boolVal edge::env4
  let env6 := natsVal (List.range n)::env5
  let env7 := boolVal paths::env6
  obtain ⟨tU,hU,hUb⟩ := ternary_body_execution15 p h0 h14 s hs u
  obtain ⟨tW,hW,hWb⟩ := ternary_body_execution15 p h0 h14 s hs w
  obtain ⟨tR,hR,hRb⟩ := ternary_body_execution15 p h0 h14 s hs r
  obtain ⟨tZ,hZ,hZb⟩ := ternary_body_execution15 p h0 h14 s hs z
  have argsU : Evals p env0 [.var 1,.var 4] [stateVal s,.nat u.val] 10 :=
    Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl) (Evals.nil _))
  have runU := Eval.call argsU h20 hU
  have argsW : Evals p env1 [.var 2,.var 4] [stateVal s,.nat w.val] 11 :=
    Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl) (Evals.nil _))
  have runW := Eval.call argsW h20 hW
  have argsR : Evals p env2 [.var 3,.var 4] [stateVal s,.nat r.val] 12 :=
    Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl) (Evals.nil _))
  have runR := Eval.call argsR h20 hR
  have argsZ : Evals p env3 [.var 4,.var 8] [stateVal s,.nat z.val] 17 :=
    Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl) (Evals.nil _))
  have runZ := Eval.call argsZ h20 hZ
  obtain ⟨te,heRun,hEb⟩ := edge_query_execution15 p h0 g he r z env4 6 9 4 rfl rfl rfl
  have rangeRun := range_body_execution p h100 h101 n
  have argsV : Evals p env5 [.var 11] [.nat n] 14 := Evals.cons (Eval.var rfl) (Evals.nil _)
  have runV := Eval.call argsV h101 rangeRun
  obtain ⟨tp,hPaths,hPb⟩ := routeScan_body_execution p h0 h14 h20 h270 h271 g s hs he u w z vs
  have hVs : vs.map Fin.val=List.range n := List.map_coe_finRange n
  rw [hVs] at hPaths
  have argsP : Evals p env6 [.var 6,.var 7,.var 10,.var 9,.var 11,.var 0]
      [edgesVal g,stateVal s,.nat u.val,.nat w.val,.nat z.val,natsVal (List.range n)] 56 :=
    Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl)
      (Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl) (Evals.nil _))))))
  have runP := Eval.call argsP h271 hPaths
  have eqRun : Eval p env7 (.bin .eq (.var 11) (.var 10)) (.nat (evalOp .eq u.val w.val))
      (23+scalarCost .eq u.val w.val) := Eval.bin .eq (Eval.var rfl) (Eval.var rfl)
  have heqB := eq_scalar_bound u.val w.val (n+3) (by have hu := u.isLt; omega) (by have hw := w.isLt; omega)
  have neqBound : BoundedRun p env7 incidenceNeq (boolVal (decide (u≠w))) (30+eqBudget (n+3)) := by
    by_cases hh : u=w
    · have heq : evalOp .eq u.val w.val=1 := by simp [evalOp,hh]
      rw [heq] at eqRun
      have hall := Eval.ite_pos (no := .lit 1) (by decide : (1:Nat)≠0) eqRun (Eval.lit (p := p) env7 0)
      refine ⟨23+scalarCost .eq u.val w.val+(Nat.size 0+1)+Nat.size 1+1,?_,?_⟩
      · simpa [incidenceNeq,hh,boolVal] using hall
      · simp; omega
    · have hne : u.val≠w.val := by intro heq; exact hh (Fin.ext heq)
      have heq : evalOp .eq u.val w.val=0 := by simp [evalOp,hne]
      rw [heq] at eqRun
      have hall := Eval.ite_zero (yes := .lit 0) eqRun (Eval.lit (p := p) env7 1)
      refine ⟨23+scalarCost .eq u.val w.val+(Nat.size 1+1)+1,?_,?_⟩
      · simpa [incidenceNeq,hh,boolVal] using hall
      · simp; omega
  have fu := flagBound p env7 6 tu rfl
  have fw := flagBound p env7 5 tw rfl
  have fr := flagBound p env7 4 tr rfl
  have fz := flagBound p env7 3 tz rfl
  have fe := flagBound p env7 2 edge rfl
  have fp := flagBound p env7 0 paths rfl
  obtain ⟨tf,hFinish,hFb⟩ := andBound neqBound (andBound fu (andBound fw (andBound fr (andBound fz (andBound fe fp)))))
  have hall := Eval.letE runU (Eval.letE runW (Eval.letE runR (Eval.letE runZ
    (Eval.letE heRun (Eval.letE runV (Eval.letE runP hFinish))))))
  refine ⟨10+tU+p.length+1+(11+tW+p.length+1+(12+tR+p.length+1+
    (17+tZ+p.length+1+(te+(14+rangeTime p n+p.length+1+(56+tp+p.length+1+tf+1)+1)+1)+1)+1)+1)+1,?_,?_⟩
  · simpa only [incidenceBody,incidenceFinish,Exec.incidenceC,(Exec.ofFnC_spec _).1,env0,env1,env2,env3,env4,env5,env6,env7,
      tu,tw,tr,tz,edge,paths,vs,Bool.and_assoc] using hall
  · have hlen : vs.length=n := List.length_finRange
    rw [hlen] at hPb
    unfold incidenceTime edgeBudget
    omega

theorem incidence_operational_overhead (p : Program) (h0 : lookup p 0=some memPairBody)
    (h14 : lookup p 14=some muScanBody) (h20 : lookup p 20=some ternaryBody15)
    (h100 : lookup p 100=some appendBody) (h101 : lookup p 101=some rangeBody)
    (h270 : lookup p 270=some routeBody) (h271 : lookup p 271=some routeScanBody)
    {n : Nat} (g : Exec.EGraph n) (s : Exec.State n) (hs : s.length≤3*n) (he : g.edges.length≤n*n)
    (r w u z : Fin n) :
    BoundedRun p [edgesVal g,stateVal s,.nat r.val,.nat w.val,.nat u.val,.nat z.val,.nat n]
      incidenceBody (boolVal (Exec.incidenceC g s r w u z).1)
      (incidenceTime p n*(Exec.incidenceC g s r w u z).2) := by
  obtain ⟨t,ht,hT⟩ := incidence_body_execution p h0 h14 h20 h100 h101 h270 h271 g s hs he r w u z
  have hpos : 1≤(Exec.incidenceC g s r w u z).2 := by simp only [Exec.incidenceC]; omega
  exact ⟨t,ht,hT.trans (by simpa using Nat.mul_le_mul_left (incidenceTime p n) hpos)⟩

set_option maxHeartbeats 3000000 in
theorem incidenceTime_polynomial (p : Program) (n : Nat) :
    incidenceTime p n≤10000000000*(p.length+1)*(n+5)^9 := by
  have hr := rangeTime_bound p n
  unfold incidenceTime routeScanUnit routeTime edgeBudget ternaryTime15 muScanStep memFactor eqBudget
  unfold scalarCeiling at hr ⊢
  ring_nf at hr ⊢
  omega

end SmallDiameterColoring.SIM14.Family15
