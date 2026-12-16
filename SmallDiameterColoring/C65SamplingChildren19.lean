import SmallDiameterColoring.C65SamplingPrime19
import SmallDiameterColoring.C65OrdinaryBranches19

namespace SmallDiameterColoring.D3C65.SamplingCost19
open Exec SIM14 SIM14.Propagation
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

/-- Price supplied by the existing closed child procedure. -/
def longChild19 {n : Nat} (G : EGraph n) (s : State n) (v : Fin n) (c : Color) : Costed.Run (State n) :=
  let child:=childC G s v c
  (child.1,childFactor rulesProgram15 n*child.2)

theorem long_child_value19 {n : Nat} (G : EGraph n) (s : State n) (v : Fin n) (c : Color) :
    (longChild19 G s v c).1=child G s v c := childC_value G s v c

theorem long_child_execution19 {n : Nat} (G : EGraph n) (s : State n) (v : Fin n) (c : Color) :
    BoundedRun rulesProgram15 [edgesVal G,stateVal s,pairVal (indexPair (v,c)),.nat n] childBody
      (stateVal (longChild19 G s v c).1) (longChild19 G s v c).2 :=
  child_source_execution rulesProgram15 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl G s v c

def shortChild19 {n : Nat} (G : EGraph n) (s : State n) (v : Fin n) (c : Color) : Costed.Run (State n) :=
  let closed:=saturateC G (excluded s v c)
  (closed.1,eraseFactor rulesProgram15 (n+3)*(s.length+1)+saturateFactor rulesProgram15 n*closed.2+3*rulesProgram15.length+100)

theorem short_child_value19 {n : Nat} (G : EGraph n) (s : State n) (v : Fin n) (c : Color) :
    (shortChild19 G s v c).1=shortChild G s v c := saturateC_result G (excluded s v c)

theorem short_child_execution19 {n : Nat} (G : EGraph n) (s : State n) (v : Fin n) (c : Color) :
    BoundedRun rulesProgram15 [edgesVal G,stateVal s,pairVal (indexPair (v,c)),.nat n] shortChildBody15
      (stateVal (shortChild19 G s v c).1) (shortChild19 G s v c).2 := by
  let p:=rulesProgram15
  let env0:=[edgesVal G,stateVal s,pairVal (indexPair (v,c)),Value.nat n]
  let env1:=stateVal (excluded s v c)::env0
  obtain ⟨te,erased,eBound⟩:=excluded_source_execution15 p rfl rfl s v c
  have callErase : Eval p env0 (.call 38 [.var 2,.var 1]) (stateVal (excluded s v c)) (8+te+p.length+1) :=
    Eval.call (Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl) (Evals.nil _))) rfl erased
  obtain ⟨ts,propagated,pBound⟩:=saturate_source_execution p rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl G (excluded s v c)
  have callPropagate : Eval p env1 (.call 5 [.var 1,.var 0,.var 4]) (stateVal (saturateC G (excluded s v c)).1)
      (12+ts+p.length+1) :=
    Eval.call (Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl) (Evals.nil _)))) rfl propagated
  refine ⟨(8+te+p.length+1)+(12+ts+p.length+1)+1,?_,?_⟩
  · simpa only [shortChild19,shortChildBody15] using Eval.letE callErase callPropagate
  · change _≤eraseFactor p (n+3)*(s.length+1)+saturateFactor p n*(saturateC G (excluded s v c)).2+3*p.length+100
    omega

def childrenBudget19 (N : Nat) : Nat := 1000000000000000*(rulesProgram15.length+100)*(N+5)^12

theorem erase_factor_bound19 {n N : Nat} (hn : n≤N) :
    eraseFactor rulesProgram15 (n+3)≤1000*(rulesProgram15.length+1)*(N+5)^3 := by
  have mono : eraseFactor rulesProgram15 (n+3)≤eraseFactor rulesProgram15 (N+3) := by
    unfold eraseFactor memFactor eqBudget
    gcongr
  have polynomial : eraseFactor rulesProgram15 (N+3)≤1000*(rulesProgram15.length+1)*(N+5)^3 := by
    unfold eraseFactor memFactor eqBudget
    generalize rulesProgram15.length=P
    ring_nf
    omega
  exact mono.trans polynomial

theorem long_child_bound19 {n N : Nat} (G : EGraph n) (s : State n) (v : Fin n) (c : Color)
    (hn : n≤N) (hs : s.length≤3*N) (he : G.edges.length≤N*N) :
    (longChild19 G s v c).2≤childrenBudget19 N := by
  have factor:=(childFactor_polynomial rulesProgram15 n).trans
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega : n+5≤N+5) 5))
  have base:=Ordinary19.child_count_base19 G s v c hn hs he
  have prop:=source_propagation_polynomial N
  have small : N+1≤(N+5)^5 := (show N+1≤N+5 by omega).trans (Nat.le_self_pow (by decide) _)
  have count : (childC G s v c).2≤5000*(N+5)^5 := by omega
  have bound:=Nat.mul_le_mul factor count
  have scaled : (longChild19 G s v c).2≤5000000000*(rulesProgram15.length+1)*(N+5)^10 := by
    change childFactor rulesProgram15 n*(childC G s v c).2≤_
    calc
      _≤(1000000*(rulesProgram15.length+1)*(N+5)^5)*(5000*(N+5)^5) := bound
      _=5000000000*(rulesProgram15.length+1)*(N+5)^10 := by generalize rulesProgram15.length=P; ring
  have powers : (N+5)^10≤(N+5)^12 := Nat.pow_le_pow_right (by omega) (by decide)
  unfold childrenBudget19
  generalize rulesProgram15.length=P at *
  exact scaled.trans (by gcongr <;> omega)

theorem short_child_bound19 {n N : Nat} (G : EGraph n) (s : State n) (v : Fin n) (c : Color)
    (hn : n≤N) (hs : s.length≤3*N) (he : G.edges.length≤N*N) :
    (shortChild19 G s v c).2≤childrenBudget19 N := by
  have erased:=erase_factor_bound19 hn
  have factor:=(saturateFactor_polynomial rulesProgram15 n).trans
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega : n+5≤N+5) 5))
  have length : (excluded s v c).length≤3*N := (excluded_length s v c).trans hs
  have count:=Ordinary19.propagate_count19 G (excluded s v c) hn length he
  have erasedCost:=Nat.mul_le_mul erased (show s.length+1≤4*(N+5) by omega)
  have propagatedCost:=Nat.mul_le_mul factor count
  have eraseBound : eraseFactor rulesProgram15 (n+3)*(s.length+1)≤4000*(rulesProgram15.length+1)*(N+5)^4 := by
    calc
      _≤(1000*(rulesProgram15.length+1)*(N+5)^3)*(4*(N+5)) := erasedCost
      _=4000*(rulesProgram15.length+1)*(N+5)^4 := by generalize rulesProgram15.length=P; ring
  have propBound : saturateFactor rulesProgram15 n*(saturateC G (excluded s v c)).2≤
      100000000*(rulesProgram15.length+1)*(N+5)^10 := by
    change saturateFactor rulesProgram15 n*(Ordinary19.propagateC19 G (excluded s v c)).2≤_
    calc
      _≤(100000*(rulesProgram15.length+1)*(N+5)^5)*(1000*(N+5)^5) := propagatedCost
      _=100000000*(rulesProgram15.length+1)*(N+5)^10 := by generalize rulesProgram15.length=P; ring
  have p4 : (N+5)^4≤(N+5)^12 := Nat.pow_le_pow_right (by omega) (by decide)
  have p10 : (N+5)^10≤(N+5)^12 := Nat.pow_le_pow_right (by omega) (by decide)
  have p1 : 1≤(N+5)^12 := Nat.one_le_pow _ _ (by omega)
  have e:=eraseBound.trans (Nat.mul_le_mul_left _ p4)
  have p:=propBound.trans (Nat.mul_le_mul_left _ p10)
  unfold shortChild19 childrenBudget19
  dsimp only
  generalize rulesProgram15.length=P at *
  nlinarith

end SmallDiameterColoring.D3C65.SamplingCost19
