import SmallDiameterColoring.C65OrdinaryBranches19

namespace SmallDiameterColoring.D3C65.Ordinary19
open Exec D3 SIM14 SIM14.Propagation
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

def twoPinC19 {n : Nat} (G : EGraph n) (s : State n) (v z : Fin n) (c d : Color) : Costed.Run (State n) :=
  let first := Costed.filterM (fun a => (decide (a.1=v → a.2=c),2)) s
  let second := childC G first.1 z d
  (second.1,first.2+second.2+2)

theorem twoPin_value19 {n : Nat} (G : EGraph n) (s : State n) (v z : Fin n) (c d : Color) :
    (twoPinC19 G s v z c d).1=twoChild G s v z c d := by
  simp only [twoPinC19,Costed.filterM_value,childC_value,child,twoChild,assigned]

theorem twoPin_count19 {n N : Nat} (G : EGraph n) (s : State n) (v z : Fin n) (c d : Color)
    (hn : n≤N) (hs : s.length≤3*N) (he : G.edges.length≤N*N) :
    (twoPinC19 G s v z c d).2≤12*s.length+polynomial N+5 := by
  have first := Costed.filterM_bound (fun a : Fin n×Color => (decide (a.1=v → a.2=c),2)) s 2 (by intro a ha; rfl)
  have length : (Costed.filterM (fun a : Fin n×Color => (decide (a.1=v → a.2=c),2)) s).1.length≤s.length := by
    rw [Costed.filterM_value]
    exact List.length_filter_le _ _
  have second := child_count_base19 G _ z d hn (length.trans hs) he
  simp only [twoPinC19]
  omega

-- Environment: edges, state, v, z, c, d, vertex count.
def twoPinBody19 : Expr :=
  .letE (.call 16 [.pair (.var 2) (.var 4),.var 1])
    (.call 17 [.var 1,.var 0,.pair (.var 4) (.var 6),.var 7])

def twoPinMachineConstant19 : Nat := 1000000000000*(rulesProgram15.length+30)

theorem twoPin_eval19 {n N : Nat} (G : EGraph n) (s : State n) (v z : Fin n) (c d : Color)
    (hn : n≤N) (hs : s.length≤3*N) (he : G.edges.length≤N*N) :
    ∃ticks, Eval rulesProgram15 [edgesVal G,stateVal s,.nat v.val,.nat z.val,.nat c.val,.nat d.val,.nat n]
      twoPinBody19 (stateVal (twoChild G s v z c d)) ticks ∧
      ticks≤twoPinMachineConstant19*(N+5)^10 := by
  let p := rulesProgram15
  obtain ⟨ta,ha,hA⟩ := assigned_source_execution p rfl s v c
  obtain ⟨tc,hc,hC⟩ := child_source_execution p rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl G (assigned s v c) z d
  have factor := (childFactor_polynomial p n).trans
    (Nat.mul_le_mul_left (1000000*(p.length+1)) (Nat.pow_le_pow_left (by omega : n+5≤N+5) 5))
  have firstFactor : assignedFactor p (n+3)≤childFactor p n := by unfold childFactor; omega
  have padding : 3*N+1≤(N+5)^5 := by ring_nf; omega
  have firstBound : ta≤1000000*(p.length+1)*(N+5)^10 := by
    have h := hA.trans (Nat.mul_le_mul (firstFactor.trans factor) (by omega : s.length+1≤(N+5)^5))
    calc
      ta≤(1000000*(p.length+1)*(N+5)^5)*(N+5)^5 := h
      _=1000000*(p.length+1)*(N+5)^10 := by ring
  have assignedLength := assigned_length s v c
  have sourceCost := child_count_base19 G (assigned s v c) z d hn (assignedLength.trans hs) he
  have poly := source_propagation_polynomial N
  have small : 18*N+2≤1000*(N+5)^5 := by ring_nf; omega
  have childCost : (childC G (assigned s v c) z d).2≤2000*(N+5)^5 := by nlinarith
  have secondBound : tc≤2000000000*(p.length+1)*(N+5)^10 := by
    have h := hC.trans (Nat.mul_le_mul factor childCost)
    calc
      tc≤(1000000*(p.length+1)*(N+5)^5)*(2000*(N+5)^5) := h
      _=2000000000*(p.length+1)*(N+5)^10 := by ring
  let env0 := [edgesVal G,stateVal s,.nat v.val,.nat z.val,.nat c.val,.nat d.val,.nat n]
  let env1 := stateVal (assigned s v c)::env0
  have firstCall : Eval p env0 (.call 16 [.pair (.var 2) (.var 4),.var 1]) (stateVal (assigned s v c)) (14+ta+p.length+1) :=
    Eval.call (Evals.cons (Eval.pair (Eval.var rfl) (Eval.var rfl))
      (Evals.cons (Eval.var rfl) (Evals.nil env0))) rfl ha
  have secondCall : Eval p env1 (.call 17 [.var 1,.var 0,.pair (.var 4) (.var 6),.var 7])
      (stateVal (childC G (assigned s v c) z d).1) (29+tc+p.length+1) :=
    Eval.call (Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl)
      (Evals.cons (Eval.pair (Eval.var rfl) (Eval.var rfl)) (Evals.cons (Eval.var rfl) (Evals.nil env1))))) rfl hc
  refine ⟨(14+ta+p.length+1)+(29+tc+p.length+1)+1,?_,?_⟩
  · simpa only [twoPinBody19,childC_value,child,twoChild] using Eval.letE firstCall secondCall
  · have scale : 1≤(N+5)^10 := by
      have positive : 0<(N+5)^10 := by positivity
      omega
    change (14+ta+p.length+1)+(29+tc+p.length+1)+1≤1000000000000*(p.length+30)*(N+5)^10
    nlinarith

end SmallDiameterColoring.D3C65.Ordinary19
