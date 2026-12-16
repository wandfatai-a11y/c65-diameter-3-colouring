import SmallDiameterColoring.C65OrdinaryPropagation19
import SmallDiameterColoring.RulesCatalog15

namespace SmallDiameterColoring.D3C65.Ordinary19
open Exec SIM14 SIM14.Propagation
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

theorem child_count_base19 {n N : Nat} (G : EGraph n) (s : State n) (u : Fin n) (c : Color)
    (hn : n≤N) (hs : s.length≤3*N) (he : G.edges.length≤N*N) :
    (childC G s u c).2≤6*s.length+polynomial N+2 := by
  have ha := Costed.filterM_bound (fun p : Fin n×Color => (decide (p.1=u → p.2=c),2)) s 2 (by intro p hp; rfl)
  have hl : (Costed.filterM (fun p : Fin n×Color => (decide (p.1=u → p.2=c),2)) s).1.length≤3*N := by
    rw [Costed.filterM_value]
    exact (List.length_filter_le _ _).trans hs
  have ht := (saturateC_bound G _).trans (propagation_budget_embedding19 hn _ _ hl he)
  simp only [childC]
  try dsimp only at ha hl ht ⊢
  nlinarith

theorem short_child_count_base19 {n N : Nat} (G : EGraph n) (s : State n) (u : Fin n) (c : Color)
    (hn : n≤N) (hs : s.length≤3*N) (he : G.edges.length≤N*N) :
    (shortChildC G s u c).2≤6*s.length+polynomial N+2 := by
  have ha := Costed.filterM_bound (fun p : Fin n×Color => (decide (p.1=u → p.2≠c),2)) s 2 (by intro p hp; rfl)
  have hl : (Costed.filterM (fun p : Fin n×Color => (decide (p.1=u → p.2≠c),2)) s).1.length≤3*N := by
    rw [Costed.filterM_value]
    exact (List.length_filter_le _ _).trans hs
  have ht := (saturateC_bound G _).trans (propagation_budget_embedding19 hn _ _ hl he)
  simp only [shortChildC]
  try dsimp only at ha hl ht ⊢
  nlinarith

theorem b1_count_base19 {n N : Nat} (G : EGraph n) (s : State n) (u : Fin n)
    (hn : n≤N) (hs : s.length≤3*N) (he : G.edges.length≤N*N) :
    (b1ChildrenC G s u).2≤b1Budget N := by
  have h := Costed.filterMapM_bound (fun c =>
    let m := memC (u,c) s
    if m.1 then
      let t := childC G s u c
      let e := rejectC t.1
      (if e.1 then none else some (c,t.1),m.2+t.2+e.2+3)
    else (none,m.2+1)) (ofFnC (fun c : Color => c)).1
    (21*N+polynomial N+N*(9*N+14)+N+9) (by
      intro c hc
      have hm := memC_bound (u,c) s
      have ht := child_count_base19 G s u c hn hs he
      have hl : (childC G s u c).1.length≤3*N := by
        rw [childC_value]
        exact (Solver18.child_length18 G s u c).trans hs
      have hr := (rejectC_spec (childC G s u c).1).2
      have hp := Nat.mul_le_mul hn (show 3*(childC G s u c).1.length+14≤9*N+14 by omega)
      dsimp only
      split <;> omega)
  simp only [(ofFnC_spec _).1,List.length_ofFn] at h
  simp only [b1ChildrenC,(ofFnC_spec _).1,(ofFnC_spec _).2,b1Budget]
  try dsimp only at *
  nlinarith

theorem b1_count19 {n N : Nat} (G : EGraph n) (s : State n) (u : Fin n)
    (hn : n≤N) (hs : s.length≤3*N) (he : G.edges.length≤N*N) :
    (b1ChildrenC G s u).2≤10000*(N+5)^5 :=
  (b1_count_base19 G s u hn hs he).trans (source_b1Budget_polynomial N)

-- The same finite rule catalog implements enumeration, propagation, rejection,
-- projection and allocation of the exact B1 state list used by Solver18.
def b1MachineConstant19 : Nat := 2000000000000*(rulesProgram15.length+30)

theorem b1_states_eval19 {n N : Nat} (G : EGraph n) (s : State n) (u : Fin n)
    (hn : n≤N) (hs : s.length≤3*N) (he : G.edges.length≤N*N) :
    ∃ticks, Eval rulesProgram15 [edgesVal G,stateVal s,.nat u.val,.nat n] b1BranchBody15
      (statesVal15 (Preliminary18.straightChildren18 G s (.b1 u))) ticks ∧
      ticks≤b1MachineConstant19*(N+5)^10 := by
  let p := rulesProgram15
  obtain ⟨t,ht,hT⟩ := b1Children_source_execution p rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl G s u
  have factor := (b1Factor_polynomial p n).trans
    (Nat.mul_le_mul_left (100000000*(p.length+1)) (Nat.pow_le_pow_left (by omega : n+5≤N+5) 5))
  have count := b1_count19 G s u hn hs he
  have total : t≤1000000000000*(p.length+1)*(N+5)^10 := by
    have h := hT.trans (Nat.mul_le_mul factor count)
    calc
      t≤(100000000*(p.length+1)*(N+5)^5)*(10000*(N+5)^5) := h
      _=1000000000000*(p.length+1)*(N+5)^10 := by ring
  obtain ⟨tm,hm,hM⟩ := b1States_execution15 p rfl (b1ChildrenC G s u).1
  have length : (b1ChildrenC G s u).1.length≤3 := by
    rw [b1ChildrenC_value]
    unfold b1Children
    exact (List.length_filterMap_le _ _).trans (by simp)
  have project : tm≤4*(p.length+30) := by nlinarith
  let env0 := [edgesVal G,stateVal s,.nat u.val,.nat n]
  let envB := branchesVal (b1ChildrenC G s u).1::env0
  have hb : Eval p env0 (.call 18 [.var 0,.var 1,.var 2,.var 3])
      (branchesVal (b1ChildrenC G s u).1) (15+t+p.length+1) :=
    Eval.call (Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl)
      (Evals.cons (Eval.var rfl) (Evals.nil env0))))) rfl ht
  have hpCall : Eval p envB (.call 41 [.var 0]) (statesVal15 ((b1ChildrenC G s u).1.map Prod.snd))
      (3+tm+p.length+1) := Eval.call (Evals.cons (Eval.var rfl) (Evals.nil envB)) rfl hm
  refine ⟨(15+t+p.length+1)+(3+tm+p.length+1)+1,?_,?_⟩
  · simpa only [b1BranchBody15,b1ChildrenC_value,Preliminary18.straightChildren18] using Eval.letE hb hpCall
  · have scale : 1≤(N+5)^10 := by
      have positive : 0<(N+5)^10 := by positivity
      omega
    change (15+t+p.length+1)+(3+tm+p.length+1)+1≤2000000000000*(p.length+30)*(N+5)^10
    nlinarith

theorem reachable_b1_eval19 {initial : Solver18.Problem18} (hp : Solver18.Admissible18 initial)
    {fuel : Nat} {p : Solver18.Problem18} (reachable : Solver18.Reachable18 initial fuel p)
    (u : Fin p.vertices) :
    ∃ticks, Eval rulesProgram15 [edgesVal p.graph,stateVal p.state,.nat u.val,.nat p.vertices] b1BranchBody15
      (statesVal15 (Preliminary18.straightChildren18 p.graph p.state (.b1 u))) ticks ∧
      ticks≤b1MachineConstant19*(Solver18.inputSize18 initial+5)^10 := by
  have bounds := Solver18.reachable_input_size_bounds18 hp reachable
  exact b1_states_eval19 p.graph p.state u bounds.1 bounds.2.1 bounds.2.2

end SmallDiameterColoring.D3C65.Ordinary19
