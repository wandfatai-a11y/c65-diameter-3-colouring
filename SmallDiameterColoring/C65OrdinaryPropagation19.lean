import SmallDiameterColoring.C65Representation18
import SmallDiameterColoring.ExtendedCatalog14

namespace SmallDiameterColoring.D3C65.Ordinary19
open Exec SIM14 SIM14.Propagation SIM14.Catalog

-- This is the existing executable deletion loop, rather than a unit-cost call.
def propagateC19 {n : Nat} (G : EGraph n) (s : State n) : State n × Nat := saturateC G s

theorem propagate_value19 {n : Nat} (G : EGraph n) (s : State n) :
    (propagateC19 G s).1=saturate G s := saturateC_result G s

theorem propagation_budget_embedding19 {n N : Nat} (hn : n≤N) (L e : Nat)
    (hL : L≤3*N) (he : e≤N*N) :
    (L+1)*roundBudget n L e≤polynomial N := by
  have old := roundBudget_mono n (3*N) L (N*N) e hL he
  have vertices : roundBudget n (3*N) (N*N)≤roundBudget N (3*N) (N*N) := by
    unfold roundBudget generation
    gcongr
  exact Nat.mul_le_mul (by omega) (old.trans vertices)

theorem propagate_count19 {n N : Nat} (G : EGraph n) (s : State n)
    (hn : n≤N) (hs : s.length≤3*N) (he : G.edges.length≤N*N) :
    (propagateC19 G s).2≤1000*(N+5)^5 :=
  ((saturateC_bound G s).trans (propagation_budget_embedding19 hn _ _ hs he)).trans
    (source_propagation_polynomial N)

-- The program is a fixed finite catalog. Its size is not an input parameter.
def propagationMachineConstant19 : Nat := 100000000*(extendedProgram.length+1)

theorem propagate_eval19 {n N : Nat} (G : EGraph n) (s : State n)
    (hn : n≤N) (hs : s.length≤3*N) (he : G.edges.length≤N*N) :
    ∃ticks, Eval extendedProgram [edgesVal G,stateVal s,.nat n] saturateBody
      (stateVal (saturate G s)) ticks ∧ ticks≤propagationMachineConstant19*(N+5)^10 := by
  obtain ⟨ticks,run,bound⟩ := saturate_source_execution extendedProgram
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl G s
  refine ⟨ticks,by simpa only [saturateC_result] using run,?_⟩
  have factor := (saturateFactor_polynomial extendedProgram n).trans
    (Nat.mul_le_mul_left (100000*(extendedProgram.length+1))
      (Nat.pow_le_pow_left (by omega : n+5≤N+5) 5))
  have count := propagate_count19 G s hn hs he
  have total := bound.trans (Nat.mul_le_mul factor count)
  calc
    ticks≤(100000*(extendedProgram.length+1)*(N+5)^5)*(1000*(N+5)^5) := total
    _=propagationMachineConstant19*(N+5)^10 := by unfold propagationMachineConstant19; ring

theorem reachable_propagate_eval19 {initial : Solver18.Problem18} (hp : Solver18.Admissible18 initial)
    {fuel : Nat} {p : Solver18.Problem18} (reachable : Solver18.Reachable18 initial fuel p) :
    ∃ticks, Eval extendedProgram [edgesVal p.graph,stateVal p.state,.nat p.vertices] saturateBody
      (stateVal (saturate p.graph p.state)) ticks ∧
      ticks≤propagationMachineConstant19*(Solver18.inputSize18 initial+5)^10 := by
  have bounds := Solver18.reachable_input_size_bounds18 hp reachable
  exact propagate_eval19 p.graph p.state bounds.1 bounds.2.1 bounds.2.2

-- Initial propagation is also charged, even when raw lists contain duplicates.
theorem initial_propagate_eval19 (p : Solver18.Problem18) :
    ∃ticks, Eval extendedProgram [edgesVal p.graph,stateVal p.state,.nat p.vertices] saturateBody
      (stateVal (saturate p.graph p.state)) ticks ∧
      ticks≤propagationMachineConstant19*(Solver18.inputSize18 p+5)^10 := by
  apply propagate_eval19 p.graph p.state
  · unfold Solver18.inputSize18; omega
  · unfold Solver18.inputSize18; omega
  · have bound : p.graph.edges.length≤Solver18.inputSize18 p := by unfold Solver18.inputSize18; omega
    have positive := Solver18.input_size_positive18 p
    nlinarith

end SmallDiameterColoring.D3C65.Ordinary19
