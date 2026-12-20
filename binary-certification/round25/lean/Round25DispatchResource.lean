import Round25DispatchReadPair
import Round24CostMicro

namespace SmallDiameterColoring.SIM25.Dispatch
open CommonMemory14 SIM14.HeapControl14 SIM16.UnaryAddress SIM23 SIM24 SIM24.Control
open Round23.Memory

theorem projection_micro_bound (h : Heap) (p a b : Nat) (r : Reg)
    (invariant : heapBound h) (address : p ≤ h.length)
    (read : readData h p = some (.pair a b)) :
    ∃ (final : PortCfg 7 ProjectionPC) (steps : Nat), final.l = none ∧ final.stk 4 = heapCode h ∧
      final.stk 5 = inputAddress a ∧ final.stk 6 = inputAddress b ∧
      Counted (fun before after => microStep projectionMachine before = some after)
        steps (boundary projectionMachine (projectionStart h p r))
        (boundary projectionMachine final) ∧
      steps ≤ machineDepth projectionMachine * (6*h.length+5*(heapCode h).length+19) := by
  obtain ⟨final,run,stop,heapAt,left,right⟩ := heap_projection_run h p a b r read
  obtain ⟨aBound,bBound⟩ := readData_pair_bound invariant read
  obtain ⟨steps,cost,trace⟩ := bounded_micro_trace projectionMachine run
  exact ⟨final,steps,stop,heapAt,left,right,trace,
    cost.trans (Nat.mul_le_mul_left _ (by omega))⟩

#print axioms projection_micro_bound
end SmallDiameterColoring.SIM25.Dispatch
