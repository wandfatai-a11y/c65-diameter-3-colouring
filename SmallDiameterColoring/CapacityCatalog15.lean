import SmallDiameterColoring.CapacityFinal15
import SmallDiameterColoring.RulesCatalog15

namespace SmallDiameterColoring.SIM14.Capacity15

open Propagation Family15

def capacityProgram15 : Program := rulesProgram15++[(270,routeBody),(271,routeScanBody),(272,incidenceBody)]++capacityEntries15

theorem capacity_program_code15 : ReversalCode15 capacityProgram15 := by
  refine {toAssignmentCode15 := ?_,h309 := rfl,h310 := rfl,h311 := rfl}
  refine {toIncidenceCode15 := ?_,h300 := rfl,h301 := rfl,h302 := rfl,h303 := rfl,h304 := rfl,h305 := rfl,h306 := rfl,h307 := rfl,h308 := rfl}
  constructor <;> rfl

theorem capacity_assignment_execution15 {n : Nat} (g : Exec.EGraph n) (s : Exec.State n)
    (hs : s.length≤3*n) (he : g.edges.length≤n*n) (r w : Fin n) (d : Nat) :
    BoundedRun capacityProgram15 [edgesVal g,stateVal s,.nat r.val,.nat w.val,.nat d,.nat n] assignmentBody15
      (capPairsVal15 (Exec.capacityAssignmentC g s r w d).1)
      (100000000000000*(capacityProgram15.length+1)*(n+5)^14*(d.size+5)^4*(Exec.capacityAssignmentC g s r w d).2) := by
  obtain ⟨t,ht,hT⟩ := assignment_source_execution15 capacityProgram15 capacity_program_code15.toAssignmentCode15 g s hs he r w d
  exact ⟨t,ht,hT.trans (Nat.mul_le_mul_right _ (assignmentFactor_polynomial15 capacityProgram15 n d))⟩

theorem capacity_reversal_execution15 {n : Nat} (g : Exec.EGraph n) (s : Exec.State n)
    (hs : s.length≤3*n) (he : g.edges.length≤n*n) (r w : Fin n) (d : Nat) :
    BoundedRun capacityProgram15 [edgesVal g,stateVal s,.nat r.val,.nat w.val,.nat d,.nat n] reversalBody15
      (natsVal ((Sampling.reversalSeedsC g s r w d).1.map Fin.val))
      (100000000000000000*(capacityProgram15.length+1)*(n+5)^16*(d.size+5)^4*(Sampling.reversalSeedsC g s r w d).2) := by
  obtain ⟨t,ht,hT⟩ := reversal_source_execution15 capacityProgram15 capacity_program_code15 g s hs he r w d
  exact ⟨t,ht,hT.trans (Nat.mul_le_mul_right _ (reversalFactor_polynomial15 capacityProgram15 n d))⟩

theorem capacity_reversal_pointer15 {n : Nat} (g : Exec.EGraph n) (s : Exec.State n)
    (hs : s.length≤3*n) (he : g.edges.length≤n*n) (r w : Fin n) (d : Nat)
    (h : CommonMemory14.Heap) (root : Nat)
    (hr : CommonMemory14.EnvRoot h [edgesVal g,stateVal s,.nat r.val,.nat w.val,.nat d,.nat n] root) :
    ∃ t h' out charge,
      Eval capacityProgram15 [edgesVal g,stateVal s,.nat r.val,.nat w.val,.nat d,.nat n] reversalBody15
        (natsVal ((Sampling.reversalSeedsC g s r w d).1.map Fin.val)) t ∧
      t≤100000000000000000*(capacityProgram15.length+1)*(n+5)^16*(d.size+5)^4*(Sampling.reversalSeedsC g s r w d).2 ∧
      HeapControl14.Runs capacityProgram15 (Code.codeWidth capacityProgram15 reversalBody15) charge
        ⟨h,.eval root reversalBody15,[]⟩ ⟨h',.ret out,[]⟩ ∧
      HeapControl14.DataRuns capacityProgram15 ⟨h,.eval root reversalBody15,[]⟩ ⟨h',.ret out,[]⟩ ∧
      CommonMemory14.Represents h' out (natsVal ((Sampling.reversalSeedsC g s r w d).1.map Fin.val)) ∧
      charge≤HeapControl14.machineCoefficient14*(CommonMemory14.bits h+t+Code.codeWidth capacityProgram15 reversalBody15+20)^30 := by
  obtain ⟨t,ht,hT⟩ := capacity_reversal_execution15 g s hs he r w d
  obtain ⟨h',out,charge,run,data,halt,hout,live,hlen,haddr,hbits,hcost⟩ := HeapControl14.eval_pointer_execution ht h root hr
  exact ⟨t,h',out,charge,ht,hT,run,data,hout,hcost⟩

end SmallDiameterColoring.SIM14.Capacity15
