import SmallDiameterColoring.SATSolverCost15
import SmallDiameterColoring.HeapMachineTheorem14

namespace SmallDiameterColoring.SIM14.SAT

def solverLimit15 (p : Program) (n : Nat) (f : TwoSAT.Formula n) : Nat :=
  100000000*(p.length+1)*(n+10)^8*((TwoSAT.solveFirstOrderC n f).2+1)^2

-- Same fixed entry code and same first-order machine as propagation. The
-- formula and variable count are represented heap data, not syntax literals.
theorem solver_pointer_execution15 (p : Program) (code : SolverCode15 p)
    (n : Nat) (f : TwoSAT.Formula n) (h : CommonMemory14.Heap) (root : Nat)
    (hr : CommonMemory14.EnvRoot h [formulaVal f,.nat n] root) :
    ∃ semanticTime finalHeap out charge,
      Eval p [formulaVal f,.nat n] solveBody15
        (assignmentOptionVal15 (TwoSAT.solveFirstOrderC n f).1) semanticTime ∧
      semanticTime≤solverLimit15 p n f ∧
      HeapControl14.Runs p (Code.codeWidth p solveBody15) charge
        ⟨h,.eval root solveBody15,[]⟩ ⟨finalHeap,.ret out,[]⟩ ∧
      HeapControl14.DataRuns p ⟨h,.eval root solveBody15,[]⟩ ⟨finalHeap,.ret out,[]⟩ ∧
      HeapControl14.dataStep p ⟨finalHeap,.ret out,[]⟩=none ∧
      CommonMemory14.Represents finalHeap out (assignmentOptionVal15 (TwoSAT.solveFirstOrderC n f).1) ∧
      (∀ q w, CommonMemory14.Represents h q w → CommonMemory14.Represents finalHeap q w) ∧
      finalHeap.length≤h.length+semanticTime ∧
      (CommonMemory14.heapWord finalHeap).length≤
        6*((CommonMemory14.bits h+semanticTime)*(2*(CommonMemory14.bits h+semanticTime)+3)+1) ∧
      charge≤HeapControl14.machineCoefficient14*
        (CommonMemory14.bits h+solverLimit15 p n f+Code.codeWidth p solveBody15+20)^30 := by
  obtain ⟨t,ht,hb⟩ := solve_source_execution15 p code n f
  obtain ⟨h',out,charge,run,data,halt,hout,live,hlen,haddr,hbits,hcost⟩ :=
    HeapControl14.eval_pointer_execution ht h root hr
  refine ⟨t,h',out,charge,ht,hb,run,data,halt,hout,live,hlen,hbits,?_⟩
  exact hcost.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by dsimp [solverLimit15]; omega) 30))

theorem closed_solver_pointer_execution15 (n : Nat) (f : TwoSAT.Formula n)
    (h : CommonMemory14.Heap) (root : Nat) (hr : CommonMemory14.EnvRoot h [formulaVal f,.nat n] root) :
    ∃ semanticTime finalHeap out charge,
      semanticTime≤solverLimit15 solverProgram15 n f ∧
      HeapControl14.Runs solverProgram15 (Code.codeWidth solverProgram15 solveBody15) charge
        ⟨h,.eval root solveBody15,[]⟩ ⟨finalHeap,.ret out,[]⟩ ∧
      HeapControl14.DataRuns solverProgram15 ⟨h,.eval root solveBody15,[]⟩ ⟨finalHeap,.ret out,[]⟩ ∧
      CommonMemory14.Represents finalHeap out (assignmentOptionVal15 (TwoSAT.solveFirstOrderC n f).1) ∧
      charge≤HeapControl14.machineCoefficient14*
        (CommonMemory14.bits h+solverLimit15 solverProgram15 n f+Code.codeWidth solverProgram15 solveBody15+20)^30 := by
  obtain ⟨t,h',out,charge,he,hb,hrun,hdata,hhalt,hout,hlive,hlen,hbits,hcost⟩ :=
    solver_pointer_execution15 solverProgram15 solver_program_code15 n f h root hr
  exact ⟨t,h',out,charge,hb,hrun,hdata,hout,hcost⟩

end SmallDiameterColoring.SIM14.SAT
