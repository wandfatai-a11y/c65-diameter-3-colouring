import SmallDiameterColoring.CoreCatalog14
import SmallDiameterColoring.BranchProgram14
import SmallDiameterColoring.SATPivot14
import SmallDiameterColoring.HeapMachineTheorem14

namespace SmallDiameterColoring.SIM14.Catalog

open Propagation

-- Preserve the previous table and append every completed component.
-- All entries are finite syntax. Runtime inputs occur only in the environment.
def extendedProgram : Program := coreProgram++[
  (10,emptyAtBody),
  (11,emptyScanBody),
  (12,rejectBody),
  (13,normalizeBody),
  (14,muScanBody),
  (15,muBody),
  (16,assignedBody),
  (17,childBody),
  (18,b1ChildrenBody),
  (19,b1TrialsBody),
  (154,SAT.atomsBody),
  (155,SAT.lowerBody),
  (156,SAT.splitBody),
  (157,SAT.positivesBody),
  (158,SAT.pivotBody)]

theorem extended_code_lookup :
    lookup extendedProgram 0=some memPairBody ∧
    lookup extendedProgram 1=some eligibleBody ∧
    lookup extendedProgram 2=some findBody ∧
    lookup extendedProgram 3=some eraseBody ∧
    lookup extendedProgram 4=some movesBody ∧
    lookup extendedProgram 5=some saturateBody ∧
    lookup extendedProgram 7=some moveTargetsBody ∧
    lookup extendedProgram 8=some moveColorsBody ∧
    lookup extendedProgram 9=some moveOriginsBody ∧
    lookup extendedProgram 100=some Arithmetic.appendBody ∧
    lookup extendedProgram 101=some Arithmetic.rangeBody ∧
    lookup extendedProgram 104=some Parameters.logBody ∧
    lookup extendedProgram 105=some Parameters.ellBody ∧
    lookup extendedProgram 150=some SAT.queryBody ∧
    lookup extendedProgram 151=some SAT.evalBody ∧
    lookup extendedProgram 152=some SAT.clauseBody ∧
    lookup extendedProgram 153=some SAT.satisfiesBody ∧
    lookup extendedProgram 10=some emptyAtBody ∧
    lookup extendedProgram 11=some emptyScanBody ∧
    lookup extendedProgram 12=some rejectBody ∧
    lookup extendedProgram 13=some normalizeBody ∧
    lookup extendedProgram 14=some muScanBody ∧
    lookup extendedProgram 15=some muBody ∧
    lookup extendedProgram 16=some assignedBody ∧
    lookup extendedProgram 17=some childBody ∧
    lookup extendedProgram 18=some b1ChildrenBody ∧
    lookup extendedProgram 19=some b1TrialsBody ∧
    lookup extendedProgram 154=some SAT.atomsBody ∧
    lookup extendedProgram 155=some SAT.lowerBody ∧
    lookup extendedProgram 156=some SAT.splitBody ∧
    lookup extendedProgram 157=some SAT.positivesBody ∧
    lookup extendedProgram 158=some SAT.pivotBody :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem extended_normalize_execution {n : Nat} (g : Exec.EGraph n) (s : Exec.State n)
    (hs : s.length≤3*n) (he : g.edges.length≤n*n) :
    ∃ ticks, Eval extendedProgram [edgesVal g,stateVal s,.nat n] normalizeBody
      (stateOptionVal (Exec.normalizeC g s).1) ticks ∧
      ticks≤1000000000*(extendedProgram.length+1)*(n+5)^10 :=
  normalize_operational_polynomial extendedProgram rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl g s hs he

theorem extended_mu_execution {n : Nat} (s : Exec.State n) (hs : s.length≤3*n) :
    ∃ ticks, Eval extendedProgram [stateVal s,.nat n] muBody (.nat (Exec.muC s).1) ticks ∧
      ticks≤1000000*(extendedProgram.length+1)*(n+5)^5 := by
  obtain ⟨t,ht,hb⟩ := mu_source_execution extendedProgram rfl rfl rfl rfl s hs
  exact ⟨t,ht,hb.trans (muTime_polynomial extendedProgram n)⟩

theorem extended_b1Children_execution {n : Nat} (g : Exec.EGraph n) (s : Exec.State n) (u : Fin n)
    (hs : s.length≤3*n) (he : g.edges.length≤n*n) :
    ∃ ticks, Eval extendedProgram [edgesVal g,stateVal s,.nat u.val,.nat n] b1ChildrenBody
      (branchesVal (Exec.b1ChildrenC g s u).1) ticks ∧
      ticks≤1000000000000*(extendedProgram.length+1)*(n+5)^10 :=
  b1Children_operational_polynomial extendedProgram rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl g s u hs he

theorem extended_pivot_execution {n : Nat} (f : TwoSAT.Formula (n+1)) (a : TwoSAT.AssignmentData n) :
    ∃ ticks, Eval extendedProgram [SAT.assignmentVal a,SAT.formulaVal f] SAT.pivotBody
      (boolVal (TwoSAT.pickPivotDataC f a).1) ticks ∧
      ticks≤SAT.pivotFactor extendedProgram n*(TwoSAT.pickPivotDataC f a).2 :=
  SAT.pivot_body_execution extendedProgram rfl rfl rfl rfl rfl rfl f a

theorem extended_saturation_execution {n : Nat} (g : Exec.EGraph n) (s : Exec.State n)
    (hs : s.length≤3*n) (he : g.edges.length≤n*n) :
    ∃ ticks, Eval extendedProgram [edgesVal g,stateVal s,.nat n] saturateBody
      (stateVal (Exec.saturate g s)) ticks ∧
      ticks≤100000000*(extendedProgram.length+1)*(n+5)^10 ∧
      Exec.Saturated g (Exec.saturate g s) ∧
      (∀ f, Valid g.graph (Exec.sem (Exec.saturate g s)) f ↔ Valid g.graph (Exec.sem s) f) :=
  saturate_operational_polynomial extendedProgram rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl g s hs he


-- Fixed program and fixed entry syntax: the graph and state are heap data.
-- Both charged Runs and observer-free DataRuns are the same execution.
theorem extended_saturation_pointer_machine {n : Nat} (g : Exec.EGraph n) (s : Exec.State n)
    (hs : s.length≤3*n) (he : g.edges.length≤n*n)
    (h : CommonMemory14.Heap) (root : Nat)
    (hr : CommonMemory14.EnvRoot h [edgesVal g,stateVal s,.nat n] root) :
    ∃ sourceTime finalHeap out charge,
      Eval extendedProgram [edgesVal g,stateVal s,.nat n] saturateBody
        (stateVal (Exec.saturate g s)) sourceTime ∧
      sourceTime≤100000000*(extendedProgram.length+1)*(n+5)^10 ∧
      HeapControl14.Runs extendedProgram (Code.codeWidth extendedProgram saturateBody)
        charge ⟨h,.eval root saturateBody,[]⟩ ⟨finalHeap,.ret out,[]⟩ ∧
      HeapControl14.DataRuns extendedProgram
        ⟨h,.eval root saturateBody,[]⟩ ⟨finalHeap,.ret out,[]⟩ ∧
      HeapControl14.dataStep extendedProgram ⟨finalHeap,.ret out,[]⟩=none ∧
      CommonMemory14.Represents finalHeap out (stateVal (Exec.saturate g s)) ∧
      (∀ q w, CommonMemory14.Represents h q w → CommonMemory14.Represents finalHeap q w) ∧
      finalHeap.length≤h.length+sourceTime ∧ out.size≤(h.length+sourceTime).size ∧
      (CommonMemory14.heapWord finalHeap).length≤
        6*((CommonMemory14.bits h+sourceTime)*(2*(CommonMemory14.bits h+sourceTime)+3)+1) ∧
      charge≤HeapControl14.machineCoefficient14*
        (CommonMemory14.bits h+sourceTime+Code.codeWidth extendedProgram saturateBody+20)^30 ∧
      charge≤HeapControl14.machineCoefficient14*
        (CommonMemory14.bits h+100000000*(extendedProgram.length+1)*(n+5)^10+
          Code.codeWidth extendedProgram saturateBody+20)^30 ∧
      Exec.Saturated g (Exec.saturate g s) ∧
      (∀ f, Valid g.graph (Exec.sem (Exec.saturate g s)) f ↔ Valid g.graph (Exec.sem s) f) := by
  obtain ⟨t,ht,hb,hsat,hvalid⟩ := extended_saturation_execution g s hs he
  obtain ⟨h',out,charge,run,data,halt,hout,live,hlen,haddr,hbits,hcost⟩ :=
    HeapControl14.eval_pointer_execution ht h root hr
  refine ⟨t,h',out,charge,ht,hb,run,data,halt,hout,live,hlen,haddr,hbits,hcost,?_,hsat,hvalid⟩
  exact hcost.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 30))

end SmallDiameterColoring.SIM14.Catalog
