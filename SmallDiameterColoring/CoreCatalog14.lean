import SmallDiameterColoring.PropagationProgram14
import SmallDiameterColoring.ParameterPrograms14
import SmallDiameterColoring.SATEvaluation14
import SmallDiameterColoring.ControlMachine14
import SmallDiameterColoring.HeapCost14

namespace SmallDiameterColoring.SIM14.Catalog

open Propagation

-- One finite code table. The entries are syntax, not source callbacks.
def coreProgram : Program :=
  [(0,memPairBody),(1,eligibleBody),(2,findBody),(3,eraseBody),(4,movesBody),(5,saturateBody),
   (7,moveTargetsBody),(8,moveColorsBody),(9,moveOriginsBody),
   (100,Arithmetic.appendBody),(101,Arithmetic.rangeBody),
   (104,Parameters.logBody),(105,Parameters.ellBody),
   (150,SAT.queryBody),(151,SAT.evalBody),(152,SAT.clauseBody),(153,SAT.satisfiesBody)]

theorem core_code_lookup :
    lookup coreProgram 0=some memPairBody ∧ lookup coreProgram 1=some eligibleBody ∧
    lookup coreProgram 2=some findBody ∧ lookup coreProgram 3=some eraseBody ∧
    lookup coreProgram 4=some movesBody ∧ lookup coreProgram 5=some saturateBody ∧
    lookup coreProgram 7=some moveTargetsBody ∧ lookup coreProgram 8=some moveColorsBody ∧
    lookup coreProgram 9=some moveOriginsBody ∧ lookup coreProgram 100=some Arithmetic.appendBody ∧
    lookup coreProgram 101=some Arithmetic.rangeBody ∧ lookup coreProgram 104=some Parameters.logBody ∧
    lookup coreProgram 105=some Parameters.ellBody ∧ lookup coreProgram 150=some SAT.queryBody ∧
    lookup coreProgram 151=some SAT.evalBody ∧ lookup coreProgram 152=some SAT.clauseBody ∧
    lookup coreProgram 153=some SAT.satisfiesBody :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem core_saturation_execution {n : Nat} (g : Exec.EGraph n) (s : Exec.State n)
    (hs : s.length≤3*n) (he : g.edges.length≤n*n) :
    ∃ ticks, Eval coreProgram [edgesVal g,stateVal s,.nat n] saturateBody
      (stateVal (Exec.saturate g s)) ticks ∧
      ticks≤100000000*(coreProgram.length+1)*(n+5)^10 ∧
      Exec.Saturated g (Exec.saturate g s) ∧
      (∀ f, Valid g.graph (Exec.sem (Exec.saturate g s)) f ↔ Valid g.graph (Exec.sem s) f) := by
  rcases core_code_lookup with ⟨h0,h1,h2,h3,h4,h5,h7,h8,h9,h100,h101,_,_,_,_,_,_⟩
  exact saturate_operational_polynomial coreProgram h0 h1 h2 h3 h4 h5 h7 h8 h9 h100 h101 g s hs he

theorem core_saturation_machine {n : Nat} (g : Exec.EGraph n) (s : Exec.State n)
    (hs : s.length≤3*n) (he : g.edges.length≤n*n) :
    ∃ charge, Runs coreProgram charge ⟨.eval [edgesVal g,stateVal s,.nat n] saturateBody,[]⟩
      ⟨.ret (stateVal (Exec.saturate g s)),[]⟩ ∧
      charge≤300000000*(coreProgram.length+1)*(n+5)^10 ∧
      (∀ {u : Nat} {middle : Config},
        Runs coreProgram u ⟨.eval [edgesVal g,stateVal s,.nat n] saturateBody,[]⟩ middle →
        middle.stack.length≤300000000*(coreProgram.length+1)*(n+5)^10) ∧
      Exec.Saturated g (Exec.saturate g s) ∧
      (∀ f, Valid g.graph (Exec.sem (Exec.saturate g s)) f ↔ Valid g.graph (Exec.sem s) f) := by
  obtain ⟨t,ht,hb,hsat,hvalid⟩ := core_saturation_execution g s hs he
  obtain ⟨charge,hr,hh,hcharge,hspace⟩ := closed_execution_space ht
  have hb3 : 3*t≤300000000*(coreProgram.length+1)*(n+5)^10 := by nlinarith
  refine ⟨charge,hr,hcharge.trans hb3,?_,hsat,hvalid⟩
  intro u middle hpref
  exact (hspace hpref).trans hb3

-- This combines TWO concrete operational realizations of the SAME code.
-- It does not assert a CEK-frame-to-physical-RAM simulation.
theorem core_saturation_heap {n : Nat} (g : Exec.EGraph n) (s : Exec.State n)
    (hs : s.length≤3*n) (he : g.edges.length≤n*n)
    (h : CommonMemory14.Heap) (root : Nat)
    (hr : CommonMemory14.EnvRoot h [edgesVal g,stateVal s,.nat n] root) :
    ∃ semanticTime finalHeap out heapTicks,
      Eval coreProgram [edgesVal g,stateVal s,.nat n] saturateBody
        (stateVal (Exec.saturate g s)) semanticTime ∧
      semanticTime≤100000000*(coreProgram.length+1)*(n+5)^10 ∧
      CommonMemory14.HeapEval coreProgram h root saturateBody finalHeap out heapTicks ∧
      CommonMemory14.Represents finalHeap out (stateVal (Exec.saturate g s)) ∧
      CommonMemory14.Growth h finalHeap semanticTime ∧
      heapTicks≤CommonMemory14.overhead (CommonMemory14.bits h+semanticTime)*semanticTime := by
  obtain ⟨t,ht,hb,hsat,hvalid⟩ := core_saturation_execution g s hs he
  let B := CommonMemory14.bits h+t
  have hw : CommonMemory14.WidthFits B h := by
    intro cell hc
    have hh := CommonMemory14.widthFits_of_bits h cell hc
    cases cell <;> simp only [CommonMemory14.WidthFits] at * <;> dsimp [B] <;> omega
  have hroom : h.length+t≤B := by
    have hh := CommonMemory14.length_le_bits h
    dsimp [B]
    omega
  obtain ⟨h',out,ticks,heval,hrep,hgrowth,hcost⟩ := CommonMemory14.eval_heap_bounded ht h root hr B hw hroom
  exact ⟨t,h',out,ticks,ht,hb,heval,hrep,hgrowth,hcost⟩

theorem core_sat_decision {n : Nat} (a : TwoSAT.AssignmentData n) (f : TwoSAT.Formula n) :
    ∃ ticks, Eval coreProgram [SAT.assignmentVal a,SAT.formulaVal f] (.call 153 [.var 0,.var 1])
      (boolVal (TwoSAT.satisfiesDataC a f).1) ticks ∧
      ticks≤(SAT.satisfiesFactor coreProgram n+coreProgram.length+10)*(TwoSAT.satisfiesDataC a f).2 := by
  rcases core_code_lookup with ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,hq,ha,hc,hs⟩
  exact SAT.satisfies_source_execution coreProgram hq ha hc hs a f

end SmallDiameterColoring.SIM14.Catalog
