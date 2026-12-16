import SmallDiameterColoring.B2Children15
import SmallDiameterColoring.ExtendedCatalog14

namespace SmallDiameterColoring.SIM14.Propagation

def b1BranchBody15 : Expr := .letE (.call 18 [.var 0,.var 1,.var 2,.var 3]) (.call 41 [.var 0])

-- This is a code-table extension in the shared architecture, not a new model.
def ruleEntries15 : Program :=
  [(20,ternaryBody15),(21,degreeScanBody15),(22,degreeBody15),(23,findB1ScanBody15),(24,findB1Body15),
   (25,binaryBody15),(26,pathBody15),(27,pathFindBody15),(28,pathSearchBody15),(29,destBody15),(30,witnessBody15),
   (31,destCountScanBody15),(32,destCountBody15),(33,hitsScanBody15),(34,hitsBody15),(35,bestColorBody15),
   (36,findB2ScanBody15),(37,findB2Body15),(38,excludedBody15),(39,shortChildBody15),(40,b2ChildrenBody15),
   (41,b1StatesBody15),(42,b1BranchBody15)]
def rulesProgram15 : Program := Catalog.extendedProgram++ruleEntries15

theorem rules_code15 : B2ChildCode15 rulesProgram15 := by constructor <;> rfl

theorem rules_findB1_execution15 {n : Nat} (g : Exec.EGraph n) (s : Exec.State n)
    (hs : s.length≤3*n) (he : g.edges.length≤n*n) (d : Nat) :
    BoundedRun rulesProgram15 [edgesVal g,stateVal s,.nat d,.nat n] findB1Body15
      (vertexOptionVal15 (Exec.findB1C g s d).1)
      (100000000*(rulesProgram15.length+1)*(n+d.size+5)^8*(Exec.findB1C g s d).2) := by
  obtain ⟨t,ht,hT⟩ := findB1_source_execution15 rulesProgram15 rfl rfl rfl rfl rfl rfl rfl rfl g s hs he d
  have hp : 1≤(Exec.findB1C g s d).2 := by simp only [Exec.findB1C]; omega
  have hm := Nat.mul_le_mul_left (100000000*(rulesProgram15.length+1)*(n+d.size+5)^8) hp
  exact ⟨t,ht,(hT.trans (findB1Time_polynomial15 rulesProgram15 n d)).trans (by simpa only [Nat.mul_one] using hm)⟩

theorem rules_findB2_execution15 {n : Nat} (g : Exec.EGraph n) (s : Exec.State n)
    (hs : s.length≤3*n) (he : g.edges.length≤n*n) (e : Nat) :
    BoundedRun rulesProgram15 [edgesVal g,stateVal s,.nat e,.nat n] findB2Body15
      (vertexOptionVal15 (Exec.findB2C g s e).1)
      (1000000000000*(rulesProgram15.length+1)*(n+5)^12*(e.size+5)^4*(Exec.findB2C g s e).2) := by
  obtain ⟨t,ht,hT⟩ := findB2_source_execution15 rulesProgram15 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    g s hs he e
  have hp : 1≤(Exec.findB2C g s e).2 := by simp only [Exec.findB2C]; omega
  have hm := Nat.mul_le_mul_left (1000000000000*(rulesProgram15.length+1)*(n+5)^12*(e.size+5)^4) hp
  exact ⟨t,ht,(hT.trans (findB2Time_polynomial15 rulesProgram15 n e)).trans (by simpa only [Nat.mul_one] using hm)⟩

theorem b1Branch_source_execution15 {n : Nat} (p : Program)
    (h0 : lookup p 0=some memPairBody) (h1 : lookup p 1=some eligibleBody)
    (h2 : lookup p 2=some findBody) (h3 : lookup p 3=some eraseBody)
    (h4 : lookup p 4=some movesBody) (h5 : lookup p 5=some saturateBody)
    (h7 : lookup p 7=some moveTargetsBody) (h8 : lookup p 8=some moveColorsBody)
    (h9 : lookup p 9=some moveOriginsBody) (h10 : lookup p 10=some emptyAtBody)
    (h11 : lookup p 11=some emptyScanBody) (h12 : lookup p 12=some rejectBody)
    (h16 : lookup p 16=some assignedBody) (h17 : lookup p 17=some childBody)
    (h18 : lookup p 18=some b1ChildrenBody) (h19 : lookup p 19=some b1TrialsBody)
    (h41 : lookup p 41=some b1StatesBody15)
    (h100 : lookup p 100=some Arithmetic.appendBody) (h101 : lookup p 101=some Arithmetic.rangeBody)
    (g : Exec.EGraph n) (s : Exec.State n) (hs : s.length≤3*n) (he : g.edges.length≤n*n) (u : Fin n) :
    BoundedRun p [edgesVal g,stateVal s,.nat u.val,.nat n] b1BranchBody15
      (statesVal15 ((Exec.b1ChildrenC g s u).1.map Prod.snd))
      (1000000000000*(p.length+1)*(n+5)^10+4*(p.length+30)+3*p.length+100) := by
  obtain ⟨t,ht,hT⟩ := b1Children_operational_polynomial p h0 h1 h2 h3 h4 h5 h7 h8 h9 h10 h11 h12
    h16 h17 h19 h100 h101 g s u hs he
  obtain ⟨tm,hm,hM⟩ := b1States_execution15 p h41 (Exec.b1ChildrenC g s u).1
  have hlen : (Exec.b1ChildrenC g s u).1.length≤3 := by
    rw [Exec.b1ChildrenC_value]
    unfold Exec.b1Children
    exact (List.length_filterMap_le _ _).trans (by simp)
  let env0 := [edgesVal g,stateVal s,.nat u.val,.nat n]
  let envB := branchesVal (Exec.b1ChildrenC g s u).1::env0
  have hb : Eval p env0 (.call 18 [.var 0,.var 1,.var 2,.var 3])
      (branchesVal (Exec.b1ChildrenC g s u).1) (15+t+p.length+1) :=
    Eval.call (Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl)
      (Evals.cons (Eval.var rfl) (Evals.nil env0))))) h18 ht
  have hsCall : Eval p envB (.call 41 [.var 0]) (statesVal15 ((Exec.b1ChildrenC g s u).1.map Prod.snd))
      (3+tm+p.length+1) := Eval.call (Evals.cons (Eval.var rfl) (Evals.nil envB)) h41 hm
  refine ⟨_,Eval.letE hb hsCall,?_⟩
  have hMap := hM.trans (Nat.mul_le_mul_left (p.length+30) (show (Exec.b1ChildrenC g s u).1.length+1≤4 by omega))
  omega

theorem rules_b1Branch_execution15 {n : Nat} (g : Exec.EGraph n) (s : Exec.State n)
    (hs : s.length≤3*n) (he : g.edges.length≤n*n) (u : Fin n) :
    BoundedRun rulesProgram15 [edgesVal g,stateVal s,.nat u.val,.nat n] b1BranchBody15
      (statesVal15 ((Exec.b1ChildrenC g s u).1.map Prod.snd))
      (1000000000000*(rulesProgram15.length+1)*(n+5)^10+4*(rulesProgram15.length+30)+3*rulesProgram15.length+100) :=
  b1Branch_source_execution15 rulesProgram15 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl g s hs he u

theorem rules_b2Children_execution15 {n : Nat} (g : Exec.EGraph n) (s : Exec.State n)
    (hs : s.length≤3*n) (he : g.edges.length≤n*n) (u : Fin n) :
    BoundedRun rulesProgram15 [edgesVal g,stateVal s,.nat u.val,.nat n] b2ChildrenBody15
      (statesVal15 (Exec.b2ChildrenC g s u).1)
      (100000000000000*(rulesProgram15.length+1)*(n+5)^12*(Exec.b2ChildrenC g s u).2) :=
  b2Children_counter_overhead15 rulesProgram15 rules_code15 g s hs he u

-- Actual operational realization of the same fixed code, not just a return
-- value equality. The initial representation cost remains an interface task.
theorem rules_b2_pointer_execution15 {n : Nat} (g : Exec.EGraph n) (s : Exec.State n)
    (hs : s.length≤3*n) (he : g.edges.length≤n*n) (u : Fin n)
    (h : CommonMemory14.Heap) (root : Nat)
    (hr : CommonMemory14.EnvRoot h [edgesVal g,stateVal s,.nat u.val,.nat n] root) :
    ∃ t h' out charge,
      Eval rulesProgram15 [edgesVal g,stateVal s,.nat u.val,.nat n] b2ChildrenBody15
        (statesVal15 (Exec.b2ChildrenC g s u).1) t ∧
      t≤100000000000000*(rulesProgram15.length+1)*(n+5)^12*(Exec.b2ChildrenC g s u).2 ∧
      HeapControl14.Runs rulesProgram15 (Code.codeWidth rulesProgram15 b2ChildrenBody15) charge
        ⟨h,.eval root b2ChildrenBody15,[]⟩ ⟨h',.ret out,[]⟩ ∧
      HeapControl14.DataRuns rulesProgram15 ⟨h,.eval root b2ChildrenBody15,[]⟩ ⟨h',.ret out,[]⟩ ∧
      CommonMemory14.Represents h' out (statesVal15 (Exec.b2ChildrenC g s u).1) ∧
      charge≤HeapControl14.machineCoefficient14*(CommonMemory14.bits h+t+Code.codeWidth rulesProgram15 b2ChildrenBody15+20)^30 := by
  obtain ⟨t,ht,hT⟩ := rules_b2Children_execution15 g s hs he u
  obtain ⟨h',out,charge,run,data,halt,hout,live,hlen,haddr,hbits,hcost⟩ := HeapControl14.eval_pointer_execution ht h root hr
  exact ⟨t,h',out,charge,ht,hT,run,data,hout,hcost⟩

end SmallDiameterColoring.SIM14.Propagation
