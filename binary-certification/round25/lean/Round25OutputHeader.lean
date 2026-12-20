import Round25DispatchReadPair
import Round24CostApplications
import Round24Emit
import Round24CostMicro

namespace SmallDiameterColoring.SIM25.Output

open SIM24.Control SIM25.Dispatch
open SIM14 CommonMemory14 HeapControl14 SIM16.BinaryInput
open Round23.Memory (heapCode)

inductive OutputPC
  | project (p : ProjectionPC)
  | header
  deriving DecidableEq, Fintype

def projectionPorts : Fin 7 ↪ Fin 8 where
  toFun i := ⟨i.val, by omega⟩
  inj' := fun _ _ h => Fin.ext (congrArg (fun i : Fin 8 => i.val) h)

/-- Bank seven receives the first bit of the public answer. For an expanded
    optional answer, a null left reference denotes rejection. -/
def outputProgram : OutputPC → PortStmt 8 OutputPC
  | .project p => portStmt projectionPorts OutputPC.project .header (projectionProgram p)
  | .header => .peek 5 (fun _ b => b)
      (.push 7 (fun b => b == some false) .halt)

def outputBanks (h address : List Bool) : Fin 8 → List Bool :=
  fun i => if i=0 then h else if i=1 then address else []

def outputStart (h : Heap) (ptr : Nat) : PortCfg 8 OutputPC :=
  ⟨some (.project (.read .reverseAddr)), none, outputBanks (heapCode h) (inputAddress ptr)⟩

def outputStep := Turing.TM2.step outputProgram

def outputMachine : Turing.FinTM2 where
  K := Fin 8
  k₀ := 0
  k₁ := 7
  Γ := fun _ => Bool
  Λ := OutputPC
  main := .project (.read .reverseAddr)
  σ := Reg
  initialState := none
  m := outputProgram

private theorem address_head (a : Nat) :
    ((inputAddress a).head? == some false) = decide (a≠0) := by
  cases a <;> rfl

theorem pair_header_run (h : Heap) (ptr a b : Nat)
    (hasPair : readData h ptr = some (.pair a b)) :
    ∃ z, Nonempty (Turing.EvalsToInTime outputStep (outputStart h ptr) (some z)
        (2*ptr+5*(heapCode h).length+2*a+2*b+20)) ∧
      outputStep z = none ∧ z.stk 4 = heapCode h ∧
      z.stk 5 = inputAddress a ∧ z.stk 6 = inputAddress b ∧
      z.stk 7 = [decide (a≠0)] := by
  obtain ⟨split,⟨project⟩,stop,kept,left,right⟩ :=
    heap_projection_run h ptr a b none hasPair
  have aligned : PortsRel projectionPorts OutputPC.project .header
      (projectionStart h ptr none) (outputStart h ptr) := by
    refine ⟨rfl,rfl,?_⟩
    funext i
    fin_cases i <;> rfl
  obtain ⟨mid,⟨run⟩,rep,scratch⟩ :=
    port_run projectionPorts OutputPC.project .header projectionProgram outputProgram
      (fun _ => rfl) aligned project
  have label : mid.l = some .header := by simpa [stop] using rep.1
  have leftMid : mid.stk 5 = inputAddress a := (congrFun rep.2.2 5).trans left
  have rightMid : mid.stk 6 = inputAddress b := (congrFun rep.2.2 6).trans right
  have heapMid : mid.stk 4 = heapCode h := (congrFun rep.2.2 4).trans kept
  have emptyMid : mid.stk 7 = [] := scratch 7 (by intro i; fin_cases i <;> decide)
  let z : PortCfg 8 OutputPC :=
    ⟨none, (inputAddress a).head?, Function.update mid.stk 7 [decide (a≠0)]⟩
  have last : Turing.EvalsToInTime outputStep mid (some z) 1 := by
    refine ⟨⟨1,?_⟩,le_rfl⟩
    change outputStep mid = some z
    rcases mid with ⟨pc,reg,banks⟩
    cases label
    change banks 5 = inputAddress a at leftMid
    change banks 7 = [] at emptyMid
    simp [outputStep,Turing.TM2.step,outputProgram,Turing.TM2.stepAux,leftMid,emptyMid,z,address_head]
  have whole := Turing.EvalsToInTime.trans outputStep _ _ _ _ _ run last
  refine ⟨z,⟨?_⟩,rfl,?_,?_,?_,?_⟩
  · convert whole using 1; omega
  · simp [z,heapMid]
  · simp [z,leftMid]
  · simp [z,rightMid]
  · simp [z]
open D3C65.OrdinaryControl20 (answerVal20)
open D3C65.Gain.Control21 (answerVal21)


theorem ordinary_output_header {n : Nat} (h : Heap) (ptr : Nat)
    (answer : Option (Coloring n))
    (rep : Represents h ptr (binaryTree (answerVal20 answer))) :
    ∃ z, Nonempty (Turing.EvalsToInTime outputStep (outputStart h ptr) (some z)
        (6*h.length+5*(heapCode h).length+20)) ∧
      outputStep z = none ∧ z.stk 4 = heapCode h ∧ z.stk 7 = [answer.isSome] := by
  have bound := rep.address_bound
  cases answer with
  | none =>
    change Represents h ptr (.pair .nil .nil) at rep
    cases rep with
    | pair rh l r =>
      cases l
      cases r
      obtain ⟨z,⟨run⟩,stop,kept,_,_,bit⟩ :=
        pair_header_run h ptr 0 0 (by simpa [readData_exact] using rh)
      exact ⟨z,⟨⟨⟨run.steps,run.evals_in_steps⟩,by change run.steps ≤ _; have := run.steps_le_m; omega⟩⟩,stop,kept,bit⟩
  | some f =>
    change Represents h ptr (.pair (.nat 1) _) at rep
    cases rep with
    | @pair _ a b _ _ rh l r =>
      have aBound := l.address_bound
      have bBound := r.address_bound
      have nonzero : a ≠ 0 := by
        intro eq
        subst a
        cases l with
        | atom ha => simp [CommonMemory14.read] at ha
      obtain ⟨z,⟨run⟩,stop,kept,_,_,bit⟩ :=
        pair_header_run h ptr a b (by simpa [readData_exact] using rh)
      refine ⟨z,⟨⟨⟨run.steps,run.evals_in_steps⟩,by change run.steps ≤ _; have := run.steps_le_m; omega⟩⟩,stop,kept,?_⟩
      simpa [nonzero] using bit

theorem gain_output_header {n : Nat} (h : Heap) (ptr : Nat)
    (answer : Option (Coloring n))
    (rep : Represents h ptr (binaryTree (answerVal21 answer))) :
    ∃ z, Nonempty (Turing.EvalsToInTime outputStep (outputStart h ptr) (some z)
        (6*h.length+5*(heapCode h).length+20)) ∧
      outputStep z = none ∧ z.stk 4 = heapCode h ∧ z.stk 7 = [answer.isSome] := by
  apply ordinary_output_header h ptr answer
  cases answer <;> exact rep


open D3C65.Reconstruction20 (coloringWords20)
open SIM24.Emit (emitted)

theorem ordinary_output_short {n : Nat} (h : Heap) (ptr : Nat)
    (answer : Option (Coloring n))
    (rep : Represents h ptr (binaryTree (answerVal20 answer)))
    (short : n=0 ∨ answer.isNone) :
    ∃ z, Nonempty (Turing.EvalsToInTime outputStep (outputStart h ptr) (some z)
        (6*h.length+5*(heapCode h).length+20)) ∧
      outputStep z = none ∧ z.stk 4 = heapCode h ∧
      z.stk 7 = emitted (answer.map coloringWords20) := by
  obtain ⟨z,run,stop,kept,bit⟩ := ordinary_output_header h ptr answer rep
  refine ⟨z,run,stop,kept,bit.trans ?_⟩
  cases answer with
  | none => rfl
  | some f =>
    have size : n=0 := short.resolve_right (by simp)
    subst n
    rfl

theorem gain_output_short {n : Nat} (h : Heap) (ptr : Nat)
    (answer : Option (Coloring n))
    (rep : Represents h ptr (binaryTree (answerVal21 answer)))
    (short : n=0 ∨ answer.isNone) :
    ∃ z, Nonempty (Turing.EvalsToInTime outputStep (outputStart h ptr) (some z)
        (6*h.length+5*(heapCode h).length+20)) ∧
      outputStep z = none ∧ z.stk 4 = heapCode h ∧
      z.stk 7 = emitted (answer.map coloringWords20) := by
  apply ordinary_output_short h ptr answer _ short
  cases answer <;> exact rep

/-- The price covers explicit stack microinstructions for the same machine
    that follows the root reference and writes the response header. -/
theorem ordinary_output_header_micro {n : Nat} (h : Heap) (ptr : Nat)
    (answer : Option (Coloring n))
    (rep : Represents h ptr (binaryTree (answerVal20 answer))) :
    ∃ z steps, outputStep z = none ∧ z.stk 4 = heapCode h ∧ z.stk 7 = [answer.isSome] ∧
      SIM23.Counted (fun before after => SIM24.microStep outputMachine before = some after)
        steps (SIM24.boundary outputMachine (outputStart h ptr)) (SIM24.boundary outputMachine z) ∧
      steps ≤ SIM24.machineDepth outputMachine * (6*h.length+5*(heapCode h).length+20) := by
  obtain ⟨z,run,stop,kept,out⟩ := ordinary_output_header h ptr answer rep
  obtain ⟨steps,cost,trace⟩ := SIM24.bounded_micro_trace outputMachine run
  exact ⟨z,steps,stop,kept,out,trace,cost⟩

private def testHalt (start : PortCfg 8 OutputPC) : Nat → Option (PortCfg 8 OutputPC)
  | 0 => none
  | fuel+1 => match outputStep start with
    | none => some start
    | some next => testHalt next fuel

private def testAnswer (v : Value) : Option (List Bool) :=
  let init := initialize15 [] (binaryTree v)
  (testHalt (outputStart init.memory init.root) 10000).map (·.stk 7)

#guard testAnswer (answerVal20 (none : Option (Coloring 1))) == some [false]
#guard testAnswer (answerVal20 (some (fun v : Fin 0 => Fin.elim0 v))) == some [true]
#guard testAnswer (answerVal21 (some (fun _ : Fin 1 => 2))) == some [true]

end SmallDiameterColoring.SIM25.Output








