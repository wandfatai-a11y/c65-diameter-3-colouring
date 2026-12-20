import Round25CostInput
import Round25DispatchReadPair
import Round24ControlBootRead

namespace SmallDiameterColoring.SIM25.Input

open SIM14 CommonMemory14 HeapControl14 SIM24.Control SIM25.Dispatch SIM25.Cost
open Round23.Memory (heapCode)
open SIM16.UnaryAddress (unaryReference_length)

inductive InputPC
  | load (pc : SIM24.Loader.Label)
  | project (pc : ProjectionPC)
  | ready
  deriving DecidableEq, Fintype

def loadPort : Fin 6 ↪ Fin 9 where
  toFun i := ⟨i.val, by omega⟩
  inj' := fun _ _ h => Fin.ext (congrArg (fun i : Fin 9 => i.val) h)

/-- Choose a port permutation so that the loader's heap and root are consumed
    directly. The two new reference banks have not been used by the loader. -/
def inputPorts : Fin 7 ↪ Fin 9 where
  toFun i := if i=0 then 5 else if i=1 then 1 else if i=2 then 3 else
    if i=3 then 4 else if i=4 then 0 else if i=5 then 7 else 8
  inj' := by decide

def inputProgram : InputPC → PortStmt 9 InputPC
  | .load pc => portStmt loadPort InputPC.load (.project (.read .reverseAddr)) (SIM24.Loader.program pc)
  | .project pc => portStmt inputPorts InputPC.project .ready (projectionProgram pc)
  | .ready => .halt

def inputMachine : Turing.FinTM2 where
  K := Fin 9
  k₀ := 0
  k₁ := 7
  Γ := fun _ => Bool
  Λ := InputPC
  main := .load .scan
  σ := Reg
  initialState := none
  m := inputProgram

private theorem pair_witness {h : Heap} {root : Nat} {v w : Value}
    (rep : Represents h root (.pair v w)) :
    ∃ a b, readData h root = some (.pair a b) ∧ Represents h a v ∧ Represents h b w := by
  cases rep with
  | pair head left right =>
    exact ⟨_,_,(readData_exact h root).trans head,left,right⟩

theorem load_and_project_environment (v : Value) (vs : List Value) :
    let env := v::vs
    let wire := expandedWire env
    let init := initialize15 [] (expandedInput env)
    ∃ (final : PortCfg 9 InputPC) (a b : Nat),
      Nonempty (Turing.EvalsToInTime (Turing.TM2.step inputProgram) (Turing.initList inputMachine wire)
        (some final) (220*(wire.length+1)^2+6*init.memory.length+5*(heapCode init.memory).length+19)) ∧
      final.l = some .ready ∧ final.stk 0 = heapCode init.memory ∧
      final.stk 7 = inputAddress a ∧ final.stk 8 = inputAddress b ∧
      Represents init.memory a (SIM16.BinaryInput.binaryTree v) ∧
      Represents init.memory b (expandedInput vs) := by
  let w := expandedInput (v::vs)
  let wire := expandedWire (v::vs)
  let init := initialize15 [] w
  have full : Represents init.memory init.root
      (.pair (SIM16.BinaryInput.binaryTree v) (expandedInput vs)) :=
    (initialize_representation15 [] w).1
  obtain ⟨a,b,read,left,right⟩ := pair_witness full
  obtain ⟨loaded,⟨loadRun⟩,stopL,heapL,rootL,z0,z3,z4,_⟩ := SIM24.Loader.load_value w
  have initial : PortsRel loadPort InputPC.load (.project (.read .reverseAddr))
      (Turing.initList SIM24.Loader.machine wire) (Turing.initList inputMachine wire) := by
    refine ⟨rfl,rfl,?_⟩
    funext i
    fin_cases i <;> rfl
  obtain ⟨mid,⟨boot⟩,rel,scratch⟩ :=
    port_run loadPort InputPC.load (.project (.read .reverseAddr)) SIM24.Loader.program
      inputProgram (fun _ => rfl) initial loadRun
  have stop : loaded.l = none := by
    rcases loaded with ⟨p,r,s⟩
    cases p <;> simp_all [SIM24.Loader.step,Turing.TM2.step]
  have orig (i : Fin 6) : mid.stk (loadPort i) = loaded.stk i := congrFun rel.2.2 i
  have empty (j : Fin 9) (hj : 6 ≤ j.val) : mid.stk j = [] := by
    have untouched : ∀ i, loadPort i ≠ j := by
      intro i eq
      have h := congrArg (fun k : Fin 9 => k.val) eq
      change i.val = j.val at h
      omega
    rw [scratch j untouched]
    have nz : j ≠ 0 := by intro e; subst j; omega
    simp [Turing.initList,inputMachine,nz]
  have projRel : PortsRel inputPorts InputPC.project .ready
      (projectionStart init.memory init.root loaded.var) mid := by
    refine ⟨by simpa [stop] using rel.1,rel.2.1,?_⟩
    funext i
    fin_cases i
    · exact (orig 5).trans heapL
    · exact (orig 1).trans rootL
    · exact (orig 3).trans z3
    · exact (orig 4).trans z4
    · exact (orig 0).trans z0
    · exact empty 7 (by decide)
    · exact empty 8 (by decide)
  obtain ⟨endProj,⟨project⟩,stopP,heapP,aP,bP⟩ :=
    heap_projection_run init.memory init.root a b loaded.var read
  obtain ⟨final,⟨trace⟩,res,_⟩ :=
    port_run inputPorts InputPC.project .ready projectionProgram inputProgram
      (fun _ => rfl) projRel project
  have all := Turing.EvalsToInTime.trans (Turing.TM2.step inputProgram) _ _ _ _ _ boot trace
  have rootBound : init.root ≤ init.memory.length := by
    exact (initialize_representation15 [] w).1.address_bound
  have la := left.address_bound
  have lb := right.address_bound
  refine ⟨final,a,b,⟨?_⟩,by simpa [stopP] using res.1,
    (congrFun res.2.2 4).trans heapP, (congrFun res.2.2 5).trans aP,
    (congrFun res.2.2 6).trans bP,left,right⟩
  refine ⟨all.toEvalsTo,all.steps_le_m.trans ?_⟩
  change _ ≤ 220*(wire.length+1)^2+6*init.memory.length+5*(heapCode init.memory).length+19
  have eqWire : SIM24.Loader.wire w = wire := rfl
  rw [eqWire]
  omega

end SmallDiameterColoring.SIM25.Input


