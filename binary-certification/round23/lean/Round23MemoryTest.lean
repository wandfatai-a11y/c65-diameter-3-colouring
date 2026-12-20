import Round23Memory
import Round23MemoryHistorical_BinaryControlFrameTM216

namespace SmallDiameterColoring.Round23.Memory.Test

open CommonMemory14 SIM16
open UnaryAddress (unaryReference)

/-- Bounded execution of the actual deterministic FinTM2 transition for the
    smoke test. The memory theorems prove arbitrary-input bounds separately. -/
def run {Cfg : Type} (step : Cfg → Option Cfg) : Nat → Cfg → Option Cfg
  | 0, _ => none
  | fuel+1, cfg => match step cfg with
      | none => some cfg
      | some next => run step fuel next

def allocateThenRead : Bool := Id.run do
  let h : Heap := [.atom 9, .pair 1 0]
  let new : Cell := .pair 2 1
  let initial := BinaryAllocateStack.embed ⟨.header, heapCode h, cellCode new, [], [], []⟩ none
  let some allocated := run BinaryAllocateStack.machineStep 400 initial | return false
  let lookup := BinaryIndexStack.embed
    ⟨.copyScan, allocated.stk 3, allocated.stk 4, [], [], []⟩ none
  let some readResult := run BinaryIndexStack.machineStep 400 lookup | return false
  return allocated.stk 4 == unaryReference 3 &&
    BinaryIndexStack.machineAnswer readResult == some (cellCode new) &&
    readResult.stk 4 == allocated.stk 3

def readNull : Bool := Id.run do
  let initial := BinaryIndexStack.embed
    ⟨.copyScan, heapCode [.atom 1], unaryReference 0, [], [], []⟩ none
  let some readResult := run BinaryIndexStack.machineStep 150 initial | return false
  return (BinaryIndexStack.machineAnswer readResult).isNone

#eval allocateThenRead
#eval readNull

#print axioms SmallDiameterColoring.Round23.Memory.read_pointer_binary
#print axioms SmallDiameterColoring.Round23.Memory.allocate_binary
#print axioms SmallDiameterColoring.Round23.Memory.pair_field_binary
#print axioms SmallDiameterColoring.Round23.Memory.decodeCellCode_complete
#print axioms SmallDiameterColoring.Round23.Memory.cellCode_injective
#print axioms SmallDiameterColoring.Round23.Memory.heapCode_injective
#print axioms SmallDiameterColoring.Round23.Memory.cellCode_length_bound
#print axioms SmallDiameterColoring.Round23.Memory.heapCode_length_bound
#print axioms SmallDiameterColoring.Round23.Memory.address_safe_heapCode_length
#print axioms SmallDiameterColoring.Round23.Memory.new_cell_read
#print axioms SmallDiameterColoring.SIM16.BinaryControlFrame.push_machine_execution16
#print axioms SmallDiameterColoring.SIM16.BinaryControlFrame.pop_machine_execution16
#print axioms SmallDiameterColoring.SIM16.UnaryAddress.runs_address_bound

end SmallDiameterColoring.Round23.Memory.Test
