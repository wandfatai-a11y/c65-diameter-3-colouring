import Round23Memory

namespace SmallDiameterColoring.SIM23
open SIM14 (Program Expr)
open SIM14.HeapControl14 CommonMemory14
open SIM16
open SIM16.UnaryAddress (unaryReference)
open Round23.Memory

-- The heap allocator is shared by these observer-free dispatch cases.
inductive AllocationCase
  | literal (env n : Nat)
  | pair (left right : Nat)
  | extendEnv (body : Expr) (env value : Nat)
  | extendArgs (head tail : Nat)
  | nilTest (ptr : Nat)

def AllocationCase.source (h : Heap) (rest : List Frame) : AllocationCase → Config
  | .literal env n => ⟨h,.eval env (.lit n),rest⟩
  | .pair left right => ⟨h,.ret right,.pairRight left::rest⟩
  | .extendEnv body env value => ⟨h,.ret value,.letE body env::rest⟩
  | .extendArgs head tail => ⟨h,.retArgs tail,.argsTail head::rest⟩
  | .nilTest ptr => ⟨h,.ret ptr,.isnil::rest⟩

def AllocationCase.cell : AllocationCase → Cell
  | .literal _ n => .atom n
  | .pair left right => .pair left right
  | .extendEnv _ env value => .pair value env
  | .extendArgs head tail => .pair head tail
  | .nilTest ptr => .atom (if ptr = 0 then 1 else 0)

def AllocationCase.cont (ptr : Nat) : AllocationCase → Mode
  | .extendEnv body _ _ => .eval ptr body
  | .extendArgs _ _ => .retArgs ptr
  | _ => .ret ptr

def AllocationCase.target (h : Heap) (rest : List Frame) (operation : AllocationCase) : Config :=
  let result := allocateData h operation.cell
  ⟨result.1,operation.cont result.2,rest⟩

theorem allocation_dispatch (p : Program) (h : Heap) (rest : List Frame) (op : AllocationCase) :
    dataStep p (op.source h rest) = some (op.target h rest) := by
  cases op <;> rfl

-- The local FinTM2 trace starts with the heap and already dispatched cell.
-- The result bits are exactly the updated heap and new address for dataStep.
theorem allocated_dispatch_binary (p : Program) (h : Heap) (rest : List Frame) (op : AllocationCase) :
    dataStep p (op.source h rest) = some (op.target h rest) ∧
    ∃ result,
      Nonempty (Turing.EvalsToInTime BinaryAllocateStack.machineStep
        (BinaryAllocateStack.embed ⟨.header,heapCode h,cellCode op.cell,[],[],[]⟩ none)
        (some result) (2*(heapCode h).length+3*(cellCode op.cell).length+6)) ∧
      BinaryAllocateStack.machineStep result = none ∧
      result.stk 3 = heapCode (op.target h rest).heap ∧
      result.stk 4 = unaryReference (allocateData h op.cell).2 := by
  obtain ⟨result,run,stop,_,_,_,heap,ptr⟩ := allocate_binary h op.cell
  exact ⟨allocation_dispatch p h rest op,result,run,stop,heap,ptr⟩

def projectFrame (field : Fin 2) : Frame := if field.val = 0 then .fst else .snd

-- Two finite fragment runs for the projection dataStep. Between them the
-- controller must consume the known pair tag and transfer the payload stack.
theorem projected_dispatch_binary (p : Program) (h : Heap) (rest : List Frame)
    (ptr left right : Nat) (hasPair : readData h ptr = some (.pair left right)) (field : Fin 2) :
    let returned := if field.val = 0 then left else right
    let payload := (cellCode (.pair left right)).tail
    dataStep p ⟨h,.ret ptr,projectFrame field::rest⟩ = some ⟨h,.ret returned,rest⟩ ∧
    ∃ readEnd fieldEnd,
      Nonempty (Turing.EvalsToInTime BinaryIndexStack.machineStep
        (BinaryIndexStack.embed ⟨.copyScan,heapCode h,unaryReference ptr,[],[],[]⟩ none)
        (some readEnd) (5*(heapCode h).length+6)) ∧
      BinaryIndexStack.machineStep readEnd = none ∧
      BinaryIndexStack.machineAnswer readEnd = some (cellCode (.pair left right)) ∧
      Nonempty (Turing.EvalsToInTime BinaryIndexStack.machineStep
        (BinaryIndexStack.embed ⟨.indexStart,payload,unaryReference field.val,[],[],[]⟩ none)
        (some fieldEnd) (5*payload.length+7)) ∧
      BinaryIndexStack.machineStep fieldEnd = none ∧
      BinaryIndexStack.machineAnswer fieldEnd = some (unaryReference returned) := by
  obtain ⟨a,runA,haltA,answerA,_⟩ := read_pointer_binary h ptr
  obtain ⟨b,runB,haltB,answerB,_⟩ := pair_field_binary left right field
  refine ⟨?_,a,b,runA,haltA,by simpa only [hasPair,Option.map_some] using answerA,runB,haltB,answerB⟩
  fin_cases field <;> change dataStep p ⟨h,.ret ptr,_⟩ = _ <;> simp [projectFrame,dataStep,hasPair]

#print axioms allocated_dispatch_binary
#print axioms projected_dispatch_binary
end SmallDiameterColoring.SIM23
