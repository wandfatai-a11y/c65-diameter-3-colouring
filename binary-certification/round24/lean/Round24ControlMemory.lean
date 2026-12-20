import Round24ControlTransfer
import Round23MemoryDispatch

namespace SmallDiameterColoring.SIM24.Control
open SIM14.HeapControl14 CommonMemory14
open SIM16.UnaryAddress (unaryReference unaryReference_length)
open Round23.Memory
open SIM16
open SIM16.BinaryIndexStack (wordBanks)

inductive MemoryPC
  | allocate (c : BinaryAllocateStack.Control)
  | reverseHeap | installHeap | reverseAddress | installAddress
  | lookup (c : BinaryIndexStack.Control)
  | stop
  deriving DecidableEq, Fintype

def memoryProgram : MemoryPC → Stmt MemoryPC
  | .allocate c => routeStmt MemoryPC.allocate .reverseHeap (BinaryAllocateStack.program c)
  | .reverseHeap => move 3 2 .reverseHeap .installHeap
  | .installHeap => move 2 0 .installHeap .reverseAddress
  | .reverseAddress => move 4 2 .reverseAddress .installAddress
  | .installAddress => move 2 1 .installAddress (.lookup .copyScan)
  | .lookup c => routeStmt MemoryPC.lookup .stop (BinaryIndexStack.program c)
  | .stop => .halt

def memoryMachine : Turing.FinTM2 where
  K := Fin 5
  k₀ := 0
  k₁ := 3
  Γ := Banks
  Λ := MemoryPC
  main := .allocate .header
  σ := Reg
  initialState := none
  m := memoryProgram

def memoryStep : Cfg MemoryPC → Option (Cfg MemoryPC) := Turing.TM2.step memoryProgram

private theorem depth_allocate (s : BinaryAllocateStack.Statement) :
    instructionDepth s = BinaryAllocateStack.depth s := by
  induction s <;> simp_all [instructionDepth,BinaryAllocateStack.depth]

private theorem depth_index (s : BinaryIndexStack.Statement) :
    instructionDepth s = BinaryIndexStack.depth s := by
  induction s <;> simp_all [instructionDepth,BinaryIndexStack.depth]

theorem memory_instruction_depth (l : MemoryPC) : instructionDepth (memoryProgram l) ≤ 8 := by
  cases l with
  | allocate c =>
    rw [memoryProgram,route_depth,depth_allocate]
    exact (BinaryAllocateStack.program_depth16 c).trans (by decide)
  | lookup c =>
    rw [memoryProgram,route_depth,depth_index]
    exact BinaryIndexStack.program_depth16 c
  | reverseHeap | installHeap | reverseAddress | installAddress | stop => decide

private theorem banks_change (a b c d e x y : List Bool) :
    keepTwo 3 2 (wordBanks a b c d e) x y = wordBanks a b y x e ∧
    keepTwo 2 0 (wordBanks a b c d e) x y = wordBanks y b x d e ∧
    keepTwo 4 2 (wordBanks a b c d e) x y = wordBanks a b y d x ∧
    keepTwo 2 1 (wordBanks a b c d e) x y = wordBanks a y x d e := by
  refine ⟨?_,?_,?_,?_⟩ <;> funext k <;> fin_cases k <;> simp [keepTwo,wordBanks]

private theorem reverseHeap_run (heap addr : List Bool) (r : Reg) :
    Nonempty (Turing.EvalsToInTime memoryStep ⟨some .reverseHeap,r,wordBanks [] [] [] heap addr⟩
      (some ⟨some .installHeap,none,wordBanks [] [] heap.reverse [] addr⟩) (heap.length+1)) := by
  have start := banks_change [] [] [] [] addr heap []
  have finish := banks_change [] [] [] [] addr [] heap.reverse
  have run := move_run memoryProgram 3 2 (by decide) .reverseHeap .installHeap rfl
    (wordBanks [] [] [] [] addr) heap [] r
  exact ⟨by simpa only [List.append_nil,start.1,finish.1] using run⟩

private theorem installHeap_run (heap addr : List Bool) :
    Nonempty (Turing.EvalsToInTime memoryStep ⟨some .installHeap,none,wordBanks [] [] heap.reverse [] addr⟩
      (some ⟨some .reverseAddress,none,wordBanks heap [] [] [] addr⟩) (heap.length+1)) := by
  have start := banks_change [] [] [] [] addr heap.reverse []
  have finish := banks_change [] [] [] [] addr [] heap
  have run := move_run memoryProgram 2 0 (by decide) .installHeap .reverseAddress rfl
    (wordBanks [] [] [] [] addr) heap.reverse [] none
  exact ⟨by simpa only [List.length_reverse,List.reverse_reverse,List.append_nil,start.2.1,finish.2.1] using run⟩

private theorem reverseAddr_run (heap addr : List Bool) :
    Nonempty (Turing.EvalsToInTime memoryStep ⟨some .reverseAddress,none,wordBanks heap [] [] [] addr⟩
      (some ⟨some .installAddress,none,wordBanks heap [] addr.reverse [] []⟩) (addr.length+1)) := by
  have start := banks_change heap [] [] [] [] addr []
  have finish := banks_change heap [] [] [] [] [] addr.reverse
  have run := move_run memoryProgram 4 2 (by decide) .reverseAddress .installAddress rfl
    (wordBanks heap [] [] [] []) addr [] none
  exact ⟨by simpa only [List.append_nil,start.2.2.1,finish.2.2.1] using run⟩

private theorem installAddr_run (heap addr : List Bool) :
    Nonempty (Turing.EvalsToInTime memoryStep ⟨some .installAddress,none,wordBanks heap [] addr.reverse [] []⟩
      (some ⟨some (.lookup .copyScan),none,wordBanks heap addr [] [] []⟩) (addr.length+1)) := by
  have start := banks_change heap [] [] [] [] addr.reverse []
  have finish := banks_change heap [] [] [] [] [] addr
  have run := move_run memoryProgram 2 1 (by decide) .installAddress (.lookup .copyScan) rfl
    (wordBanks heap [] [] [] []) addr.reverse [] none
  exact ⟨by simpa only [List.length_reverse,List.reverse_reverse,List.append_nil,start.2.2.2,finish.2.2.2] using run⟩

theorem transfer_into_lookup (heap addr : List Bool) (r : Reg) :
    Nonempty (Turing.EvalsToInTime memoryStep ⟨some .reverseHeap,r,wordBanks [] [] [] heap addr⟩
      (some ⟨some (.lookup .copyScan),none,wordBanks heap addr [] [] []⟩)
      (2*heap.length+2*addr.length+4)) := by
  obtain ⟨a⟩ := reverseHeap_run heap addr r
  obtain ⟨b⟩ := installHeap_run heap addr
  obtain ⟨c⟩ := reverseAddr_run heap addr
  obtain ⟨d⟩ := installAddr_run heap addr
  have ab := Turing.EvalsToInTime.trans memoryStep _ _ _ _ _ a b
  have abc := Turing.EvalsToInTime.trans memoryStep _ _ _ _ _ ab c
  have abcd := Turing.EvalsToInTime.trans memoryStep _ _ _ _ _ abc d
  constructor
  convert abcd using 1 <;> omega

def allocReadTime (h : Heap) (c : Cell) : Nat :=
  2*(heapCode h).length + 3*(cellCode c).length +
  7*(heapCode (allocateData h c).1).length + 2*(allocateData h c).2 + 17

/-- A closed controller allocation and immediate reference read-back.
    The input banks hold the heap and the prepared cell. One actual run
    allocates, transfers the returned heap and address, reads, and halts. -/
theorem allocate_lookup_machine (h : Heap) (c : Cell) :
    ∃ final,
      Nonempty (Turing.EvalsToInTime memoryStep
        ⟨some (.allocate .header),none,wordBanks (heapCode h) (cellCode c) [] [] []⟩
        (some final) (allocReadTime h c)) ∧
      memoryStep final = none ∧ final.var = some true ∧
      final.stk 3 = cellCode c ∧ final.stk 4 = heapCode (allocateData h c).1 := by
  obtain ⟨a,⟨runA⟩,stopA,a0,a1,a2,a3,a4⟩ := allocate_binary h c
  let heap := heapCode (allocateData h c).1
  let address := unaryReference (allocateData h c).2
  have hs : a.stk = wordBanks [] [] [] heap address := by
    funext k
    fin_cases k <;> simp [wordBanks,heap,address,a0,a1,a2,a3,a4]
  have startA := route_run MemoryPC.allocate .reverseHeap BinaryAllocateStack.program memoryProgram
    (fun _ => rfl) runA
  have endA : routeCfg MemoryPC.allocate .reverseHeap a =
      ⟨some .reverseHeap,a.var,wordBanks [] [] [] heap address⟩ := by
    simp [routeCfg,halt_label stopA,hs]
  rw [endA] at startA
  obtain ⟨transfer⟩ := transfer_into_lookup heap address a.var
  obtain ⟨b,⟨runB⟩,stopB,outB,heapB⟩ := read_pointer_binary (allocateData h c).1 (allocateData h c).2
  have found : BinaryIndexStack.machineAnswer b = some (cellCode c) := by
    rw [outB,new_cell_read]; rfl
  have good : b.var = some true := by
    by_contra no
    simp [BinaryIndexStack.machineAnswer,no] at found
  have ans : b.stk 3 = cellCode c := by
    simpa [BinaryIndexStack.machineAnswer,good] using found
  let final : Cfg MemoryPC := ⟨none,b.var,b.stk⟩
  have scan := route_run MemoryPC.lookup .stop BinaryIndexStack.program memoryProgram
    (fun _ => rfl) runB
  have last : Turing.EvalsToInTime memoryStep (routeCfg MemoryPC.lookup .stop b) (some final) 1 := by
    apply one
    simp [memoryStep,routeCfg,halt_label stopB,memoryProgram,final,Turing.TM2.step,Turing.TM2.stepAux]
  have atStart : Turing.EvalsToInTime memoryStep
      ⟨some (.allocate .header),none,wordBanks (heapCode h) (cellCode c) [] [] []⟩
      (some ⟨some .reverseHeap,a.var,wordBanks [] [] [] heap address⟩)
      (2*(heapCode h).length+3*(cellCode c).length+6) := startA
  have atScan : Turing.EvalsToInTime memoryStep ⟨some (.lookup .copyScan),none,wordBanks heap address [] [] []⟩
      (some (routeCfg MemoryPC.lookup .stop b)) (5*heap.length+6) := scan
  have prefixRun := Turing.EvalsToInTime.trans memoryStep _ _ _ _ _ atStart transfer
  have whole := Turing.EvalsToInTime.trans memoryStep _ _ _ _ _
    (Turing.EvalsToInTime.trans memoryStep _ _ _ _ _ prefixRun atScan) last
  refine ⟨final,⟨?_⟩,rfl,good,ans,heapB⟩
  have htime : 1+(5*heap.length+6+(2*heap.length+2*address.length+4+
      (2*(heapCode h).length+3*(cellCode c).length+6))) = allocReadTime h c := by
    dsimp [allocReadTime,heap,address]
    rw [unaryReference_length]
    omega
  simpa only [htime] using whole

/-- The combined run supplies the exact allocation branch outcome of the
    observer-free machine and validates the fresh address by reading it. -/
theorem allocation_dispatch_with_readback (p : SIM14.Program) (h : Heap) (rest : List Frame)
    (operation : SIM23.AllocationCase) :
    dataStep p (operation.source h rest) = some (operation.target h rest) ∧
    ∃ final,
      Nonempty (Turing.EvalsToInTime memoryStep
        ⟨some (.allocate .header),none,wordBanks (heapCode h) (cellCode operation.cell) [] [] []⟩
        (some final) (allocReadTime h operation.cell)) ∧
      memoryStep final = none ∧ final.var = some true ∧ final.stk 3 = cellCode operation.cell ∧
      final.stk 4 = heapCode (operation.target h rest).heap := by
  exact ⟨SIM23.allocation_dispatch p h rest operation,allocate_lookup_machine h operation.cell⟩

private def memoryFuel : Nat → Cfg MemoryPC → Cfg MemoryPC
  | 0, cfg => cfg
  | fuel+1, cfg =>
    match memoryStep cfg with
    | none => cfg
    | some next => memoryFuel fuel next

private def smokeReadback (h : Heap) (c : Cell) : Bool :=
  let final := memoryFuel (allocReadTime h c)
    ⟨some (.allocate .header),none,wordBanks (heapCode h) (cellCode c) [] [] []⟩
  (memoryStep final).isNone && (final.var == some true) &&
    (final.stk 3 == cellCode c) && (final.stk 4 == heapCode (allocateData h c).1)

#guard smokeReadback [] (.atom 0)
#guard smokeReadback [.atom 13,.atom 1] (.pair 1 2)

#print axioms transfer_into_lookup
#print axioms allocate_lookup_machine
#print axioms memory_instruction_depth
#print axioms allocation_dispatch_with_readback
end SmallDiameterColoring.SIM24.Control
