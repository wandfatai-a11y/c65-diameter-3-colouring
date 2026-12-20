import SmallDiameterColoring.MemoryEncoding14
import Round23MemoryHistorical_BinaryAllocateTM216
import Round23MemoryHistorical_UnaryAddressBound16

namespace SmallDiameterColoring.Round23.Memory

open CommonMemory14 SIM14 SIM14.HeapControl14 SIM16
open UnaryAddress (AddressBound unaryReference unaryReference_length)

/-- Numeric atoms are binary; pointers are unary words over the same binary
    alphabet. Their magnitude is bounded by the number of allocated cells. -/
def cellCode : Cell → List Bool
  | .atom n => false :: BinaryEquality10.frame n.bits
  | .pair a b => true :: InputEncoding10.words [unaryReference a, unaryReference b]

def heapCode (h : Heap) : List Bool := InputEncoding10.words (h.map cellCode)

def decodeCellCode : List Bool → Option (Cell × List Bool)
  | [] => none
  | false :: tail =>
      (BinaryEquality10.unframe tail).map (fun (xs, rest) => (.atom (BinaryEquality10.decodeNat xs), rest))
  | true :: true :: tail => do
      let (a, rest) ← BinaryEquality10.unframe tail
      match rest with
      | true :: next =>
        let (b, last) ← BinaryEquality10.unframe next
        match last with
        | false :: suffix => some (.pair a.length b.length, suffix)
        | _ => none
      | _ => none
  | true :: _ => none

theorem decodeCellCode_complete (c : Cell) (tail : List Bool) :
    decodeCellCode (cellCode c ++ tail) = some (c, tail) := by
  cases c <;> simp [cellCode, decodeCellCode, List.append_assoc, InputEncoding10.words,
    BinaryEquality10.unframe_frame, BinaryEquality10.decodeNat_bits, unaryReference_length]

theorem cellCode_injective : Function.Injective cellCode := by
  intro c d he
  have hd := congrArg (fun xs => decodeCellCode (xs ++ [])) he
  simpa only [decodeCellCode_complete, Option.some.injEq, Prod.mk.injEq, and_true] using hd

theorem heapCode_injective : Function.Injective heapCode := by
  intro h g eq
  have elems := InputEncoding10.words_injective eq
  induction h generalizing g with
  | nil => cases g <;> simp_all
  | cons c tail ih =>
    cases g with
    | nil => simp at elems
    | cons d rest =>
      simp only [List.map_cons, List.cons.injEq] at elems
      have tailEq : heapCode tail = heapCode rest :=
        congrArg InputEncoding10.words elems.2
      rw [cellCode_injective elems.1, ih tailEq elems.2]

private theorem readAtData_getElem? (h : Heap) (idx : Nat) :
    readAtData h idx = h[idx]? := by
  induction h generalizing idx with
  | nil => simp [readAtData]
  | cons c tail ih => cases idx <;> simp [readAtData, ih]

theorem read_pointer_binary (h : Heap) (ptr : Nat) :
    ∃ result,
      Nonempty (Turing.EvalsToInTime BinaryIndexStack.machineStep
        (BinaryIndexStack.embed
          ⟨.copyScan,heapCode h,unaryReference ptr,[],[],[]⟩ none)
        (some result) (5*(heapCode h).length+6)) ∧
      BinaryIndexStack.machineStep result = none ∧
      BinaryIndexStack.machineAnswer result = (readData h ptr).map cellCode ∧
      result.stk 4 = heapCode h := by
  obtain ⟨r, run, halt, value, keep⟩ :=
    BinaryIndexStack.read_pointer_machine16 (h.map cellCode) ptr
  refine ⟨r, run, halt, value.trans ?_, keep⟩
  cases ptr <;> simp [readData, readAtData_getElem?, List.getElem?_map]

theorem allocate_binary (h : Heap) (c : Cell) :
    ∃ result,
      Nonempty (Turing.EvalsToInTime BinaryAllocateStack.machineStep
        (BinaryAllocateStack.embed ⟨.header,heapCode h,cellCode c,[],[],[]⟩ none)
        (some result) (2*(heapCode h).length+3*(cellCode c).length+6)) ∧
      BinaryAllocateStack.machineStep result = none ∧
      result.stk 0 = [] ∧ result.stk 1 = [] ∧ result.stk 2 = [] ∧
      result.stk 3 = heapCode (allocateData h c).1 ∧
      result.stk 4 = unaryReference (allocateData h c).2 := by
  obtain ⟨r, run, halt, b0, b1, b2, b3, b4⟩ :=
    BinaryAllocateStack.allocate_machine16 (h.map cellCode) (cellCode c)
  refine ⟨r, run, halt, b0, b1, b2, ?_, ?_⟩
  · simpa [heapCode, UnaryAddress.allocateData_memory] using b3
  · simpa [unaryReference, UnaryAddress.allocateData_address] using b4

theorem pair_field_binary (a b : Nat) (field : Fin 2) :
    let payload := (cellCode (.pair a b)).tail
    ∃ result,
      Nonempty (Turing.EvalsToInTime BinaryIndexStack.machineStep
        (BinaryIndexStack.embed
          ⟨.indexStart,payload,unaryReference field.val,[],[],[]⟩ none)
        (some result) (5*payload.length+7)) ∧
      BinaryIndexStack.machineStep result = none ∧
      BinaryIndexStack.machineAnswer result =
        some (unaryReference (if field.val = 0 then a else b)) ∧
      result.stk 4 = payload := by
  obtain ⟨r, run, halt, value, keep⟩ :=
    BinaryIndexStack.read_index_machine16 [unaryReference a, unaryReference b] field.val
  refine ⟨r,run,halt,value.trans ?_,keep⟩
  fin_cases field <;> rfl

theorem cellCode_length_bound (c : Cell) (B : Nat)
    (width : c.bits ≤ B) (ptr : UnaryAddress.cellBound B c) :
    (cellCode c).length ≤ 4*B+6 := by
  cases c with
  | atom n =>
    simp only [cellCode, List.length_cons, BinaryEquality10.frame_length,
      ← Nat.size_eq_bits_len]
    simp only [Cell.bits] at width
    rw [Nat.size_eq_bits_len]
    omega
  | pair a b =>
    simp only [cellCode, InputEncoding10.words, List.length_cons, List.length_append,
      List.length_nil,
      BinaryEquality10.frame_length, unaryReference_length]
    have ha := ptr.1
    have hb := ptr.2
    omega

private theorem words_length_uniform (rows : List (List Bool)) (B : Nat)
    (bound : ∀ row ∈ rows, row.length ≤ B) :
    (InputEncoding10.words rows).length ≤ (2*B+2)*rows.length+1 := by
  induction rows with
  | nil => simp [InputEncoding10.words]
  | cons row tail ih =>
    have h := bound row (List.mem_cons_self)
    have ht := ih (fun x hx => bound x (List.mem_cons_of_mem _ hx))
    simp only [InputEncoding10.words, List.length_cons,
      List.length_append, BinaryEquality10.frame_length]
    rw [Nat.mul_succ]
    omega

theorem heapCode_length_bound (h : Heap) (B : Nat)
    (width : ∀ c ∈ h, c.bits ≤ B) (ptr : UnaryAddress.heapBound h)
    (len : h.length ≤ B) :
    (heapCode h).length ≤ (8*B+14)*B+1 := by
  have w : ∀ row ∈ h.map cellCode, row.length ≤ 4*B+6 := by
    intro row mem
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp mem
    exact cellCode_length_bound c B (width c hc) (UnaryAddress.cellBound_mono (ptr c hc) len)
  have bound := words_length_uniform (h.map cellCode) (4*B+6) w
  simp only [List.length_map] at bound
  have coeff : 2*(4*B+6)+2=8*B+14 := by omega
  rw [coeff] at bound
  exact bound.trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ len) 1)

theorem address_safe_heapCode_length (cfg : HeapControl14.Config) (valid : AddressBound cfg) :
    (heapCode cfg.heap).length ≤ (8*bits cfg.heap+14)*bits cfg.heap+1 := by
  exact heapCode_length_bound cfg.heap (bits cfg.heap) (fun _ hc => cell_bits_le hc)
    valid.1 (by have hl := length_le_bits cfg.heap; omega)

/-- The number produced by append-only allocation is the pointer read back
    by the same heap encoding, including for an initially empty heap. -/
theorem new_cell_read (h : Heap) (c : Cell) :
    readData (allocateData h c).1 (allocateData h c).2 = some c := by
  rw [UnaryAddress.allocateData_memory, UnaryAddress.allocateData_address]
  simp [readData, readAtData_getElem?]

end SmallDiameterColoring.Round23.Memory
