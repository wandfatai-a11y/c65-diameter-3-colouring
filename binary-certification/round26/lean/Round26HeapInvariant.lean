import Round26HeapBound
import Round23ArticleBridge

namespace SmallDiameterColoring.SIM26
open CommonMemory14 SIM14.HeapControl14

/-- Allocation of a source cell adds its physical record at the front of
    the newest-first tape, preserving all previous records and addresses. -/
theorem wireHeap_allocate (h : Heap) (cell : Cell) :
    wireHeap (allocateData h cell).1 = wireCell cell ++ wireHeap h := by
  rw [allocateData_exact]
  change wireHeap (allocate h cell).memory = _
  rw [allocate_memory]
  simp [wireHeap,List.reverse_append]

private theorem readAt_index (h : Heap) (i : Nat) : (readAt h i).1 = h[i]? := by
  induction h generalizing i with
  | nil => simp [readAt]
  | cons c cs ih =>
    cases i with
    | zero => rfl
    | succ i => simpa [readAt] using ih i

/-- The address offset used by `heapRead` skips exactly the newer records.
    The entries before the selected record remain independently available. -/
theorem heap_read_offset (h : Heap) (p : Nat) (pos : 0<p) (valid : p≤h.length) :
    h.reverse[h.length-p]? = readData h p := by
  cases p with
  | zero => omega
  | succ i =>
    have offset := List.getElem?_reverse' (l := h) (i := h.length-(i+1)) (j := i) (by omega)
    rw [offset,readData_exact]
    exact (readAt_index h i).symm

/-- Address zero is the empty value, outside the tape of allocated cells. -/
theorem heap_read_null (h : Heap) : readData h 0 = none := by
  rw [readData_exact]
  rfl


/-- The physical heap encoding for a charged prefix fits a quadratic envelope
    in the initialization price plus the prefix charge. -/
theorem billed_wire_heap {p : SIM14.Program} {e : SIM14.Expr} {width charge : Nat}
    (input : SIM14.Value) {cfg : Config}
    (trace : Runs p width charge
      ⟨(initialize15 [] input).memory,.eval (initialize15 [] input).root e,[]⟩ cfg)
    (atoms : SIM16.Binary.BooleanHeap cfg.heap) :
    let bound := (initialize15 [] input).cost+charge+1
    (wireHeap cfg.heap).length ≤ bound*(2*bound+4) := by
  let init := initialize15 [] input
  have paid := SIM23.input_build_heap_bits [] input
  change bits init.memory ≤ 1+init.cost at paid
  have growth := SIM23.priced_run_heap_bits trace
  change bits cfg.heap ≤ bits init.memory+charge at growth
  have hlen := length_le_bits cfg.heap
  have cap : cfg.heap.length ≤ init.cost+charge+1 := by omega
  obtain ⟨addresses,_,_⟩ := SIM23.initialized_prefix_storage input trace
  exact (wireHeap_length_le _ atoms addresses.1).trans (by gcongr)

end SmallDiameterColoring.SIM26



