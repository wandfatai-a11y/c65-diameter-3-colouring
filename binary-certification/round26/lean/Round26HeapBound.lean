import Round26Heap
import Round23ArithmeticPointer
import Round23MemoryHistorical_UnaryAddressBound16

namespace SmallDiameterColoring.SIM26

open CommonMemory14
open SIM16.Binary (BooleanHeap BooleanCell)
open SIM16.UnaryAddress (cellBound heapBound)

def wireField (n : Nat) : List Bool := List.replicate n false ++ [true]

def wireCell : Cell → List Bool
  | .atom n => wireField 0 ++ wireField n ++ wireField 0
  | .pair a b => wireField 1 ++ wireField a ++ wireField b

/-- Tape two in the common controller, in allocation order reversed. -/
def wireHeap (h : Heap) : List Bool := h.reverse.flatMap wireCell

private theorem flatLength (h : List Cell) (b : Nat)
    (bounded : ∀ c ∈ h, (wireCell c).length ≤ b) :
    (h.flatMap wireCell).length ≤ h.length * b := by
  induction h with
  | nil => simp
  | cons cell rest ih =>
    have first := bounded cell (by simp)
    have other := ih (fun c hc => bounded c (by simp [hc]))
    simp only [List.flatMap_cons, List.length_append, List.length_cons, Nat.add_mul, Nat.one_mul]
    omega

/-- Under the existing Boolean-atom and address invariants, the actual unary
    heap tape length is quadratic in the number of allocated cells. -/
theorem wireHeap_length_le (h : Heap) (atoms : BooleanHeap h) (refs : heapBound h) :
    (wireHeap h).length ≤ h.length * (2*h.length+4) := by
  have bounded : ∀ c ∈ h.reverse, (wireCell c).length ≤ 2*h.length+4 := by
    intro c hc
    have hc' : c ∈ h := List.mem_reverse.mp hc
    cases c with
    | atom n =>
      have hn : n ≤ 1 := atoms (.atom n) hc'
      simp [wireCell, wireField]
      omega
    | pair a b =>
      obtain ⟨ha,hb⟩ := refs (.pair a b) hc'
      simp [wireCell, wireField]
      omega
  simpa only [wireHeap, List.length_reverse] using flatLength h.reverse (2*h.length+4) bounded

#print axioms wireHeap_length_le

end SmallDiameterColoring.SIM26
