import SmallDiameterColoring.HeapCost14
import SmallDiameterColoring.InputEncoding10

namespace SmallDiameterColoring.CommonMemory14

open BinaryEquality10 (frame unframe decodeNat)

-- Reuses the self-delimiting bit frame already implemented by the previous
-- FinTM2 fragment. Tags, atoms, and addresses are all finite binary data.
def cellWord : Cell → List Bool
  | .atom n => false::frame n.bits
  | .pair p q => true::(frame p.bits++frame q.bits)

def decodeCell : List Bool → Option (Cell × List Bool)
  | [] => none
  | false::tail => match unframe tail with
    | none => none
    | some (field,rest) => some (.atom (decodeNat field),rest)
  | true::tail => match unframe tail with
    | none => none
    | some (first,rest) => match unframe rest with
      | none => none
      | some (second,last) => some (.pair (decodeNat first) (decodeNat second),last)

theorem decodeCell_word_append (c : Cell) (tail : List Bool) :
    decodeCell (cellWord c++tail)=some (c,tail) := by
  cases c <;> simp [cellWord,decodeCell,List.append_assoc,
    BinaryEquality10.unframe_frame,BinaryEquality10.decodeNat_bits]

theorem cellWord_injective : Function.Injective cellWord := by
  intro a b he
  have hh := congrArg (fun xs => decodeCell (xs++[])) he
  simp only [decodeCell_word_append,Option.some.injEq,Prod.mk.injEq] at hh
  exact hh.1

theorem cellWord_length (c : Cell) : (cellWord c).length≤2*c.bits := by
  cases c <;> simp only [cellWord,List.length_cons,List.length_append,
    BinaryEquality10.frame_length,←Nat.size_eq_bits_len,Cell.bits] <;> omega

def heapWord (h : Heap) : List Bool := InputEncoding10.words (h.map cellWord)

theorem heapWord_injective : Function.Injective heapWord := by
  intro a
  induction a with
  | nil =>
    intro b he
    have hh := InputEncoding10.words_injective he
    cases b <;> simp at hh ⊢
  | cons c tail ih =>
    intro b he
    have hh := InputEncoding10.words_injective he
    cases b with
    | nil => simp at hh
    | cons d rest =>
      simp only [List.map_cons,List.cons.injEq] at hh
      have hc := cellWord_injective hh.1
      have ht := ih (congrArg InputEncoding10.words hh.2)
      subst d
      subst rest
      rfl

theorem heapWord_length (h : Heap) : (heapWord h).length≤6*bits h := by
  induction h with
  | nil => simp [heapWord,InputEncoding10.words,bits]
  | cons c tail ih =>
    have hc := cellWord_length c
    have hp := cell_bits_positive c
    simp only [heapWord,List.map_cons,InputEncoding10.words,List.length_cons,
      List.length_append,BinaryEquality10.frame_length] at ih ⊢
    rw [bits_cons]
    omega

-- This theorem is a representation bound, not a free parser/encoder step.
theorem eval_heap_binary_storage {p : SIM14.Program} {env : List SIM14.Value}
    {e : SIM14.Expr} {v : SIM14.Value} {t : Nat} (ev : SIM14.Eval p env e v t)
    (h : Heap) (root : Nat) (hr : EnvRoot h env root) :
    ∃ h' out ticks, HeapEval p h root e h' out ticks ∧ Represents h' out v ∧
      (∀ q w, Represents h q w → Represents h' q w) ∧
      (heapWord h').length≤6*((bits h+t)*(2*(bits h+t)+3)+1) ∧
      ticks≤1024*(bits h+t+3)^6 := by
  obtain ⟨h',out,ticks,run,rep,live,hlen,haddr,hbits,hcost⟩ := eval_heap_polynomial ev h root hr
  have hw := heapWord_length h'
  have hm := Nat.mul_le_mul_left 6 hbits
  exact ⟨h',out,ticks,run,rep,live,hw.trans hm,hcost⟩

end SmallDiameterColoring.CommonMemory14
