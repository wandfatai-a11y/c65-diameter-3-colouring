import Round23ControlEncoding
import Round23Memory

namespace SmallDiameterColoring.SIM23
open SIM14 (Program Expr BinOp)
open SIM14.HeapControl14 CommonMemory14
open SIM16.UnaryAddress
open InputEncoding10 (words words_injective words_length)
open Round23.Memory (heapCode heapCode_injective address_safe_heapCode_length)

def controlConstant (p : Program) (entry : Expr) : Nat :=
  (SIM14.Code.pool p entry).length+
  (SIM14.Code.listPool p entry).length+
  (SIM14.Code.labelPool p entry).length+11

-- Unary here means a word on a binary tape. Dynamic references have the
-- exact format consumed by the memory fragments. Static codes have fixed
-- numeric bounds once the program is fixed.
def unaryRecord (fields : List Nat) : List Bool := words (fields.map unaryReference)

theorem unaryRecord_injective : Function.Injective unaryRecord := by
  intro a b eq
  have matchFields := congrArg (List.map List.length) (words_injective eq)
  simpa [List.map_map, Function.comp_def, unaryReference_length] using matchFields

theorem unaryRecord_bound {fields : List Nat} (B : Nat)
    (length : fields.length ≤ 4) (numerical : ∀ x ∈ fields, x ≤ B) :
    (unaryRecord fields).length ≤ 1+4*(2*B+2) := by
  have h := words_length (fields.map unaryReference) B (by
    intro row mem
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp mem
    simpa only [unaryReference_length] using numerical x hx)
  rw [List.length_map] at h
  simpa only [Nat.add_comm] using
    h.trans (Nat.add_le_add_right (Nat.mul_le_mul_right (2*B+2) length) 1)

private theorem index_lt {table : List α} {i : Nat} {a : α}
    (pos : Position table i a) : i < table.length := (List.getElem?_eq_some_iff.mp pos).choose

theorem mode_numerical_bound {p : Program} {entry : Expr} {mode : Mode} {xs : List Nat}
    (fields : ModeFields p entry mode xs) {H : Nat} (address : modeAddress mode ≤ H) :
    xs.length ≤ 4 ∧ ∀ x ∈ xs, x ≤ controlConstant p entry+H := by
  cases fields
  case' eval env pc =>
    have code := index_lt pc
  case' args env pc =>
    have code := index_lt pc
  all_goals
    simp only [modeAddress] at address
    simp only [List.length_cons,List.length_nil,List.mem_cons,List.not_mem_nil,or_false,
      forall_eq_or_imp,forall_eq,controlConstant]
    repeat' apply And.intro
    all_goals omega

theorem frame_numerical_bound {p : Program} {entry : Expr} {f : Frame} {xs : List Nat}
    (fields : FrameFields p entry f xs) {H : Nat} (address : frameAddress f ≤ H) :
    xs.length ≤ 4 ∧ ∀ x ∈ xs, x ≤ controlConstant p entry+H := by
  have opBound (op : BinOp) : opTag op ≤ 7 := by cases op <;> decide
  cases fields
  case' pairLeft env pc => have code := index_lt pc
  case' binLeft op env pc =>
    have code := index_lt pc
    have hop := opBound op
  case' binRight op ptr => have hop := opBound op
  case' ite env pc qc =>
    have code := index_lt pc
    have code' := index_lt qc
  case' letE env pc => have code := index_lt pc
  case' argsHead env pc => have code := index_lt pc
  case' call pc => have code := index_lt pc
  all_goals
    simp only [frameAddress] at address
    simp only [List.length_cons,List.length_nil,List.mem_cons,List.not_mem_nil,or_false,
      forall_eq_or_imp,forall_eq,controlConstant]
    repeat' apply And.intro
    all_goals omega

def MixedConfigWord (p : Program) (entry : Expr) (cfg : Config) (word : List Bool) : Prop :=
  ∃ mode stack, ModeFields p entry cfg.mode mode ∧
    List.Forall₂ (FrameFields p entry) cfg.stack stack ∧
    word = words [heapCode cfg.heap,unaryRecord mode,words (stack.map unaryRecord)]

theorem mixedConfigWord_unique {p : Program} {entry : Expr} {cfg d : Config} {word : List Bool}
    (left : MixedConfigWord p entry cfg word) (right : MixedConfigWord p entry d word) : cfg = d := by
  obtain ⟨m,s,hm,hs,eq⟩ := left
  obtain ⟨n,t,hn,ht,eq'⟩ := right
  have lines := words_injective (eq.symm.trans eq')
  simp only [List.cons.injEq, and_true] at lines
  obtain ⟨he,me,se⟩ := lines
  have heap := heapCode_injective he
  have mode := modeFields_unique hm (unaryRecord_injective me ▸ hn)
  have rows := List.map_injective_iff.mpr unaryRecord_injective (words_injective se)
  have stack := stackFields_unique hs (rows ▸ ht)
  cases cfg
  cases d
  simp_all

private theorem stack_unary_records {p : Program} {entry : Expr} {frames : List Frame}
    {fields : List (List Nat)} (rel : List.Forall₂ (FrameFields p entry) frames fields)
    {H : Nat} (addresses : stackBound H frames) :
    ∀ row ∈ fields, (unaryRecord row).length ≤ 1+4*(2*(controlConstant p entry+H)+2) := by
  induction rel with
  | nil => simp
  | cons rel rest ih =>
    obtain ⟨hd,tl⟩ := (stackBound_cons _ _ _).mp addresses
    obtain ⟨len, nums⟩ := frame_numerical_bound rel hd
    intro row mem
    rcases List.mem_cons.mp mem with rfl | mem
    · exact unaryRecord_bound _ len nums
    · exact ih tl row mem

theorem mixedConfigWord_bound {p : Program} {entry : Expr} {cfg : Config} {compact : List Bool}
    (addresses : AddressBound cfg) (control : ConfigWord p entry cfg compact) :
    ∃ word, MixedConfigWord p entry cfg word ∧
      word.length ≤ 2*((8*bits cfg.heap+14)*bits cfg.heap+1)
        + 2*(cfg.stack.length+1)*(16*(controlConstant p entry+cfg.heap.length)+20)+11 := by
  obtain ⟨m,s,hm,hs,_⟩ := control
  let K := controlConstant p entry+cfg.heap.length
  obtain ⟨mc,mw⟩ := mode_numerical_bound hm addresses.2.1
  have msize := unaryRecord_bound K mc mw
  have hsize := address_safe_heapCode_length cfg addresses
  have fields := stack_unary_records hs addresses.2.2
  have ssize := words_length (s.map unaryRecord) (1+4*(2*K+2)) (by
    intro w hw
    obtain ⟨row,hr,rfl⟩ := List.mem_map.mp hw
    exact fields row hr)
  rw [List.length_map, ← hs.length_eq] at ssize
  refine ⟨_,⟨m,s,hm,hs,rfl⟩,?_⟩
  simp only [words,List.length_cons,List.length_nil,List.length_append,BinaryEquality10.frame_length]
  change _ ≤ _ + 2*(cfg.stack.length+1)*(16*K+20)+11
  nlinarith only [msize, hsize, ssize, Nat.zero_le K]

#print axioms mixedConfigWord_unique
#print axioms mixedConfigWord_bound
end SmallDiameterColoring.SIM23
