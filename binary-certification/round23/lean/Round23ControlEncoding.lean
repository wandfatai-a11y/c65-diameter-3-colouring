import Round23Trace

namespace SmallDiameterColoring.SIM23
open SIM14 (Program Expr BinOp)
open SIM14.HeapControl14 CommonMemory14
open BinaryEquality10 (frame frame_length)
open InputEncoding10 (words)

def opTag : BinOp → Nat
  | .eq => 0 | .le => 1 | .lt => 2 | .add => 3
  | .sub => 4 | .mul => 5 | .div => 6 | .mod => 7

-- A reference is an index in one fixed, read-only code table. It can be
-- duplicated freely in a table. The tape never contains a recursive Expr.
def Position (table : List α) (i : Nat) (a : α) : Prop := table[i]? = some a

theorem position_of_mem {table : List α} {a : α} (mem : a ∈ table) :
    ∃ i, Position table i a ∧ i.size ≤ table.length.size := by
  obtain ⟨i, hi, hv⟩ := List.mem_iff_getElem.mp mem
  exact ⟨i, by simpa [Position, getElem?_pos table i hi] using hv, Nat.size_le_size hi.le⟩

abbrev ExprPos (p : Program) (e : Expr) := Position (SIM14.Code.pool p e)
abbrev ArgsPos (p : Program) (e : Expr) := Position (SIM14.Code.listPool p e)
abbrev LabelPos (p : Program) (e : Expr) := Position (SIM14.Code.labelPool p e)

inductive ModeFields (p : Program) (entry : Expr) : Mode → List Nat → Prop
  | eval (env) (pc : ExprPos p entry i e) : ModeFields p entry (.eval env e) [0,env,i]
  | ret (ptr) : ModeFields p entry (.ret ptr) [1,ptr]
  | args (env) (pc : ArgsPos p entry i es) : ModeFields p entry (.args env es) [2,env,i]
  | retArgs (ptr) : ModeFields p entry (.retArgs ptr) [3,ptr]

inductive FrameFields (p : Program) (entry : Expr) : Frame → List Nat → Prop
  | pairLeft (env) (pc : ExprPos p entry i e) : FrameFields p entry (.pairLeft e env) [0,env,i]
  | pairRight (ptr) : FrameFields p entry (.pairRight ptr) [1,ptr]
  | fst : FrameFields p entry .fst [2]
  | snd : FrameFields p entry .snd [3]
  | isnil : FrameFields p entry .isnil [4]
  | binLeft (op env) (pc : ExprPos p entry i e) : FrameFields p entry (.binLeft op e env) [5,opTag op,env,i]
  | binRight (op ptr) : FrameFields p entry (.binRight op ptr) [6,opTag op,ptr]
  | ite (env) (pc : ExprPos p entry i y) (qc : ExprPos p entry j n) :
      FrameFields p entry (.ite y n env) [7,env,i,j]
  | letE (env) (pc : ExprPos p entry i e) : FrameFields p entry (.letE e env) [8,env,i]
  | argsHead (env) (pc : ArgsPos p entry i es) : FrameFields p entry (.argsHead es env) [9,env,i]
  | argsTail (ptr) : FrameFields p entry (.argsTail ptr) [10,ptr]
  | call (pc : LabelPos p entry i label) : FrameFields p entry (.call label) [11,i]

def recordWord (fields : List Nat) : List Bool := words (fields.map Nat.bits)

theorem recordWord_length {fields : List Nat} {bound : Nat}
    (width : ∀ x ∈ fields, x.size ≤ bound) :
    (recordWord fields).length ≤ 1+fields.length*(2*bound+2) := by
  induction fields with
  | nil => simp [recordWord, words]
  | cons x fields ih =>
    have tail := ih (fun y hy => width y (by simp [hy]))
    have head := width x (by simp)
    simp only [recordWord, List.map_cons, words, List.length_cons, List.length_append,
      frame_length, Nat.size_eq_bits_len] at tail ⊢
    rw [Nat.add_mul]
    omega

theorem recordWord_injective : Function.Injective recordWord := by
  intro a
  induction a with
  | nil =>
    intro b same
    have fields := InputEncoding10.words_injective same
    cases b <;> simp_all
  | cons x tail ih =>
    intro b same
    have fields := InputEncoding10.words_injective same
    cases b with
    | nil => simp at fields
    | cons y rest =>
      simp only [List.map_cons, List.cons.injEq] at fields
      have xy := congrArg BinaryEquality10.decodeNat fields.1
      simp only [BinaryEquality10.decodeNat_bits] at xy
      rw [xy, ih (congrArg words fields.2)]

def ConfigWord (p : Program) (entry : Expr) (cfg : Config) (bits : List Bool) : Prop :=
  ∃ mode stack, ModeFields p entry cfg.mode mode ∧
    List.Forall₂ (FrameFields p entry) cfg.stack stack ∧
    bits = words [heapWord cfg.heap,recordWord mode,words (stack.map recordWord)]

theorem pos_unique {table : List α} {i : Nat} {a b : α}
    (ha : Position table i a) (hb : Position table i b) : a = b :=
  Option.some.inj (ha.symm.trans hb)

theorem modeFields_unique {p : Program} {entry : Expr} {a b : Mode} {fields : List Nat}
    (left : ModeFields p entry a fields) (right : ModeFields p entry b fields) : a = b := by
  cases left <;> cases right <;> first | rfl | (congr 1; exact pos_unique ‹_› ‹_›)

theorem opTag_injective : Function.Injective opTag := by
  intro a b h
  cases a <;> cases b <;> first | rfl | contradiction

theorem frameFields_eq_of_records {p : Program} {entry : Expr} {a b : Frame}
    {as bs : List Nat} (left : FrameFields p entry a as) (right : FrameFields p entry b bs)
    (same : as = bs) : a = b := by
  cases left <;> cases right <;> simp [opTag_injective.eq_iff] at same
  all_goals first | rfl | (grind [pos_unique])

theorem frameFields_unique {p : Program} {entry : Expr} {a b : Frame} {fields : List Nat}
    (left : FrameFields p entry a fields) (right : FrameFields p entry b fields) : a = b :=
  frameFields_eq_of_records left right rfl

theorem stackFields_unique {p : Program} {entry : Expr} {a b : List Frame} {fields : List (List Nat)}
    (left : List.Forall₂ (FrameFields p entry) a fields)
    (right : List.Forall₂ (FrameFields p entry) b fields) : a = b := by
  induction left generalizing b with
  | nil => cases right; rfl
  | cons f tail ih =>
    cases right with
    | cons g tail' => exact congrArg₂ List.cons (frameFields_unique f g) (ih tail')

theorem configWord_unique {p : Program} {entry : Expr} {a b : Config} {word : List Bool}
    (left : ConfigWord p entry a word) (right : ConfigWord p entry b word) : a = b := by
  obtain ⟨ma,sa,hr,hs,eq⟩ := left
  obtain ⟨mb,sb,hr',hs',eq'⟩ := right
  have eqs := InputEncoding10.words_injective (eq.symm.trans eq')
  simp only [List.cons.injEq, and_true] at eqs
  rcases eqs with ⟨heap,mode,stack⟩
  have heap_eq := heapWord_injective heap
  have mode_eq := modeFields_unique hr (recordWord_injective mode ▸ hr')
  have stack_eq := stackFields_unique hs (by
    have hmap := InputEncoding10.words_injective stack
    have fields_eq := List.map_injective_iff.mpr recordWord_injective hmap
    exact fields_eq ▸ hs')
  cases a
  cases b
  simp_all

theorem exprPosition_of_code {p : Program} {entry e : Expr} (mem : e ∈ SIM14.Code.pool p entry) :
    ∃ i, ExprPos p entry i e ∧ i.size ≤ SIM14.Code.codeWidth p entry := by
  obtain ⟨i, atCode, hi⟩ := position_of_mem mem
  have h := Nat.size_le_size (Nat.le_max_left (SIM14.Code.pool p entry).length
    (max (SIM14.Code.listPool p entry).length (SIM14.Code.labelPool p entry).length))
  exact ⟨i, atCode, by unfold SIM14.Code.codeWidth; omega⟩

theorem argsPosition_of_code {p : Program} {entry : Expr} {es : List Expr}
    (mem : es ∈ SIM14.Code.listPool p entry) :
    ∃ i, ArgsPos p entry i es ∧ i.size ≤ SIM14.Code.codeWidth p entry := by
  obtain ⟨i, atCode, hi⟩ := position_of_mem mem
  have h := Nat.size_le_size (le_trans (Nat.le_max_left (SIM14.Code.listPool p entry).length
    (SIM14.Code.labelPool p entry).length) (Nat.le_max_right (SIM14.Code.pool p entry).length _))
  exact ⟨i, atCode, by unfold SIM14.Code.codeWidth; omega⟩

theorem labelPosition_of_code {p : Program} {entry : Expr} {label : Nat}
    (mem : label ∈ SIM14.Code.labelPool p entry) :
    ∃ i, LabelPos p entry i label ∧ i.size ≤ SIM14.Code.codeWidth p entry := by
  obtain ⟨i, atCode, hi⟩ := position_of_mem mem
  have h := Nat.size_le_size (le_trans (Nat.le_max_right (SIM14.Code.listPool p entry).length
    (SIM14.Code.labelPool p entry).length) (Nat.le_max_right (SIM14.Code.pool p entry).length _))
  exact ⟨i, atCode, by unfold SIM14.Code.codeWidth; omega⟩

theorem modeFields_of_valid {p : Program} {entry : Expr} {mode : Mode} (B : Nat)
    (code : CodeInvariant14.ModeValid p entry mode) (width : mode.width ≤ B) :
    ∃ fields, ModeFields p entry mode fields ∧ fields.length ≤ 4 ∧
      ∀ x ∈ fields, x.size ≤ SIM14.Code.codeWidth p entry+B+4 := by
  cases mode
  case' eval env e =>
    obtain ⟨i, hi, size⟩ := exprPosition_of_code code
    refine ⟨_,.eval env hi,by simp,?_⟩
  case' ret ptr =>
    refine ⟨_,.ret ptr,by simp,?_⟩
  case' args env es =>
    obtain ⟨i, hi, size⟩ := argsPosition_of_code code
    refine ⟨_,.args env hi,by simp,?_⟩
  case' retArgs ptr =>
    refine ⟨_,.retArgs ptr,by simp,?_⟩
  all_goals
    simp only [Mode.width] at width
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    repeat' apply And.intro
    all_goals first | omega | exact (Nat.size_le.mpr (by decide : _ < 2^4)).trans (by omega)

theorem frameFields_of_valid {p : Program} {entry : Expr} {f : Frame} (B : Nat)
    (code : CodeInvariant14.FrameValid p entry f) (width : f.width ≤ B) :
    ∃ fields, FrameFields p entry f fields ∧ fields.length ≤ 4 ∧
      ∀ x ∈ fields, x.size ≤ SIM14.Code.codeWidth p entry+B+4 := by
  have ops (op : BinOp) : (opTag op).size ≤ 4 := by
    apply Nat.size_le.mpr
    cases op <;> decide
  cases f
  case' pairLeft e env =>
    obtain ⟨i, hi, size⟩ := exprPosition_of_code code
    refine ⟨_,.pairLeft env hi,by simp,?_⟩
  case' pairRight ptr => refine ⟨_,.pairRight ptr,by simp,?_⟩
  case' fst => refine ⟨_,.fst,by simp,?_⟩
  case' snd => refine ⟨_,.snd,by simp,?_⟩
  case' isnil => refine ⟨_,.isnil,by simp,?_⟩
  case' binLeft op e env =>
    obtain ⟨i, hi, size⟩ := exprPosition_of_code code
    have h := ops op
    refine ⟨_,.binLeft op env hi,by simp,?_⟩
  case' binRight op ptr =>
    have h := ops op
    refine ⟨_,.binRight op ptr,by simp,?_⟩
  case' ite yes no env =>
    obtain ⟨i, hi, size⟩ := exprPosition_of_code code.1
    obtain ⟨j, hj, size'⟩ := exprPosition_of_code code.2
    refine ⟨_,.ite env hi hj,by simp,?_⟩
  case' letE e env =>
    obtain ⟨i, hi, size⟩ := exprPosition_of_code code
    refine ⟨_,.letE env hi,by simp,?_⟩
  case' argsHead es env =>
    obtain ⟨i, hi, size⟩ := argsPosition_of_code code
    refine ⟨_,.argsHead env hi,by simp,?_⟩
  case' argsTail ptr => refine ⟨_,.argsTail ptr,by simp,?_⟩
  case' call label =>
    obtain ⟨i, hi, size⟩ := labelPosition_of_code code
    refine ⟨_,.call hi,by simp,?_⟩
  all_goals
    simp only [Frame.width] at width
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    repeat' apply And.intro
    all_goals first | omega | exact (Nat.size_le.mpr (by decide : _ < 2^4)).trans (by omega)

theorem stackFields_of_valid {p : Program} {entry : Expr} (B : Nat) (stack : List Frame)
    (code : ∀ f ∈ stack, CodeInvariant14.FrameValid p entry f)
    (width : ∀ f ∈ stack, f.width ≤ B) :
    ∃ fields, List.Forall₂ (FrameFields p entry) stack fields ∧
      fields.length = stack.length ∧
      ∀ row ∈ fields, (recordWord row).length ≤ 1+4*(2*(SIM14.Code.codeWidth p entry+B+4)+2) := by
  induction stack with
  | nil => exact ⟨[], .nil, rfl, by simp⟩
  | cons f fs ih =>
    obtain ⟨row, hr, rh, rw⟩ := frameFields_of_valid B (code f (by simp)) (width f (by simp))
    obtain ⟨rows, hrs, length, bound⟩ := ih
      (fun g hg => code g (by simp [hg])) (fun g hg => width g (by simp [hg]))
    have rowBound := recordWord_length rw
    refine ⟨row::rows, .cons hr hrs, by simp [length], ?_⟩
    intro r member
    rcases List.mem_cons.mp member with rfl | hm
    · exact rowBound.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ rh) 1)
    · exact bound r hm

theorem configWord_of_valid {p : Program} {entry : Expr} {cfg : Config} (B : Nat)
    (code : CodeInvariant14.Valid p entry cfg) (width : WidthBound B cfg) :
    ∃ bits, ConfigWord p entry cfg bits ∧
      bits.length ≤
        12*CommonMemory14.bits cfg.heap
        + 2*(cfg.stack.length+1)*(16*(SIM14.Code.codeWidth p entry+B+4)+20)+11 := by
  let W := SIM14.Code.codeWidth p entry+B+4
  obtain ⟨mode, mrep, mcount, mwidth⟩ := modeFields_of_valid B code.1 width.1
  obtain ⟨stack, srep, slen, sbound⟩ := stackFields_of_valid B cfg.stack code.2 width.2
  have msize : (recordWord mode).length ≤ 1+4*(2*W+2) :=
    (recordWord_length mwidth).trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ mcount) 1)
  have ssize := InputEncoding10.words_length (stack.map recordWord) (1+4*(2*W+2)) (by
    intro w hw
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hw
    exact sbound r hr)
  rw [List.length_map, slen] at ssize
  have heapSize := heapWord_length cfg.heap
  refine ⟨_,⟨mode,stack,mrep,srep,rfl⟩,?_⟩
  simp only [words,List.length_cons,List.length_append,List.length_nil,frame_length]
  change _ ≤ 12*CommonMemory14.bits cfg.heap+2*(cfg.stack.length+1)*(16*W+20)+11
  nlinarith only [msize,ssize,heapSize,Nat.zero_le W]

theorem priced_control_growth {p : Program} {cw ticks : Nat} {a b : Config}
    (run : Runs p cw ticks a b) (A : Nat) (initial : WidthBound A a) :
    WidthBound (A+ticks) b ∧ b.stack.length ≤ a.stack.length+ticks := by
  induction run generalizing A with
  | refl => exact ⟨by simpa using initial,by simp⟩
  | @next a middle b charge rest step _ ih =>
    obtain ⟨raw, localStep, pos, tariff⟩ := priced_step step
    have hWidth := widthBound_mono (rawStep_width localStep initial) (show A+raw≤A+charge by omega)
    obtain ⟨lastWidth,slen⟩ := ih (A+charge) hWidth
    have localStack := rawStep_stack_growth localStep
    exact ⟨by simpa [Nat.add_assoc] using lastWidth,by omega⟩

theorem prefix_config_word {p : Program} {entry : Expr} {cw ticks root : Nat}
    {h : Heap} {a : Config}
    (run : Runs p cw ticks ⟨h,.eval root entry,[]⟩ a) :
    ∃ bits, ConfigWord p entry a bits ∧
      bits.length ≤ 12*(CommonMemory14.bits h+ticks)
        + 2*(ticks+1)*(16*(SIM14.Code.codeWidth p entry+root.size+ticks+4)+20)+11 := by
  have code := CodeInvariant14.reachable_code_valid run
  have initial : WidthBound root.size ⟨h,.eval root entry,[]⟩ := by simp [WidthBound,Mode.width]
  obtain ⟨width, stack⟩ := priced_control_growth run root.size initial
  have stack' : a.stack.length ≤ ticks := by simpa using stack
  obtain ⟨bits, repr, bound⟩ := configWord_of_valid (root.size+ticks) code width
  refine ⟨bits,repr,bound.trans ?_⟩
  have heap := priced_run_heap_bits run
  dsimp only at heap
  have control := Nat.mul_le_mul_right (16*(SIM14.Code.codeWidth p entry+(root.size+ticks)+4)+20)
    (Nat.mul_le_mul_left 2 (Nat.add_le_add_right stack' 1))
  convert Nat.add_le_add_right (Nat.add_le_add (Nat.mul_le_mul_left 12 heap) control) 11 using 1 <;> ring

#print axioms recordWord_injective
#print axioms configWord_unique
#print axioms modeFields_of_valid
#print axioms frameFields_of_valid
#print axioms prefix_config_word
end SmallDiameterColoring.SIM23
