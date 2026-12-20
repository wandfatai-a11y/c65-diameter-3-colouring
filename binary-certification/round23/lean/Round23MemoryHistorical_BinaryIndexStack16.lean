import SmallDiameterColoring.InputEncoding10
import Round23MemoryHistorical_BinaryPairStack16

namespace SmallDiameterColoring.SIM16.BinaryIndexStack

inductive Control where
  | indexStart | copyScan | copyRestore | pointer | choose
  | takeTag | takeBit | skipTag | skipBit | restore | done | fail
  deriving DecidableEq, Fintype, Repr
structure Config where
  control : Control
  input : List Bool
  index : List Bool
  scratch : List Bool
  output : List Bool
  original : List Bool
  deriving DecidableEq, Repr

def step : Config → Option Config
  | ⟨.indexStart,i,k,s,o,b⟩ => some ⟨.copyScan,i,false::k,s,o,b⟩
  | ⟨.copyScan,[],k,s,o,b⟩ => some ⟨.copyRestore,[],k,s,o,b⟩
  | ⟨.copyScan,x::i,k,s,o,b⟩ => some ⟨.copyScan,i,k,x::s,o,b⟩
  | ⟨.copyRestore,i,k,[],o,b⟩ => some ⟨.pointer,i,k,[],o,b⟩
  | ⟨.copyRestore,i,k,x::s,o,b⟩ => some ⟨.copyRestore,x::i,k,s,o,x::b⟩
  | ⟨.pointer,i,[],s,o,b⟩ => some ⟨.fail,i,[],s,o,b⟩
  | ⟨.pointer,i,_::k,s,o,b⟩ => some ⟨.choose,i,k,s,o,b⟩
  | ⟨.choose,[],k,s,o,b⟩ => some ⟨.fail,[],k,s,o,b⟩
  | ⟨.choose,false::i,k,s,o,b⟩ => some ⟨.fail,i,k,s,o,b⟩
  | ⟨.choose,true::i,[],s,o,b⟩ => some ⟨.takeTag,i,[],s,o,b⟩
  | ⟨.choose,true::i,_::k,s,o,b⟩ => some ⟨.skipTag,i,k,s,o,b⟩
  | ⟨.takeTag,[],k,s,o,b⟩ => some ⟨.fail,[],k,s,o,b⟩
  | ⟨.takeTag,false::i,k,s,o,b⟩ => some ⟨.restore,i,k,s,o,b⟩
  | ⟨.takeTag,true::i,k,s,o,b⟩ => some ⟨.takeBit,i,k,s,o,b⟩
  | ⟨.takeBit,[],k,s,o,b⟩ => some ⟨.fail,[],k,s,o,b⟩
  | ⟨.takeBit,x::i,k,s,o,b⟩ => some ⟨.takeTag,i,k,x::s,o,b⟩
  | ⟨.skipTag,[],k,s,o,b⟩ => some ⟨.fail,[],k,s,o,b⟩
  | ⟨.skipTag,false::i,k,s,o,b⟩ => some ⟨.choose,i,k,s,o,b⟩
  | ⟨.skipTag,true::i,k,s,o,b⟩ => some ⟨.skipBit,i,k,s,o,b⟩
  | ⟨.skipBit,[],k,s,o,b⟩ => some ⟨.fail,[],k,s,o,b⟩
  | ⟨.skipBit,_::i,k,s,o,b⟩ => some ⟨.skipTag,i,k,s,o,b⟩
  | ⟨.restore,i,k,[],o,b⟩ => some ⟨.done,i,k,[],o,b⟩
  | ⟨.restore,i,k,x::s,o,b⟩ => some ⟨.restore,i,k,s,x::o,b⟩
  | ⟨.done,_,_,_,_,_⟩ | ⟨.fail,_,_,_,_,_⟩ => none

inductive Steps : Nat → Config → Config → Prop where
  | refl (c) : Steps 0 c c
  | next {n a b c} (h : step a=some b) (tail : Steps n b c) : Steps (n+1) a c
theorem steps_trans {a b c : Config} {n m : Nat} (h : Steps n a b) (t : Steps m b c) : Steps (n+m) a c := by
  induction h with
  | refl => simpa using t
  | next hs ht ih => simpa only [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using Steps.next hs (ih t)

def answer (c : Config) : Option (List Bool) := if c.control=.done then some c.output else none

theorem copy_scan16 (input index saved out original : List Bool) :
    Steps (input.length+1) ⟨.copyScan,input,index,saved,out,original⟩
      ⟨.copyRestore,[],index,input.reverse++saved,out,original⟩ := by
  induction input generalizing saved with
  | nil => exact Steps.next rfl (Steps.refl _)
  | cons x xs ih =>
    have all := Steps.next (rfl : step ⟨.copyScan,x::xs,index,saved,out,original⟩=
      some ⟨.copyScan,xs,index,x::saved,out,original⟩) (ih (x::saved))
    simpa only [List.length_cons,List.reverse_cons,List.append_assoc,List.cons_append,List.nil_append] using all

theorem copy_restore16 (input index saved out original : List Bool) :
    Steps (saved.length+1) ⟨.copyRestore,input,index,saved,out,original⟩
      ⟨.pointer,saved.reverse++input,index,[],out,saved.reverse++original⟩ := by
  induction saved generalizing input original with
  | nil => exact Steps.next rfl (Steps.refl _)
  | cons x xs ih =>
    have all := Steps.next (rfl : step ⟨.copyRestore,input,index,x::xs,out,original⟩=
      some ⟨.copyRestore,x::input,index,xs,out,x::original⟩) (ih (x::input) (x::original))
    simpa only [List.length_cons,List.reverse_cons,List.append_assoc,List.cons_append,List.nil_append] using all

theorem copy16 (input index : List Bool) :
    Steps (2*input.length+2) ⟨.copyScan,input,index,[],[],[]⟩ ⟨.pointer,input,index,[],[],input⟩ := by
  have first := copy_scan16 input index [] [] []
  have last := copy_restore16 [] index input.reverse [] []
  simp only [List.append_nil,List.reverse_reverse] at first last
  have all := steps_trans first last
  convert all using 1 <;> simp only [List.length_reverse] <;> omega

theorem skip_frame16 (word tail index saved out original : List Bool) :
    Steps (2*word.length+1)
      ⟨.skipTag,BinaryEquality10.frame word++tail,index,saved,out,original⟩
      ⟨.choose,tail,index,saved,out,original⟩ := by
  induction word with
  | nil => exact Steps.next rfl (Steps.refl _)
  | cons x xs ih =>
    have t := Steps.next (rfl : step ⟨.skipBit,x::(BinaryEquality10.frame xs++tail),index,saved,out,original⟩=
      some ⟨.skipTag,BinaryEquality10.frame xs++tail,index,saved,out,original⟩) ih
    have all := Steps.next (rfl : step ⟨.skipTag,BinaryEquality10.frame (x::xs)++tail,index,saved,out,original⟩=
      some ⟨.skipBit,x::(BinaryEquality10.frame xs++tail),index,saved,out,original⟩) t
    convert all using 1 <;> simp only [List.length_cons] <;> omega

theorem take_frame16 (word tail index saved out original : List Bool) :
    Steps (2*word.length+1)
      ⟨.takeTag,BinaryEquality10.frame word++tail,index,saved,out,original⟩
      ⟨.restore,tail,index,word.reverse++saved,out,original⟩ := by
  induction word generalizing saved with
  | nil => exact Steps.next rfl (Steps.refl _)
  | cons x xs ih =>
    -- The frame marker is discarded, unlike the data bit.
    have all := Steps.next (rfl : step ⟨.takeTag,BinaryEquality10.frame (x::xs)++tail,index,saved,out,original⟩=
      some ⟨.takeBit,x::(BinaryEquality10.frame xs++tail),index,saved,out,original⟩)
      (Steps.next rfl (ih (x::saved)))
    convert all using 1 <;> simp only [List.length_cons,List.reverse_cons,List.append_assoc,List.cons_append,List.nil_append] <;> omega

theorem restore16 (input index saved out original : List Bool) :
    Steps (saved.length+1) ⟨.restore,input,index,saved,out,original⟩
      ⟨.done,input,index,[],saved.reverse++out,original⟩ := by
  induction saved generalizing out with
  | nil => exact Steps.next rfl (Steps.refl _)
  | cons x xs ih =>
    have all := Steps.next (rfl : step ⟨.restore,input,index,x::xs,out,original⟩=
      some ⟨.restore,input,index,xs,x::out,original⟩) (ih (x::out))
    simpa only [List.length_cons,List.reverse_cons,List.append_assoc,List.cons_append,List.nil_append] using all

theorem read_core16 (words : List (List Bool)) (k : Nat) (backup : List Bool) :
    ∃ t final, Steps t ⟨.choose,InputEncoding10.words words,List.replicate k false,[],[],backup⟩ final ∧
      step final=none ∧ answer final=words[k]? ∧ final.original=backup ∧
      t≤3*(InputEncoding10.words words).length+2 := by
  induction words generalizing k with
  | nil =>
    refine ⟨1,⟨.fail,[],List.replicate k false,[],[],backup⟩,Steps.next ?_ (Steps.refl _),rfl,?_,rfl,?_⟩
    · cases k <;> rfl
    · simp [answer]
    · simp [InputEncoding10.words]
  | cons word words ih =>
    cases k with
    | zero =>
      have scan := take_frame16 word (InputEncoding10.words words) [] [] [] backup
      simp only [List.append_nil] at scan
      have restore := restore16 (InputEncoding10.words words) [] word.reverse [] backup
      simp only [List.append_nil,List.reverse_reverse] at restore
      have first : step ⟨.choose,InputEncoding10.words (word::words),[],[],[],backup⟩=
          some ⟨.takeTag,BinaryEquality10.frame word++InputEncoding10.words words,[],[],[],backup⟩ := rfl
      have all := Steps.next first (steps_trans scan restore)
      refine ⟨_,_,all,rfl,?_,rfl,?_⟩
      · simp [answer]
      · simp only [InputEncoding10.words,List.length_cons,List.length_append,BinaryEquality10.frame_length,List.length_reverse]
        omega
    | succ k =>
      obtain ⟨t,final,run,halt,result,preserved,bound⟩ := ih k
      have skip := skip_frame16 word (InputEncoding10.words words) (List.replicate k false) [] [] backup
      have first : step ⟨.choose,InputEncoding10.words (word::words),List.replicate (k+1) false,[],[],backup⟩=
          some ⟨.skipTag,BinaryEquality10.frame word++InputEncoding10.words words,List.replicate k false,[],[],backup⟩ := by
        simp only [InputEncoding10.words,List.replicate_succ,step]
      have all := Steps.next first (steps_trans skip run)
      refine ⟨_,final,all,halt,?_,preserved,?_⟩
      · simpa only [List.getElem?_cons_succ] using result
      · simp only [InputEncoding10.words,List.length_cons,List.length_append,BinaryEquality10.frame_length]
        omega

theorem read_index16 (words : List (List Bool)) (k : Nat) :
    ∃ t final, Steps t ⟨.indexStart,InputEncoding10.words words,List.replicate k false,[],[],[]⟩ final ∧
      step final=none ∧ answer final=words[k]? ∧ final.original=InputEncoding10.words words ∧
      t≤5*(InputEncoding10.words words).length+6 := by
  let input := InputEncoding10.words words
  obtain ⟨t,final,run,halt,result,preserved,bound⟩ := read_core16 words k input
  have cloned := copy16 input (false::List.replicate k false)
  have enter : step ⟨.pointer,input,false::List.replicate k false,[],[],input⟩=
      some ⟨.choose,input,List.replicate k false,[],[],input⟩ := rfl
  have first : step ⟨.indexStart,input,List.replicate k false,[],[],[]⟩=
      some ⟨.copyScan,input,false::List.replicate k false,[],[],[]⟩ := rfl
  have all := Steps.next first (steps_trans cloned (Steps.next enter run))
  exact ⟨_,final,all,halt,result,preserved,by dsimp only [input] at *; omega⟩

theorem read_pointer16 (words : List (List Bool)) (p : Nat) :
    ∃ t final, Steps t ⟨.copyScan,InputEncoding10.words words,List.replicate p false,[],[],[]⟩ final ∧
      step final=none ∧ answer final=(match p with | 0 => none | k+1 => words[k]?) ∧
      final.original=InputEncoding10.words words ∧ t≤5*(InputEncoding10.words words).length+5 := by
  let input := InputEncoding10.words words
  cases p with
  | zero =>
    have cloned := copy16 input []
    have last := Steps.next (rfl : step ⟨.pointer,input,[],[],[],input⟩=some ⟨.fail,input,[],[],[],input⟩) (Steps.refl _)
    have all := steps_trans cloned last
    exact ⟨_,_,all,rfl,rfl,rfl,by dsimp only [input]; omega⟩
  | succ p =>
    obtain ⟨t,final,run,halt,result,preserved,bound⟩ := read_core16 words p input
    have cloned := copy16 input (false::List.replicate p false)
    have enter : step ⟨.pointer,input,false::List.replicate p false,[],[],input⟩=
        some ⟨.choose,input,List.replicate p false,[],[],input⟩ := rfl
    have all := steps_trans cloned (Steps.next enter run)
    refine ⟨2*input.length+2+(t+1),final,?_,halt,result,preserved,?_⟩
    · simpa only [List.replicate_succ] using all
    · dsimp only [input] at *; omega

theorem halt_control16 (c : Config) (h : step c=none) : c.control=.done ∨ c.control=.fail := by
  rcases c with ⟨ctrl,i,k,s,o,b⟩
  cases ctrl with
  | indexStart => simp [step] at h
  | copyScan => cases i <;> simp [step] at h
  | copyRestore => cases s <;> simp [step] at h
  | pointer => cases k <;> simp [step] at h
  | choose => cases i with
    | nil => simp [step] at h
    | cons x xs => cases x <;> cases k <;> simp [step] at h
  | takeTag => cases i with
    | nil => simp [step] at h
    | cons x xs => cases x <;> simp [step] at h
  | takeBit => cases i <;> simp [step] at h
  | skipTag => cases i with
    | nil => simp [step] at h
    | cons x xs => cases x <;> simp [step] at h
  | skipBit => cases i <;> simp [step] at h
  | restore => cases s <;> simp [step] at h
  | done => exact Or.inl rfl
  | fail => exact Or.inr rfl

def storage (c : Config) : Nat := c.input.length+c.index.length+c.scratch.length+c.output.length+c.original.length

theorem step_storage16 (c next : Config) (h : step c=some next) : storage next≤storage c+2 := by
  rcases c with ⟨ctrl,i,k,s,o,b⟩
  cases ctrl with
  | indexStart => cases h; simp only [storage,List.length_cons]; omega
  | copyScan => cases i <;> cases h <;> simp only [storage,List.length_nil,List.length_cons] <;> omega
  | copyRestore => cases s <;> cases h <;> simp only [storage,List.length_nil,List.length_cons] <;> omega
  | pointer => cases k <;> cases h <;> simp only [storage,List.length_nil,List.length_cons] <;> omega
  | choose => cases i with
    | nil => cases h; simp [storage]
    | cons x xs => cases x <;> cases k <;> cases h <;> simp only [storage,List.length_nil,List.length_cons] <;> omega
  | takeTag => cases i with
    | nil => cases h; simp [storage]
    | cons x xs => cases x <;> cases h <;> simp only [storage,List.length_nil,List.length_cons] <;> omega
  | takeBit => cases i <;> cases h <;> simp only [storage,List.length_nil,List.length_cons] <;> omega
  | skipTag => cases i with
    | nil => cases h; simp [storage]
    | cons x xs => cases x <;> cases h <;> simp only [storage,List.length_nil,List.length_cons] <;> omega
  | skipBit => cases i <;> cases h <;> simp only [storage,List.length_nil,List.length_cons] <;> omega
  | restore => cases s <;> cases h <;> simp only [storage,List.length_nil,List.length_cons] <;> omega
  | done => simp [step] at h
  | fail => simp [step] at h

theorem steps_storage16 {n : Nat} {c final : Config} (h : Steps n c final) : storage final≤storage c+2*n := by
  induction h with
  | refl => omega
  | next hs ht ih => have first := step_storage16 _ _ hs; omega

private theorem prefix_le16 {a b c : Config} {m n : Nat}
    (preRun : Steps m a b) (full : Steps n a c) (halt : step c=none) : m≤n := by
  induction preRun generalizing n with
  | refl => omega
  | next hs ht ih =>
    cases full with
    | refl => rw [halt] at hs; contradiction
    | next other tail =>
      have same := Option.some.inj (hs.symm.trans other)
      cases same
      have shorter := ih tail
      omega

theorem read_index_space16 (words : List (List Bool)) (k : Nat) :
    ∀ n middle, Steps n ⟨.indexStart,InputEncoding10.words words,List.replicate k false,[],[],[]⟩ middle →
      storage middle≤11*(InputEncoding10.words words).length+k+12 := by
  obtain ⟨t,final,run,halt,result,preserved,bound⟩ := read_index16 words k
  intro n middle preRun
  have leTime := prefix_le16 preRun run halt
  have space := steps_storage16 preRun
  simp only [storage,List.length_nil,List.length_replicate,Nat.add_zero] at space
  dsimp only [storage]
  omega

end SmallDiameterColoring.SIM16.BinaryIndexStack
