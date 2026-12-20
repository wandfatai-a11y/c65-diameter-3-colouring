import Round23MemoryHistorical_BinaryIndexStack16

namespace SmallDiameterColoring.SIM16.BinaryAllocateStack

inductive Control where
  | header | tag | bit | appendHeader | cell | restore | done | fail
  deriving DecidableEq, Fintype, Repr
structure Config where
  control : Control
  input : List Bool
  cell : List Bool
  scratch : List Bool
  output : List Bool
  address : List Bool
  deriving DecidableEq, Repr

def step : Config → Option Config
  | ⟨.header,[],c,s,o,a⟩ => some ⟨.fail,[],c,s,o,a⟩
  | ⟨.header,false::i,c,s,o,a⟩ => some ⟨.appendHeader,i,c,s,o,a⟩
  | ⟨.header,true::i,c,s,o,a⟩ => some ⟨.tag,i,c,true::s,o,false::a⟩
  | ⟨.tag,[],c,s,o,a⟩ => some ⟨.fail,[],c,s,o,a⟩
  | ⟨.tag,false::i,c,s,o,a⟩ => some ⟨.header,i,c,false::s,o,a⟩
  | ⟨.tag,true::i,c,s,o,a⟩ => some ⟨.bit,i,c,true::s,o,a⟩
  | ⟨.bit,[],c,s,o,a⟩ => some ⟨.fail,[],c,s,o,a⟩
  | ⟨.bit,b::i,c,s,o,a⟩ => some ⟨.tag,i,c,b::s,o,a⟩
  | ⟨.appendHeader,i,c,s,o,a⟩ => some ⟨.cell,i,c,true::s,o,false::a⟩
  | ⟨.cell,i,[],s,o,a⟩ => some ⟨.restore,i,[],false::false::s,o,a⟩
  | ⟨.cell,i,b::c,s,o,a⟩ => some ⟨.cell,i,c,b::true::s,o,a⟩
  | ⟨.restore,i,c,[],o,a⟩ => some ⟨.done,i,c,[],o,a⟩
  | ⟨.restore,i,c,b::s,o,a⟩ => some ⟨.restore,i,c,s,b::o,a⟩
  | ⟨.done,_,_,_,_,_⟩ | ⟨.fail,_,_,_,_,_⟩ => none

inductive Steps : Nat → Config → Config → Prop where
  | refl (c) : Steps 0 c c
  | next {n a b c} (h : step a=some b) (tail : Steps n b c) : Steps (n+1) a c
theorem steps_trans {a b c : Config} {n m : Nat} (h : Steps n a b) (t : Steps m b c) : Steps (n+m) a c := by
  induction h with
  | refl => simpa using t
  | next hs ht ih => simpa only [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using Steps.next hs (ih t)

def heapPrefix : List (List Bool) → List Bool
  | [] => []
  | w::ws => true::(BinaryEquality10.frame w++heapPrefix ws)

theorem heap_encoding16 (ws : List (List Bool)) :
    InputEncoding10.words ws=heapPrefix ws++[false] := by
  induction ws with
  | nil => rfl
  | cons w ws ih => simp [InputEncoding10.words,heapPrefix,ih,List.append_assoc]

theorem scan_frame16 (w tail c s o a : List Bool) :
    Steps (2*w.length+1) ⟨.tag,BinaryEquality10.frame w++tail,c,s,o,a⟩
      ⟨.header,tail,c,(BinaryEquality10.frame w).reverse++s,o,a⟩ := by
  induction w generalizing s with
  | nil => exact Steps.next rfl (Steps.refl _)
  | cons b bs ih =>
    have run := Steps.next (rfl : step ⟨.tag,BinaryEquality10.frame (b::bs)++tail,c,s,o,a⟩=
      some ⟨.bit,b::(BinaryEquality10.frame bs++tail),c,true::s,o,a⟩)
      (Steps.next rfl (ih (b::true::s)))
    convert run using 1 <;> simp [BinaryEquality10.frame,List.reverse_cons,List.append_assoc] <;> omega

theorem scan_heap16 (ws : List (List Bool)) (c s o a : List Bool) :
    Steps (heapPrefix ws |>.length |>.succ)
      ⟨.header,InputEncoding10.words ws,c,s,o,a⟩
      ⟨.appendHeader,[],c,(heapPrefix ws).reverse++s,o,List.replicate ws.length false++a⟩ := by
  induction ws generalizing s a with
  | nil => exact Steps.next rfl (Steps.refl _)
  | cons w ws ih =>
    have first := Steps.next (rfl : step ⟨.header,InputEncoding10.words (w::ws),c,s,o,a⟩=
      some ⟨.tag,BinaryEquality10.frame w++InputEncoding10.words ws,c,true::s,o,false::a⟩)
      (scan_frame16 w (InputEncoding10.words ws) c (true::s) o (false::a))
    have run := steps_trans first (ih ((BinaryEquality10.frame w).reverse++true::s) (false::a))
    convert run using 1 <;>
      simp [heapPrefix,BinaryEquality10.frame_length,List.reverse_cons,List.reverse_append,
        List.append_assoc,List.replicate_succ,List.replicate_add] <;> try omega
    have shift : ∀ n, false::(List.replicate n false++a)=List.replicate n false++false::a := by
      intro n
      induction n with
      | zero => rfl
      | succ n ih => simpa only [List.replicate_succ,List.cons_append] using congrArg (List.cons false) ih
    exact shift ws.length

theorem emit_cell16 (c i s o a : List Bool) :
    Steps (c.length+1) ⟨.cell,i,c,s,o,a⟩
      ⟨.restore,i,[],(BinaryEquality10.frame c++[false]).reverse++s,o,a⟩ := by
  induction c generalizing s with
  | nil => exact Steps.next rfl (Steps.refl _)
  | cons b bs ih =>
    have run := Steps.next (rfl : step ⟨.cell,i,b::bs,s,o,a⟩=some ⟨.cell,i,bs,b::true::s,o,a⟩)
      (ih (b::true::s))
    simpa [BinaryEquality10.frame,List.reverse_cons,List.append_assoc] using run

theorem restore16 (i c s o a : List Bool) :
    Steps (s.length+1) ⟨.restore,i,c,s,o,a⟩ ⟨.done,i,c,[],s.reverse++o,a⟩ := by
  induction s generalizing o with
  | nil => exact Steps.next rfl (Steps.refl _)
  | cons b bs ih =>
    have run := Steps.next (rfl : step ⟨.restore,i,c,b::bs,o,a⟩=some ⟨.restore,i,c,bs,b::o,a⟩) (ih (b::o))
    simpa only [List.length_cons,List.reverse_cons,List.append_assoc,List.cons_append,List.nil_append] using run

theorem heapPrefix_append16 (ws : List (List Bool)) (w : List Bool) :
    heapPrefix (ws++[w])=heapPrefix ws++(true::BinaryEquality10.frame w) := by
  induction ws with
  | nil => simp [heapPrefix]
  | cons v vs ih => simp [heapPrefix,ih,List.append_assoc]

theorem allocate16 (ws : List (List Bool)) (w : List Bool) :
    Steps (2*(InputEncoding10.words ws).length+3*w.length+5)
      ⟨.header,InputEncoding10.words ws,w,[],[],[]⟩
      ⟨.done,[],[],[],InputEncoding10.words (ws++[w]),List.replicate (ws.length+1) false⟩ := by
  have scan := scan_heap16 ws w [] [] []
  have emit := Steps.next (rfl : step
      ⟨.appendHeader,[],w,(heapPrefix ws).reverse++[],[],List.replicate ws.length false++[]⟩=
      some ⟨.cell,[],w,true::((heapPrefix ws).reverse++[]),[],false::(List.replicate ws.length false++[])⟩)
    (emit_cell16 w [] (true::((heapPrefix ws).reverse++[])) [] (false::(List.replicate ws.length false++[])))
  have both := steps_trans scan emit
  have run := steps_trans both (restore16 [] []
    ((BinaryEquality10.frame w++[false]).reverse++true::((heapPrefix ws).reverse++[]))
    [] (false::(List.replicate ws.length false++[])))
  convert run using 1 <;>
    simp [heap_encoding16,BinaryEquality10.frame_length,heapPrefix_append16,List.reverse_append,
      List.reverse_cons,List.append_assoc,List.replicate_succ] <;> omega

def storage (c : Config) := c.input.length+c.cell.length+c.scratch.length+c.output.length+c.address.length
theorem step_storage16 (c final : Config) (h : step c=some final) : storage final≤storage c+3 := by
  rcases c with ⟨control,i,c,s,o,a⟩
  cases control with
  | header => cases i with
    | nil => cases h; simp [storage]
    | cons b bs => cases b <;> cases h <;> simp only [storage,List.length_cons] <;> omega
  | tag => cases i with
    | nil => cases h; simp [storage]
    | cons b bs => cases b <;> cases h <;> simp only [storage,List.length_cons] <;> omega
  | bit => cases i <;> cases h <;> simp only [storage,List.length_nil,List.length_cons] <;> omega
  | appendHeader => cases h; simp only [storage,List.length_cons]; omega
  | cell => cases c <;> cases h <;> simp only [storage,List.length_nil,List.length_cons] <;> omega
  | restore => cases s <;> cases h <;> simp only [storage,List.length_nil,List.length_cons] <;> omega
  | done => simp [step] at h
  | fail => simp [step] at h

theorem steps_storage16 {n : Nat} {c final : Config} (h : Steps n c final) : storage final≤storage c+3*n := by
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

theorem allocate_space16 (words : List (List Bool)) (w : List Bool) :
    ∀ n middle, Steps n ⟨.header,InputEncoding10.words words,w,[],[],[]⟩ middle →
      storage middle≤7*(InputEncoding10.words words).length+10*w.length+15 := by
  intro n middle preRun
  have leTime := prefix_le16 preRun (allocate16 words w) rfl
  have space := steps_storage16 preRun
  simp only [storage,List.length_nil,Nat.add_zero] at space
  dsimp only [storage]
  omega

theorem allocation_address16 (words : List (List Bool)) (w : List Bool) :
    (words++[w])[words.length]?=some w := by simp

theorem address_length16 (words : List (List Bool)) : words.length+1≤(InputEncoding10.words words).length := by
  induction words with
  | nil => simp [InputEncoding10.words]
  | cons w ws ih =>
    simp only [InputEncoding10.words,List.length_cons,List.length_append,BinaryEquality10.frame_length]
    omega

end SmallDiameterColoring.SIM16.BinaryAllocateStack
