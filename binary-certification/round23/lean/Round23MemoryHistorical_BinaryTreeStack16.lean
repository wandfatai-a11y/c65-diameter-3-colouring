import SmallDiameterColoring.BinaryInput16

namespace SmallDiameterColoring.SIM16.BinaryTreeStack
open SIM14 BinaryInput

-- A finite-control, four-Boolean-stack parser for exactly valueBits.
-- pending is a unary stack of outstanding nodes, not a natural register.
inductive Control where
  | enterPair | scan | tag | natTag | natBit | restore | done | fail
  deriving DecidableEq, Fintype, Repr

structure Config where
  control : Control
  input : List Bool
  pending : List Bool
  scratch : List Bool
  output : List Bool
  deriving DecidableEq, Repr

def step : Config → Option Config
  | ⟨.enterPair,[],p,s,o⟩ => some ⟨.fail,[],p,s,o⟩
  | ⟨.enterPair,false::i,p,s,o⟩ => some ⟨.fail,i,p,s,o⟩
  | ⟨.enterPair,true::i,p,s,o⟩ => some ⟨.scan,i,false::p,s,o⟩
  | ⟨.scan,i,[],s,o⟩ => some ⟨.restore,i,[],s,o⟩
  | ⟨.scan,[],p::ps,s,o⟩ => some ⟨.fail,[],p::ps,s,o⟩
  | ⟨.scan,false::i,p::ps,s,o⟩ => some ⟨.tag,i,p::ps,false::s,o⟩
  | ⟨.scan,true::i,p::ps,s,o⟩ => some ⟨.scan,i,false::p::ps,true::s,o⟩
  | ⟨.tag,[],p,s,o⟩ => some ⟨.fail,[],p,s,o⟩
  | ⟨.tag,false::i,p,s,o⟩ => some ⟨.scan,i,p.tail,false::s,o⟩
  | ⟨.tag,true::i,p,s,o⟩ => some ⟨.natTag,i,p,true::s,o⟩
  | ⟨.natTag,[],p,s,o⟩ => some ⟨.fail,[],p,s,o⟩
  | ⟨.natTag,false::i,p,s,o⟩ => some ⟨.scan,i,p.tail,false::s,o⟩
  | ⟨.natTag,true::i,p,s,o⟩ => some ⟨.natBit,i,p,true::s,o⟩
  | ⟨.natBit,[],p,s,o⟩ => some ⟨.fail,[],p,s,o⟩
  | ⟨.natBit,b::i,p,s,o⟩ => some ⟨.natTag,i,p,b::s,o⟩
  | ⟨.restore,i,p,[],o⟩ => some ⟨.done,i,p,[],o⟩
  | ⟨.restore,i,p,b::s,o⟩ => some ⟨.restore,i,p,s,b::o⟩
  | ⟨.done,_,_,_,_⟩ | ⟨.fail,_,_,_,_⟩ => none

inductive Steps : Nat → Config → Config → Prop where
  | refl (c) : Steps 0 c c
  | next {n a b c} (h : step a=some b) (tail : Steps n b c) : Steps (n+1) a c

theorem steps_trans {a b c : Config} {n m : Nat} (h : Steps n a b) (t : Steps m b c) :
    Steps (n+m) a c := by
  induction h with
  | refl => simpa using t
  | next hs ht ih => simpa only [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using Steps.next hs (ih t)

theorem deterministic (a b c : Config) (hb : step a=some b) (hc : step a=some c) : b=c :=
  Option.some.inj (hb.symm.trans hc)

theorem scan_frame16 (bits tail pending saved out : List Bool) :
    Steps (BinaryEquality10.frame bits).length
      ⟨.natTag,BinaryEquality10.frame bits++tail,false::pending,saved,out⟩
      ⟨.scan,tail,pending,(BinaryEquality10.frame bits).reverse++saved,out⟩ := by
  induction bits generalizing saved with
  | nil => exact Steps.next rfl (Steps.refl _)
  | cons b bs ih =>
    have t := Steps.next (rfl : step ⟨.natBit,b::(BinaryEquality10.frame bs++tail),false::pending,true::saved,out⟩=
      some ⟨.natTag,BinaryEquality10.frame bs++tail,false::pending,b::true::saved,out⟩) (ih (b::true::saved))
    have r := Steps.next (rfl : step ⟨.natTag,BinaryEquality10.frame (b::bs)++tail,false::pending,saved,out⟩=
      some ⟨.natBit,b::(BinaryEquality10.frame bs++tail),false::pending,true::saved,out⟩) t
    simpa only [BinaryEquality10.frame,List.length_cons,List.reverse_cons,List.append_assoc,List.cons_append,List.nil_append] using r

theorem scan_value16 (v : Value) (tail pending saved out : List Bool) :
    Steps (valueBits v).length ⟨.scan,valueBits v++tail,false::pending,saved,out⟩
      ⟨.scan,tail,pending,(valueBits v).reverse++saved,out⟩ := by
  induction v generalizing tail pending saved with
  | nil => exact Steps.next rfl (Steps.next rfl (Steps.refl _))
  | nat n =>
    have f := scan_frame16 n.bits tail pending (true::false::saved) out
    have r := Steps.next (rfl : step ⟨.tag,true::(BinaryEquality10.frame n.bits++tail),false::pending,false::saved,out⟩=
      some ⟨.natTag,BinaryEquality10.frame n.bits++tail,false::pending,true::false::saved,out⟩) f
    have all := Steps.next (rfl : step ⟨.scan,valueBits (.nat n)++tail,false::pending,saved,out⟩=
      some ⟨.tag,true::(BinaryEquality10.frame n.bits++tail),false::pending,false::saved,out⟩) r
    simpa only [valueBits,List.length_cons,List.reverse_cons,List.append_assoc,List.cons_append,List.nil_append] using all
  | pair a b ia ib =>
    have left := ia (valueBits b++tail) (false::pending) (true::saved)
    have right := ib tail pending ((valueBits a).reverse++true::saved)
    have both := steps_trans left right
    have first : step ⟨.scan,valueBits (.pair a b)++tail,false::pending,saved,out⟩=
        some ⟨.scan,valueBits a++(valueBits b++tail),false::false::pending,true::saved,out⟩ := by
      simp only [valueBits,List.cons_append,List.append_assoc,step]
    have all := Steps.next first both
    simpa only [valueBits,List.length_cons,List.length_append,List.reverse_cons,List.reverse_append,
      List.append_assoc,List.cons_append,List.nil_append,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using all

theorem restore16 (input pending saved out : List Bool) :
    Steps (saved.length+1) ⟨.restore,input,pending,saved,out⟩
      ⟨.done,input,pending,[],saved.reverse++out⟩ := by
  induction saved generalizing out with
  | nil => exact Steps.next rfl (Steps.refl _)
  | cons b bs ih =>
    have all := Steps.next (rfl : step ⟨.restore,input,pending,b::bs,out⟩=
      some ⟨.restore,input,pending,bs,b::out⟩) (ih (b::out))
    simpa only [List.length_cons,List.reverse_cons,List.append_assoc,List.cons_append,List.nil_append] using all

theorem parse_value16 (v : Value) (tail : List Bool) :
    Steps (2*(valueBits v).length+2) ⟨.scan,valueBits v++tail,[false],[],[]⟩
      ⟨.done,tail,[],[],valueBits v⟩ := by
  have scan := scan_value16 v tail [] [] []
  simp only [List.append_nil] at scan
  have emptyPending : step ⟨.scan,tail,[],(valueBits v).reverse,[]⟩=
      some ⟨.restore,tail,[],(valueBits v).reverse,[]⟩ := by
    cases tail with
    | nil => rfl
    | cons b bs => cases b <;> rfl
  have finish := Steps.next emptyPending (restore16 tail [] (valueBits v).reverse [])
  have all := steps_trans scan finish
  convert all using 1 <;> simp only [List.append_nil,List.length_reverse,List.reverse_reverse] <;> omega

theorem parsed_halts16 (v : Value) (tail : List Bool) : step ⟨.done,tail,[],[],valueBits v⟩=none := rfl

theorem project_pair16 (a b : Value) :
    Steps (2*(valueBits a).length+3) ⟨.enterPair,valueBits (.pair a b),[],[],[]⟩
      ⟨.done,valueBits b,[],[],valueBits a⟩ := by
  have all := Steps.next (rfl : step ⟨.enterPair,valueBits (.pair a b),[],[],[]⟩=
    some ⟨.scan,valueBits a++valueBits b,[false],[],[]⟩) (parse_value16 a (valueBits b))
  convert all using 1 <;> omega

def storage (c : Config) : Nat := c.input.length+c.pending.length+c.scratch.length+c.output.length

theorem step_storage16 (c next : Config) (h : step c=some next) : storage next≤storage c+2 := by
  rcases c with ⟨ctrl,i,p,s,o⟩
  cases ctrl with
  | enterPair => cases i with
    | nil => cases h; simp [storage]
    | cons b bs => cases b <;> cases h <;> simp only [storage,List.length_cons,List.length_nil] <;> omega
  | scan =>
    cases p with
    | nil => cases i with
      | nil => cases h; simp [storage]
      | cons b bs => cases b <;> cases h <;> simp [storage]
    | cons x xs => cases i with
      | nil => cases h; simp [storage]
      | cons b bs => cases b <;> cases h <;> simp only [storage,List.length_cons,List.length_nil] <;> omega
  | tag => cases i with
    | nil => cases h; simp [storage]
    | cons b bs => cases b <;> cases h <;> cases p <;> simp only [storage,List.length_cons,List.length_nil,List.tail_cons,List.tail_nil] <;> omega
  | natTag => cases i with
    | nil => cases h; simp [storage]
    | cons b bs => cases b <;> cases h <;> cases p <;> simp only [storage,List.length_cons,List.length_nil,List.tail_cons,List.tail_nil] <;> omega
  | natBit => cases i <;> cases h <;> simp only [storage,List.length_cons,List.length_nil] <;> omega
  | restore => cases s <;> cases h <;> simp only [storage,List.length_cons,List.length_nil] <;> omega
  | done => simp [step] at h
  | fail => simp [step] at h

theorem steps_storage16 {n : Nat} {c next : Config} (h : Steps n c next) : storage next≤storage c+2*n := by
  induction h with
  | refl => omega
  | next hs ht ih => have bound := step_storage16 _ _ hs; omega

end SmallDiameterColoring.SIM16.BinaryTreeStack
