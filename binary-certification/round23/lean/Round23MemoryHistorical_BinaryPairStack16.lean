import Round23MemoryHistorical_BinaryTreeStack16

namespace SmallDiameterColoring.SIM16.BinaryPairStack
open SIM14 BinaryInput

inductive Control where
  | rightScan | rightRestore | leftScan | leftRestore | copyScan | copyRestore | done
  deriving DecidableEq, Fintype, Repr
structure Config where
  control : Control
  left : List Bool
  right : List Bool
  scratch : List Bool
  output : List Bool
  deriving DecidableEq, Repr

def step : Config → Option Config
  | ⟨.rightScan,a,[],s,o⟩ => some ⟨.rightRestore,a,[],s,o⟩
  | ⟨.rightScan,a,b::bs,s,o⟩ => some ⟨.rightScan,a,bs,b::s,o⟩
  | ⟨.rightRestore,a,b,[],o⟩ => some ⟨.leftScan,a,b,[],o⟩
  | ⟨.rightRestore,a,b,x::s,o⟩ => some ⟨.rightRestore,a,x::b,s,x::o⟩
  | ⟨.leftScan,[],b,s,o⟩ => some ⟨.leftRestore,[],b,s,o⟩
  | ⟨.leftScan,x::a,b,s,o⟩ => some ⟨.leftScan,a,b,x::s,o⟩
  | ⟨.leftRestore,a,b,[],o⟩ => some ⟨.done,a,b,[],true::o⟩
  | ⟨.leftRestore,a,b,x::s,o⟩ => some ⟨.leftRestore,x::a,b,s,x::o⟩
  | ⟨.copyScan,[],b,s,o⟩ => some ⟨.copyRestore,[],b,s,o⟩
  | ⟨.copyScan,x::a,b,s,o⟩ => some ⟨.copyScan,a,b,x::s,o⟩
  | ⟨.copyRestore,a,b,[],o⟩ => some ⟨.done,a,b,[],o⟩
  | ⟨.copyRestore,a,b,x::s,o⟩ => some ⟨.copyRestore,x::a,b,s,x::o⟩
  | ⟨.done,_,_,_,_⟩ => none

inductive Steps : Nat → Config → Config → Prop where
  | refl (c) : Steps 0 c c
  | next {n a b c} (h : step a=some b) (tail : Steps n b c) : Steps (n+1) a c

theorem steps_trans {a b c : Config} {n m : Nat} (h : Steps n a b) (t : Steps m b c) : Steps (n+m) a c := by
  induction h with
  | refl => simpa using t
  | next hs ht ih => simpa only [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using Steps.next hs (ih t)

theorem scan_right16 (a b saved out : List Bool) :
    Steps (b.length+1) ⟨.rightScan,a,b,saved,out⟩ ⟨.rightRestore,a,[],b.reverse++saved,out⟩ := by
  induction b generalizing saved with
  | nil => exact Steps.next rfl (Steps.refl _)
  | cons x xs ih =>
    have all := Steps.next (rfl : step ⟨.rightScan,a,x::xs,saved,out⟩=some ⟨.rightScan,a,xs,x::saved,out⟩) (ih (x::saved))
    simpa only [List.length_cons,List.reverse_cons,List.append_assoc,List.cons_append,List.nil_append] using all

theorem restore_right16 (a b saved out : List Bool) :
    Steps (saved.length+1) ⟨.rightRestore,a,b,saved,out⟩
      ⟨.leftScan,a,saved.reverse++b,[],saved.reverse++out⟩ := by
  induction saved generalizing b out with
  | nil => exact Steps.next rfl (Steps.refl _)
  | cons x xs ih =>
    have all := Steps.next (rfl : step ⟨.rightRestore,a,b,x::xs,out⟩=some ⟨.rightRestore,a,x::b,xs,x::out⟩) (ih (x::b) (x::out))
    simpa only [List.length_cons,List.reverse_cons,List.append_assoc,List.cons_append,List.nil_append] using all

theorem scan_left16 (a b saved out : List Bool) :
    Steps (a.length+1) ⟨.leftScan,a,b,saved,out⟩ ⟨.leftRestore,[],b,a.reverse++saved,out⟩ := by
  induction a generalizing saved with
  | nil => exact Steps.next rfl (Steps.refl _)
  | cons x xs ih =>
    have all := Steps.next (rfl : step ⟨.leftScan,x::xs,b,saved,out⟩=some ⟨.leftScan,xs,b,x::saved,out⟩) (ih (x::saved))
    simpa only [List.length_cons,List.reverse_cons,List.append_assoc,List.cons_append,List.nil_append] using all

theorem restore_left16 (a b saved out : List Bool) :
    Steps (saved.length+1) ⟨.leftRestore,a,b,saved,out⟩
      ⟨.done,saved.reverse++a,b,[],true::(saved.reverse++out)⟩ := by
  induction saved generalizing a out with
  | nil => exact Steps.next rfl (Steps.refl _)
  | cons x xs ih =>
    have all := Steps.next (rfl : step ⟨.leftRestore,a,b,x::xs,out⟩=some ⟨.leftRestore,x::a,b,xs,x::out⟩) (ih (x::a) (x::out))
    simpa only [List.length_cons,List.reverse_cons,List.append_assoc,List.cons_append,List.nil_append] using all

theorem pair_execution16 (a b : List Bool) :
    Steps (2*a.length+2*b.length+4) ⟨.rightScan,a,b,[],[]⟩ ⟨.done,a,b,[],true::(a++b)⟩ := by
  have first := scan_right16 a b [] []
  simp only [List.append_nil] at first
  have second := restore_right16 a [] b.reverse []
  simp only [List.reverse_reverse,List.append_nil] at second
  have third := scan_left16 a b [] b
  simp only [List.append_nil] at third
  have fourth := restore_left16 [] b a.reverse b
  simp only [List.reverse_reverse,List.append_nil] at fourth
  have all := steps_trans first (steps_trans second (steps_trans third fourth))
  convert all using 1 <;> simp only [List.length_reverse] <;> omega

theorem pair_value_execution16 (a b : Value) :
    Steps (2*(valueBits a).length+2*(valueBits b).length+4)
      ⟨.rightScan,valueBits a,valueBits b,[],[]⟩ ⟨.done,valueBits a,valueBits b,[],valueBits (.pair a b)⟩ :=
  pair_execution16 (valueBits a) (valueBits b)

theorem scan_copy16 (a b saved out : List Bool) :
    Steps (a.length+1) ⟨.copyScan,a,b,saved,out⟩ ⟨.copyRestore,[],b,a.reverse++saved,out⟩ := by
  induction a generalizing saved with
  | nil => exact Steps.next rfl (Steps.refl _)
  | cons x xs ih =>
    have all := Steps.next (rfl : step ⟨.copyScan,x::xs,b,saved,out⟩=some ⟨.copyScan,xs,b,x::saved,out⟩) (ih (x::saved))
    simpa only [List.length_cons,List.reverse_cons,List.append_assoc,List.cons_append,List.nil_append] using all

theorem restore_copy16 (a b saved out : List Bool) :
    Steps (saved.length+1) ⟨.copyRestore,a,b,saved,out⟩
      ⟨.done,saved.reverse++a,b,[],saved.reverse++out⟩ := by
  induction saved generalizing a out with
  | nil => exact Steps.next rfl (Steps.refl _)
  | cons x xs ih =>
    have all := Steps.next (rfl : step ⟨.copyRestore,a,b,x::xs,out⟩=some ⟨.copyRestore,x::a,b,xs,x::out⟩) (ih (x::a) (x::out))
    simpa only [List.length_cons,List.reverse_cons,List.append_assoc,List.cons_append,List.nil_append] using all

theorem copy_execution16 (a b : List Bool) :
    Steps (2*a.length+2) ⟨.copyScan,a,b,[],[]⟩ ⟨.done,a,b,[],a⟩ := by
  have first := scan_copy16 a b [] []
  simp only [List.append_nil] at first
  have second := restore_copy16 [] b a.reverse []
  simp only [List.reverse_reverse,List.append_nil] at second
  have all := steps_trans first second
  convert all using 1 <;> simp only [List.length_reverse] <;> omega

theorem pair_halts16 (a b : List Bool) : step ⟨.done,a,b,[],true::(a++b)⟩=none := rfl
theorem copy_halts16 (a b : List Bool) : step ⟨.done,a,b,[],a⟩=none := rfl

def storage (c : Config) : Nat := c.left.length+c.right.length+c.scratch.length+c.output.length

theorem step_storage16 (c next : Config) (h : step c=some next) : storage next≤storage c+2 := by
  rcases c with ⟨ctrl,a,b,s,o⟩
  cases ctrl with
  | rightScan => cases b <;> cases h <;> simp only [storage,List.length_cons,List.length_nil] <;> omega
  | rightRestore => cases s <;> cases h <;> simp only [storage,List.length_cons,List.length_nil] <;> omega
  | leftScan => cases a <;> cases h <;> simp only [storage,List.length_cons,List.length_nil] <;> omega
  | leftRestore => cases s <;> cases h <;> simp only [storage,List.length_cons,List.length_nil] <;> omega
  | copyScan => cases a <;> cases h <;> simp only [storage,List.length_cons,List.length_nil] <;> omega
  | copyRestore => cases s <;> cases h <;> simp only [storage,List.length_cons,List.length_nil] <;> omega
  | done => simp [step] at h

theorem steps_storage16 {n : Nat} {c next : Config} (h : Steps n c next) : storage next≤storage c+2*n := by
  induction h with
  | refl => omega
  | next hs ht ih => have bound := step_storage16 _ _ hs; omega

end SmallDiameterColoring.SIM16.BinaryPairStack
