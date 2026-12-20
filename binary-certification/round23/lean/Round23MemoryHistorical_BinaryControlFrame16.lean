import Round23MemoryHistorical_BinaryTreeTM216

namespace SmallDiameterColoring.SIM16.BinaryControlFrame

-- m is a fixed parameter of the PROGRAM, not an input-sized register.
inductive Control (m : Nat) where
  | pushStart | pushScan | pushRestore | pushTag (remaining : Fin (m+1))
  | popTag (remaining : Fin (m+1)) | popRestore | popPayload | done | fail
  deriving DecidableEq, Fintype, Repr

structure Config (m : Nat) where
  control : Control m
  pointer : List Bool
  frames : List Bool
  scratch : List Bool
  tags : List Bool
  deriving DecidableEq, Repr

def tagWord {m : Nat} (tag : Fin m → Bool) : List Bool := List.ofFn tag
def unary (p : Nat) : List Bool := List.replicate p false

theorem replicate_comm (p : Nat) (f : List Bool) :
    List.replicate p false ++ false::f = false::(List.replicate p false++f) := by
  have h := congrArg (fun z : List Bool => z++f) (List.replicate_succ (n := p) (a := false))
  simpa only [List.replicate_succ',List.append_assoc,List.singleton_append,List.cons_append] using h

def step {m : Nat} (tag : Fin m → Bool) : Config m → Option (Config m)
  | ⟨.pushStart,p,f,s,o⟩ => some ⟨.pushScan,p,true::f,s,o⟩
  | ⟨.pushScan,[],f,s,o⟩ => some ⟨.pushRestore,[],f,s,o⟩
  | ⟨.pushScan,false::p,f,s,o⟩ => some ⟨.pushScan,p,false::f,false::s,o⟩
  | ⟨.pushScan,true::p,f,s,o⟩ => some ⟨.fail,p,f,s,o⟩
  | ⟨.pushRestore,p,f,[],o⟩ => some ⟨.pushTag ⟨m,by omega⟩,p,f,[],o⟩
  | ⟨.pushRestore,p,f,b::s,o⟩ => some ⟨.pushRestore,b::p,f,s,o⟩
  | ⟨.pushTag k,p,f,s,o⟩ =>
    if hk : k.val=0 then some ⟨.done,p,f,s,o⟩
    else some ⟨.pushTag ⟨k.val-1,by omega⟩,p,tag ⟨k.val-1,by omega⟩::f,s,o⟩
  | ⟨.popTag k,p,f,s,o⟩ =>
    if hk : k.val=0 then some ⟨.popRestore,p,f,s,o⟩
    else match f with
      | [] => some ⟨.fail,p,[],s,o⟩
      | b::fs => some ⟨.popTag ⟨k.val-1,by omega⟩,p,fs,b::s,o⟩
  | ⟨.popRestore,p,f,[],o⟩ => some ⟨.popPayload,p,f,[],o⟩
  | ⟨.popRestore,p,f,b::s,o⟩ => some ⟨.popRestore,p,f,s,b::o⟩
  | ⟨.popPayload,p,[],s,o⟩ => some ⟨.fail,p,[],s,o⟩
  | ⟨.popPayload,p,false::f,s,o⟩ => some ⟨.popPayload,false::p,f,s,o⟩
  | ⟨.popPayload,p,true::f,s,o⟩ => some ⟨.done,p,f,s,o⟩
  | ⟨.done,_,_,_,_⟩ | ⟨.fail,_,_,_,_⟩ => none

inductive Steps {m : Nat} (tag : Fin m → Bool) : Nat → Config m → Config m → Prop where
  | refl (c) : Steps tag 0 c c
  | next {n a b c} : step tag a=some b → Steps tag n b c → Steps tag (n+1) a c

theorem steps_trans {m : Nat} {tag : Fin m → Bool} {a b c : Config m} {n k : Nat}
    (h : Steps tag n a b) (t : Steps tag k b c) : Steps tag (n+k) a c := by
  induction h with
  | refl => simpa using t
  | next hs ht ih => simpa only [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using Steps.next hs (ih t)

theorem push_scan_steps {m : Nat} (tag : Fin m → Bool) (p : Nat) (f s o : List Bool) :
    Steps tag (p+1) ⟨.pushScan,unary p,f,s,o⟩
      ⟨.pushRestore,[],unary p++f,unary p++s,o⟩ := by
  induction p generalizing f s with
  | zero => exact Steps.next rfl (Steps.refl _)
  | succ p ih =>
    have first : step tag ⟨.pushScan,unary (p+1),f,s,o⟩=
        some ⟨.pushScan,unary p,false::f,false::s,o⟩ := rfl
    have all := Steps.next first (ih (false::f) (false::s))
    simpa only [unary,List.replicate_succ,List.cons_append,replicate_comm] using all

theorem push_restore_steps {m : Nat} (tag : Fin m → Bool) (p f s o : List Bool) :
    Steps tag (s.length+1) ⟨.pushRestore,p,f,s,o⟩
      ⟨.pushTag ⟨m,by omega⟩,s.reverse++p,f,[],o⟩ := by
  induction s generalizing p with
  | nil => exact Steps.next rfl (Steps.refl _)
  | cons b s ih =>
    have first : step tag ⟨.pushRestore,p,f,b::s,o⟩=some ⟨.pushRestore,b::p,f,s,o⟩ := rfl
    simpa only [List.length_cons,List.reverse_cons,List.append_assoc,List.singleton_append] using Steps.next first (ih (b::p))

theorem push_tag_steps {m : Nat} (tag : Fin m → Bool) (k : Nat) (hk : k≤m) (p f s o : List Bool) :
    Steps tag (k+1) ⟨.pushTag ⟨k,by omega⟩,p,f,s,o⟩
      ⟨.done,p,(tagWord tag).take k++f,s,o⟩ := by
  induction k generalizing f with
  | zero => exact Steps.next (by simp [step]) (Steps.refl _)
  | succ k ih =>
    have hk' : k<m := by omega
    have first : step tag ⟨.pushTag ⟨k+1,by omega⟩,p,f,s,o⟩=
        some ⟨.pushTag ⟨k,by omega⟩,p,tag ⟨k,hk'⟩::f,s,o⟩ := by simp [step]
    have run := Steps.next first (ih (by omega) (tag ⟨k,hk'⟩::f))
    have take : (tagWord tag).take (k+1)=(tagWord tag).take k++[tag ⟨k,hk'⟩] := by
      change (List.ofFn tag).take (k+1)=(List.ofFn tag).take k++[tag ⟨k,hk'⟩]
      rw [List.take_succ_eq_append_getElem (by simpa using hk'), List.getElem_ofFn]
    simpa only [take,List.append_assoc,List.singleton_append] using run

theorem push_execution {m : Nat} (tag : Fin m → Bool) (p : Nat) (frames tags : List Bool) :
    Steps tag (2*p+m+4) ⟨.pushStart,unary p,frames,[],tags⟩
      ⟨.done,unary p,tagWord tag++unary p++true::frames,[],tags⟩ := by
  have start : Steps tag 1 ⟨.pushStart,unary p,frames,[],tags⟩ ⟨.pushScan,unary p,true::frames,[],tags⟩ :=
    Steps.next rfl (Steps.refl _)
  have scan := push_scan_steps tag p (true::frames) [] tags
  have restore := push_restore_steps tag [] (unary p++true::frames) (unary p) tags
  have emit := push_tag_steps tag m (Nat.le_refl _) (unary p) (unary p++true::frames) [] tags
  have all := steps_trans (steps_trans (steps_trans start scan) (by simpa [unary] using restore)) emit
  have take : (tagWord tag).take m=tagWord tag := by simpa [tagWord] using List.take_length (List.ofFn tag)
  simp only [take,unary,List.length_replicate,List.reverse_replicate,List.append_nil,List.append_assoc] at all ⊢
  convert all using 1 <;> omega

theorem pop_tag_steps {m : Nat} (tag : Fin m → Bool) (xs : List Bool) (k : Fin (m+1))
    (hk : k.val=xs.length) (p f s o : List Bool) :
    Steps tag (xs.length+1) ⟨.popTag k,p,xs++f,s,o⟩
      ⟨.popRestore,p,f,xs.reverse++s,o⟩ := by
  induction xs generalizing k s with
  | nil =>
    exact Steps.next (by simp only [step,hk,List.length_nil,ite_true,List.nil_append]; rfl) (Steps.refl _)
  | cons b bs ih =>
    have nonzero : k.val≠0 := by simp only [List.length_cons] at hk; omega
    have first : step tag ⟨.popTag k,p,(b::bs)++f,s,o⟩=
        some ⟨.popTag ⟨k.val-1,by omega⟩,p,bs++f,b::s,o⟩ := by simp [step,nonzero]
    have tail := ih ⟨k.val-1,by omega⟩ (by change k.val-1=bs.length; simp only [List.length_cons] at hk; omega) (b::s)
    simpa only [List.length_cons,List.reverse_cons,List.append_assoc,List.singleton_append] using Steps.next first tail

theorem pop_restore_steps {m : Nat} (tag : Fin m → Bool) (p f s o : List Bool) :
    Steps tag (s.length+1) ⟨.popRestore,p,f,s,o⟩ ⟨.popPayload,p,f,[],s.reverse++o⟩ := by
  induction s generalizing o with
  | nil => exact Steps.next rfl (Steps.refl _)
  | cons b s ih =>
    have first : step tag ⟨.popRestore,p,f,b::s,o⟩=some ⟨.popRestore,p,f,s,b::o⟩ := rfl
    simpa only [List.length_cons,List.reverse_cons,List.append_assoc,List.singleton_append] using Steps.next first (ih (b::o))

theorem pop_payload_steps {m : Nat} (tag : Fin m → Bool) (p : Nat) (ptr frames tags : List Bool) :
    Steps tag (p+1) ⟨.popPayload,ptr,unary p++true::frames,[],tags⟩
      ⟨.done,unary p++ptr,frames,[],tags⟩ := by
  induction p generalizing ptr with
  | zero => exact Steps.next rfl (Steps.refl _)
  | succ p ih =>
    have first : step tag ⟨.popPayload,ptr,unary (p+1)++true::frames,[],tags⟩=
        some ⟨.popPayload,false::ptr,unary p++true::frames,[],tags⟩ := rfl
    have all := Steps.next first (ih (false::ptr))
    simpa only [unary,List.replicate_succ,List.cons_append,replicate_comm] using all

theorem pop_execution {m : Nat} (tag : Fin m → Bool) (p : Nat) (frames : List Bool) :
    Steps tag (2*m+p+3) ⟨.popTag ⟨m,by omega⟩,[],tagWord tag++unary p++true::frames,[],[]⟩
      ⟨.done,unary p,frames,[],tagWord tag⟩ := by
  have scan := pop_tag_steps tag (tagWord tag) ⟨m,by omega⟩ (by simp [tagWord]) [] (unary p++true::frames) [] []
  have restore := pop_restore_steps tag [] (unary p++true::frames) (tagWord tag).reverse []
  have payload := pop_payload_steps tag p [] frames (tagWord tag)
  have all := steps_trans (steps_trans scan (by simpa only [List.append_nil] using restore)) (by simpa only [List.reverse_reverse,List.append_nil] using payload)
  simp only [tagWord,List.length_ofFn,List.length_reverse,List.reverse_reverse,List.append_nil,List.append_assoc] at all ⊢
  convert all using 1 <;> omega

end SmallDiameterColoring.SIM16.BinaryControlFrame
