import Round23MemoryHistorical_BinaryControlFrame16

namespace SmallDiameterColoring.SIM16.BinaryControlFrame
open BinaryTreeStack (fourStacks stacks_get0 stacks_get1 stacks_get2 stacks_get3 update0 update1 update2 update3)

abbrev Statement (m : Nat) := Turing.TM2.Stmt (fun _ : Fin 4 => Bool) (Control m) (Option Bool)
abbrev MachineConfig (m : Nat) := Turing.TM2.Cfg (fun _ : Fin 4 => Bool) (Control m) (Option Bool)

def embed {m : Nat} (c : Config m) (flag : Option Bool) : MachineConfig m :=
  ⟨some c.control,flag,fourStacks c.pointer c.frames c.scratch c.tags⟩

def program {m : Nat} (tag : Fin m → Bool) : Control m → Statement m
  | .pushStart => .push 1 (fun _ => true) (.goto (fun _ => .pushScan))
  | .pushScan => .pop 0 (fun _ b => b)
    (.branch Option.isNone (.goto (fun _ => .pushRestore))
      (.branch (fun b => b.getD false) (.goto (fun _ => .fail))
        (.push 2 (fun _ => false) (.push 1 (fun _ => false) (.goto (fun _ => .pushScan))))))
  | .pushRestore => .pop 2 (fun _ b => b)
    (.branch Option.isNone (.goto (fun _ => .pushTag ⟨m,by omega⟩))
      (.push 0 (fun b => b.getD false) (.goto (fun _ => .pushRestore))))
  | .pushTag k => if hk : k.val=0 then .goto (fun _ => .done)
    else .push 1 (fun _ => tag ⟨k.val-1,by omega⟩) (.goto (fun _ => .pushTag ⟨k.val-1,by omega⟩))
  | .popTag k => if hk : k.val=0 then .goto (fun _ => .popRestore)
    else .pop 1 (fun _ b => b)
      (.branch Option.isNone (.goto (fun _ => .fail))
        (.push 2 (fun b => b.getD false) (.goto (fun _ => .popTag ⟨k.val-1,by omega⟩))))
  | .popRestore => .pop 2 (fun _ b => b)
    (.branch Option.isNone (.goto (fun _ => .popPayload))
      (.push 3 (fun b => b.getD false) (.goto (fun _ => .popRestore))))
  | .popPayload => .pop 1 (fun _ b => b)
    (.branch Option.isNone (.goto (fun _ => .fail))
      (.branch (fun b => b.getD false) (.goto (fun _ => .done))
        (.push 0 (fun _ => false) (.goto (fun _ => .popPayload)))))
  | .done | .fail => .halt

def depth {m : Nat} : Statement m → Nat
  | .push _ _ next | .peek _ _ next | .pop _ _ next | .load _ next => 1+depth next
  | .branch _ yes no => 1+max (depth yes) (depth no)
  | .goto _ | .halt => 1

theorem program_depth16 {m : Nat} (tag : Fin m → Bool) (c : Control m) : depth (program tag c)≤6 := by
  cases c <;> simp only [program] <;> (try split_ifs) <;> norm_num [depth]

def machine {m : Nat} (tag : Fin m → Bool) : Turing.FinTM2 where
  K := Fin 4
  k₀ := 0
  k₁ := 1
  Γ := fun _ => Bool
  Λ := Control m
  main := .pushStart
  σ := Option Bool
  initialState := none
  m := program tag

def popMachine {m : Nat} (tag : Fin m → Bool) : Turing.FinTM2 :=
  { K := Fin 4, k₀ := 1, k₁ := 0, Γ := fun _ => Bool, Λ := Control m, main := .popTag ⟨m,by omega⟩, σ := Option Bool, initialState := none, m := program tag }

def machineStep {m : Nat} (tag : Fin m → Bool) : MachineConfig m → Option (MachineConfig m) := Turing.TM2.step (program tag)

def nextFlag {m : Nat} (c : Config m) (flag : Option Bool) : Option Bool :=
  match c.control with
  | .pushScan => c.pointer.head?
  | .pushRestore | .popRestore => c.scratch.head?
  | .popPayload => c.frames.head?
  | .popTag k => if k.val=0 then flag else c.frames.head?
  | _ => flag

theorem embed_step16 {m : Nat} (tag : Fin m → Bool) (c next : Config m)
    (h : step tag c=some next) (flag : Option Bool) :
    machineStep tag (embed c flag)=some (embed next (nextFlag c flag)) := by
  rcases c with ⟨ctrl,a,b,s,o⟩
  cases ctrl with
  | pushStart => cases h; simp [machineStep,embed,program,Turing.TM2.step,Turing.TM2.stepAux,stacks_get1,update1,nextFlag]
  | pushScan =>
    cases a with
    | nil => cases h; simp [machineStep,embed,program,Turing.TM2.step,Turing.TM2.stepAux,stacks_get0,update0,nextFlag]
    | cons x xs => cases x <;> cases h <;> simp [machineStep,embed,program,Turing.TM2.step,Turing.TM2.stepAux,stacks_get0,stacks_get1,stacks_get2,update0,update1,update2,nextFlag]
  | pushRestore =>
    cases s with
    | nil => cases h; simp [machineStep,embed,program,Turing.TM2.step,Turing.TM2.stepAux,stacks_get2,update2,nextFlag]
    | cons x xs => cases h; simp [machineStep,embed,program,Turing.TM2.step,Turing.TM2.stepAux,stacks_get0,stacks_get2,update0,update2,nextFlag]
  | pushTag k =>
    by_cases hk : k.val=0
    · simp [step,hk] at h; cases h; simp [machineStep,embed,program,hk,Turing.TM2.step,Turing.TM2.stepAux,nextFlag]
    · simp [step,hk] at h; cases h; simp [machineStep,embed,program,hk,Turing.TM2.step,Turing.TM2.stepAux,stacks_get1,update1,nextFlag]
  | popTag k =>
    by_cases hk : k.val=0
    · simp [step,hk] at h; cases h; simp [machineStep,embed,program,hk,Turing.TM2.step,Turing.TM2.stepAux,nextFlag]
    · cases b with
      | nil => simp [step,hk] at h; cases h; simp [machineStep,embed,program,hk,Turing.TM2.step,Turing.TM2.stepAux,stacks_get1,update1,nextFlag]
      | cons x xs => simp [step,hk] at h; cases h; simp [machineStep,embed,program,hk,Turing.TM2.step,Turing.TM2.stepAux,stacks_get1,stacks_get2,update1,update2,nextFlag]
  | popRestore =>
    cases s with
    | nil => cases h; simp [machineStep,embed,program,Turing.TM2.step,Turing.TM2.stepAux,stacks_get2,update2,nextFlag]
    | cons x xs => cases h; simp [machineStep,embed,program,Turing.TM2.step,Turing.TM2.stepAux,stacks_get2,stacks_get3,update2,update3,nextFlag]
  | popPayload =>
    cases b with
    | nil => cases h; simp [machineStep,embed,program,Turing.TM2.step,Turing.TM2.stepAux,stacks_get1,update1,nextFlag]
    | cons x xs => cases x <;> cases h <;> simp [machineStep,embed,program,Turing.TM2.step,Turing.TM2.stepAux,stacks_get0,stacks_get1,update0,update1,nextFlag]
  | done => simp [step] at h
  | fail => simp [step] at h

theorem embed_steps16 {m : Nat} {tag : Fin m → Bool} {n : Nat} {c final : Config m}
    (h : Steps tag n c final) (flag : Option Bool) :
    ∃ last, Nonempty (Turing.EvalsToInTime (machineStep tag) (embed c flag) (some (embed final last)) n) := by
  induction h generalizing flag with
  | refl => exact ⟨flag,⟨Turing.EvalsToInTime.refl _ _⟩⟩
  | @next n a b c hs ht ih =>
    obtain ⟨last,⟨tail⟩⟩ := ih (nextFlag a flag)
    have first : Turing.EvalsToInTime (machineStep tag) (embed a flag) (some (embed b (nextFlag a flag))) 1 :=
      ⟨⟨1,embed_step16 tag a b hs flag⟩,Nat.le_refl _⟩
    exact ⟨last,⟨Turing.EvalsToInTime.trans (machineStep tag) 1 n _ _ _ first tail⟩⟩

theorem push_machine_execution16 {m : Nat} (tag : Fin m → Bool) (p : Nat) (frames tags : List Bool) :
    ∃ final, Nonempty (Turing.EvalsToInTime (machineStep tag) (embed ⟨.pushStart,unary p,frames,[],tags⟩ none)
      (some final) (2*p+m+5)) ∧ machineStep tag final=none ∧
      final.stk 0=unary p ∧ final.stk 1=tagWord tag++unary p++true::frames ∧ final.stk 2=[] ∧ final.stk 3=tags := by
  obtain ⟨flag,⟨run⟩⟩ := embed_steps16 (push_execution tag p frames tags) none
  let output := tagWord tag++unary p++true::frames
  let final : MachineConfig m := ⟨none,flag,fourStacks (unary p) output [] tags⟩
  have last : Turing.EvalsToInTime (machineStep tag) (embed ⟨.done,unary p,output,[],tags⟩ flag) (some final) 1 :=
    ⟨⟨1,rfl⟩,Nat.le_refl _⟩
  have all := Turing.EvalsToInTime.trans (machineStep tag) (2*p+m+4) 1 _ _ _ run last
  refine ⟨final,?_,rfl,stacks_get0 (unary p) output [] tags,stacks_get1 (unary p) output [] tags,stacks_get2 (unary p) output [] tags,stacks_get3 (unary p) output [] tags⟩
  have time : 1+(2*p+m+4)=2*p+m+5 := by omega
  rw [time] at all
  exact ⟨all⟩

theorem pop_machine_execution16 {m : Nat} (tag : Fin m → Bool) (p : Nat) (frames : List Bool) :
    ∃ final, Nonempty (Turing.EvalsToInTime (machineStep tag)
      (embed ⟨.popTag ⟨m,by omega⟩,[],tagWord tag++unary p++true::frames,[],[]⟩ none)
      (some final) (2*m+p+4)) ∧ machineStep tag final=none ∧
      final.stk 0=unary p ∧ final.stk 1=frames ∧ final.stk 2=[] ∧ final.stk 3=tagWord tag := by
  obtain ⟨flag,⟨run⟩⟩ := embed_steps16 (pop_execution tag p frames) none
  let final : MachineConfig m := ⟨none,flag,fourStacks (unary p) frames [] (tagWord tag)⟩
  have last : Turing.EvalsToInTime (machineStep tag) (embed ⟨.done,unary p,frames,[],tagWord tag⟩ flag) (some final) 1 :=
    ⟨⟨1,rfl⟩,Nat.le_refl _⟩
  have all := Turing.EvalsToInTime.trans (machineStep tag) (2*m+p+3) 1 _ _ _ run last
  refine ⟨final,?_,rfl,stacks_get0 (unary p) frames [] (tagWord tag),stacks_get1 (unary p) frames [] (tagWord tag),stacks_get2 (unary p) frames [] (tagWord tag),stacks_get3 (unary p) frames [] (tagWord tag)⟩
  have time : 1+(2*m+p+3)=2*m+p+4 := by omega
  rw [time] at all
  exact ⟨all⟩

end SmallDiameterColoring.SIM16.BinaryControlFrame
