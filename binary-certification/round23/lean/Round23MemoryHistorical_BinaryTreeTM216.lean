import Round23MemoryHistorical_BinaryTreeStack16

namespace SmallDiameterColoring.SIM16.BinaryTreeStack

abbrev Statement := Turing.TM2.Stmt (fun _ : Fin 4 => Bool) Control (Option Bool)
abbrev MachineConfig := Turing.TM2.Cfg (fun _ : Fin 4 => Bool) Control (Option Bool)

def fourStacks (i p s o : List Bool) : Fin 4 → List Bool :=
  fun k => if k=0 then i else if k=1 then p else if k=2 then s else o
def embed (c : Config) (flag : Option Bool) : MachineConfig :=
  ⟨some c.control,flag,fourStacks c.input c.pending c.scratch c.output⟩

-- Every callback ranges over Option Bool, a fixed three-element type.
def program : Control → Statement
  | .enterPair => .pop 0 (fun _ b => b)
    (.branch Option.isNone (.goto (fun _ => .fail))
      (.branch (fun b => b.getD false)
        (.push 1 (fun _ => false) (.goto (fun _ => .scan))) (.goto (fun _ => .fail))))
  | .scan => .peek 1 (fun _ b => b)
    (.branch Option.isNone (.goto (fun _ => .restore))
      (.pop 0 (fun _ b => b)
        (.branch Option.isNone (.goto (fun _ => .fail))
          (.branch (fun b => b.getD false)
            (.push 1 (fun _ => false) (.push 2 (fun _ => true) (.goto (fun _ => .scan))))
            (.push 2 (fun _ => false) (.goto (fun _ => .tag)))))))
  | .tag => .pop 0 (fun _ b => b)
    (.branch Option.isNone (.goto (fun _ => .fail))
      (.branch (fun b => b.getD false)
        (.push 2 (fun _ => true) (.goto (fun _ => .natTag)))
        (.pop 1 (fun old _ => old) (.push 2 (fun _ => false) (.goto (fun _ => .scan))))))
  | .natTag => .pop 0 (fun _ b => b)
    (.branch Option.isNone (.goto (fun _ => .fail))
      (.branch (fun b => b.getD false)
        (.push 2 (fun _ => true) (.goto (fun _ => .natBit)))
        (.pop 1 (fun old _ => old) (.push 2 (fun _ => false) (.goto (fun _ => .scan))))))
  | .natBit => .pop 0 (fun _ b => b)
    (.branch Option.isNone (.goto (fun _ => .fail))
      (.push 2 (fun b => b.getD false) (.goto (fun _ => .natTag))))
  | .restore => .pop 2 (fun _ b => b)
    (.branch Option.isNone (.goto (fun _ => .done))
      (.push 3 (fun b => b.getD false) (.goto (fun _ => .restore))))
  | .done => .halt
  | .fail => .halt

def depth : Statement → Nat
  | .push _ _ next | .peek _ _ next | .pop _ _ next | .load _ next => 1+depth next
  | .branch _ yes no => 1+max (depth yes) (depth no)
  | .goto _ | .halt => 1

theorem program_depth16 (c : Control) : depth (program c)≤8 := by cases c <;> norm_num [program,depth]

def machine : Turing.FinTM2 where
  K := Fin 4
  k₀ := 0
  k₁ := 3
  Γ := fun _ => Bool
  Λ := Control
  main := .scan
  σ := Option Bool
  initialState := none
  m := program

def machineStep : MachineConfig → Option MachineConfig := Turing.TM2.step program

theorem stacks_get0 (i p s o) : fourStacks i p s o 0=i := by simp [fourStacks]
theorem stacks_get1 (i p s o) : fourStacks i p s o 1=p := by simp [fourStacks]
theorem stacks_get2 (i p s o) : fourStacks i p s o 2=s := by simp [fourStacks]
theorem stacks_get3 (i p s o) : fourStacks i p s o 3=o := by simp [fourStacks]
theorem update0 (i p s o xs) : Function.update (fourStacks i p s o) 0 xs=fourStacks xs p s o := by
  funext k; fin_cases k <;> simp [fourStacks]
theorem update1 (i p s o xs) : Function.update (fourStacks i p s o) 1 xs=fourStacks i xs s o := by
  funext k; fin_cases k <;> simp [fourStacks]
theorem update2 (i p s o xs) : Function.update (fourStacks i p s o) 2 xs=fourStacks i p xs o := by
  funext k; fin_cases k <;> simp [fourStacks]
theorem update3 (i p s o xs) : Function.update (fourStacks i p s o) 3 xs=fourStacks i p s xs := by
  funext k; fin_cases k <;> simp [fourStacks]

def nextFlag (c : Config) : Option Bool :=
  match c.control with
  | .scan => if c.pending=[] then none else c.input.head?
  | .restore => c.scratch.head?
  | _ => c.input.head?

theorem embed_step16 (c next : Config) (h : step c=some next) (flag : Option Bool) :
    machineStep (embed c flag)=some (embed next (nextFlag c)) := by
  rcases c with ⟨ctrl,i,p,s,o⟩
  cases ctrl with
  | enterPair =>
    cases i with
    | nil => cases h; simp [machineStep,embed,program,Turing.TM2.step,Turing.TM2.stepAux,stacks_get0,update0,nextFlag]
    | cons b bs => cases b <;> cases h <;>
        simp [machineStep,embed,program,Turing.TM2.step,Turing.TM2.stepAux,stacks_get0,stacks_get1,update0,update1,nextFlag]
  | scan =>
    cases p with
    | nil =>
      cases i with
      | nil => cases h; simp [machineStep,embed,program,Turing.TM2.step,Turing.TM2.stepAux,stacks_get1,nextFlag]
      | cons b bs => cases b <;> cases h <;> simp [machineStep,embed,program,Turing.TM2.step,Turing.TM2.stepAux,stacks_get1,nextFlag]
    | cons a ps =>
      cases i with
      | nil => cases h; simp [machineStep,embed,program,Turing.TM2.step,Turing.TM2.stepAux,stacks_get0,stacks_get1,update0,nextFlag]
      | cons b bs => cases b <;> cases h <;>
          simp [machineStep,embed,program,Turing.TM2.step,Turing.TM2.stepAux,stacks_get0,stacks_get1,stacks_get2,update0,update1,update2,nextFlag]
  | tag =>
    cases i with
    | nil => cases h; simp [machineStep,embed,program,Turing.TM2.step,Turing.TM2.stepAux,stacks_get0,update0,nextFlag]
    | cons b bs => cases b <;> cases h <;>
        simp [machineStep,embed,program,Turing.TM2.step,Turing.TM2.stepAux,stacks_get0,stacks_get1,stacks_get2,update0,update1,update2,nextFlag]
  | natTag =>
    cases i with
    | nil => cases h; simp [machineStep,embed,program,Turing.TM2.step,Turing.TM2.stepAux,stacks_get0,update0,nextFlag]
    | cons b bs => cases b <;> cases h <;>
        simp [machineStep,embed,program,Turing.TM2.step,Turing.TM2.stepAux,stacks_get0,stacks_get1,stacks_get2,update0,update1,update2,nextFlag]
  | natBit =>
    cases i with
    | nil => cases h; simp [machineStep,embed,program,Turing.TM2.step,Turing.TM2.stepAux,stacks_get0,update0,nextFlag]
    | cons b bs =>
      cases h
      simp [machineStep,embed,program,Turing.TM2.step,Turing.TM2.stepAux,stacks_get0,stacks_get2,update0,update2,nextFlag]
  | restore =>
    cases s with
    | nil => cases h; simp [machineStep,embed,program,Turing.TM2.step,Turing.TM2.stepAux,stacks_get2,update2,nextFlag]
    | cons b bs =>
      cases h
      simp [machineStep,embed,program,Turing.TM2.step,Turing.TM2.stepAux,stacks_get2,stacks_get3,update2,update3,nextFlag]
  | done => simp [step] at h
  | fail => simp [step] at h

theorem embed_steps16 {n : Nat} {c final : Config} (h : Steps n c final) (flag : Option Bool) :
    ∃ last, Nonempty (Turing.EvalsToInTime machineStep (embed c flag) (some (embed final last)) n) := by
  induction h generalizing flag with
  | refl => exact ⟨flag,⟨Turing.EvalsToInTime.refl _ _⟩⟩
  | @next n a b c hs ht ih =>
    obtain ⟨last,⟨tail⟩⟩ := ih (nextFlag a)
    have first : Turing.EvalsToInTime machineStep (embed a flag) (some (embed b (nextFlag a))) 1 :=
      ⟨⟨1,embed_step16 a b hs flag⟩,Nat.le_refl _⟩
    exact ⟨last,⟨Turing.EvalsToInTime.trans machineStep 1 n _ _ _ first tail⟩⟩

theorem value_machine_execution16 (v : SIM14.Value) (tail : List Bool) :
    ∃ final, Nonempty (Turing.EvalsToInTime machineStep
      (embed ⟨.scan,BinaryInput.valueBits v++tail,[false],[],[]⟩ none)
      (some final) (2*(BinaryInput.valueBits v).length+3)) ∧
      machineStep final=none ∧ final.stk 0=tail ∧ final.stk 1=[] ∧ final.stk 2=[] ∧
      final.stk 3=BinaryInput.valueBits v := by
  obtain ⟨flag,⟨run⟩⟩ := embed_steps16 (parse_value16 v tail) none
  let final : MachineConfig := ⟨none,flag,fourStacks tail [] [] (BinaryInput.valueBits v)⟩
  have last : Turing.EvalsToInTime machineStep (embed ⟨.done,tail,[],[],BinaryInput.valueBits v⟩ flag) (some final) 1 :=
    ⟨⟨1,rfl⟩,Nat.le_refl _⟩
  have all := Turing.EvalsToInTime.trans machineStep (2*(BinaryInput.valueBits v).length+2) 1 _ _ _ run last
  refine ⟨final,?_,rfl,stacks_get0 tail [] [] (BinaryInput.valueBits v),
    stacks_get1 tail [] [] (BinaryInput.valueBits v),stacks_get2 tail [] [] (BinaryInput.valueBits v),
    stacks_get3 tail [] [] (BinaryInput.valueBits v)⟩
  have time : 1+(2*(BinaryInput.valueBits v).length+2)=2*(BinaryInput.valueBits v).length+3 := by omega
  rw [time] at all
  exact ⟨all⟩

theorem pair_projection_machine16 (a b : SIM14.Value) :
    ∃ final, Nonempty (Turing.EvalsToInTime machineStep
      (embed ⟨.enterPair,BinaryInput.valueBits (.pair a b),[],[],[]⟩ none)
      (some final) (2*(BinaryInput.valueBits a).length+4)) ∧
      machineStep final=none ∧ final.stk 0=BinaryInput.valueBits b ∧
      final.stk 3=BinaryInput.valueBits a := by
  obtain ⟨flag,⟨run⟩⟩ := embed_steps16 (project_pair16 a b) none
  let final : MachineConfig := ⟨none,flag,fourStacks (BinaryInput.valueBits b) [] [] (BinaryInput.valueBits a)⟩
  have last : Turing.EvalsToInTime machineStep
      (embed ⟨.done,BinaryInput.valueBits b,[],[],BinaryInput.valueBits a⟩ flag) (some final) 1 :=
    ⟨⟨1,rfl⟩,Nat.le_refl _⟩
  have all := Turing.EvalsToInTime.trans machineStep (2*(BinaryInput.valueBits a).length+3) 1 _ _ _ run last
  refine ⟨final,?_,rfl,stacks_get0 (BinaryInput.valueBits b) [] [] (BinaryInput.valueBits a),
    stacks_get3 (BinaryInput.valueBits b) [] [] (BinaryInput.valueBits a)⟩
  have time : 1+(2*(BinaryInput.valueBits a).length+3)=2*(BinaryInput.valueBits a).length+4 := by omega
  rw [time] at all
  exact ⟨all⟩

end SmallDiameterColoring.SIM16.BinaryTreeStack
