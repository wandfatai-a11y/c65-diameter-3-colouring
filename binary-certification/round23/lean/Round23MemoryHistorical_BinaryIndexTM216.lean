import Round23MemoryHistorical_BinaryIndexStack16

namespace SmallDiameterColoring.SIM16.BinaryIndexStack
set_option maxHeartbeats 1500000

abbrev Statement := Turing.TM2.Stmt (fun _ : Fin 5 => Bool) Control (Option Bool)
abbrev MachineConfig := Turing.TM2.Cfg (fun _ : Fin 5 => Bool) Control (Option Bool)
def wordBanks (i k s o b : List Bool) : Fin 5 → List Bool :=
  fun r => if r=0 then i else if r=1 then k else if r=2 then s else if r=3 then o else b
def embed (c : Config) (flag : Option Bool) : MachineConfig :=
  ⟨some c.control,flag,wordBanks c.input c.index c.scratch c.output c.original⟩

def program : Control → Statement
  | .indexStart => .load (fun _ => none) (.push 1 (fun _ => false) (.goto (fun _ => .copyScan)))
  | .copyScan => .pop 0 (fun _ b => b)
    (.branch Option.isNone (.goto (fun _ => .copyRestore)) (.push 2 (fun b => b.getD false) (.goto (fun _ => .copyScan))))
  | .copyRestore => .pop 2 (fun _ b => b)
    (.branch Option.isNone (.goto (fun _ => .pointer))
      (.push 0 (fun b => b.getD false) (.push 4 (fun b => b.getD false) (.goto (fun _ => .copyRestore)))))
  | .pointer => .pop 1 (fun _ b => b)
    (.branch Option.isNone (.goto (fun _ => .fail)) (.goto (fun _ => .choose)))
  | .choose => .pop 0 (fun _ b => b)
    (.branch Option.isNone (.goto (fun _ => .fail))
      (.branch (fun b => b.getD false)
        (.peek 1 (fun _ b => b) (.branch Option.isNone (.goto (fun _ => .takeTag))
          (.pop 1 (fun old _ => old) (.goto (fun _ => .skipTag))))) (.goto (fun _ => .fail))))
  | .takeTag => .pop 0 (fun _ b => b)
    (.branch Option.isNone (.goto (fun _ => .fail))
      (.branch (fun b => b.getD false) (.goto (fun _ => .takeBit)) (.goto (fun _ => .restore))))
  | .takeBit => .pop 0 (fun _ b => b)
    (.branch Option.isNone (.goto (fun _ => .fail)) (.push 2 (fun b => b.getD false) (.goto (fun _ => .takeTag))))
  | .skipTag => .pop 0 (fun _ b => b)
    (.branch Option.isNone (.goto (fun _ => .fail))
      (.branch (fun b => b.getD false) (.goto (fun _ => .skipBit)) (.goto (fun _ => .choose))))
  | .skipBit => .pop 0 (fun _ b => b)
    (.branch Option.isNone (.goto (fun _ => .fail)) (.goto (fun _ => .skipTag)))
  | .restore => .pop 2 (fun _ b => b)
    (.branch Option.isNone (.goto (fun _ => .done)) (.push 3 (fun b => b.getD false) (.goto (fun _ => .restore))))
  | .done => .load (fun _ => some true) .halt
  | .fail => .load (fun _ => some false) .halt

def depth : Statement → Nat
  | .push _ _ next | .peek _ _ next | .pop _ _ next | .load _ next => 1+depth next
  | .branch _ yes no => 1+max (depth yes) (depth no)
  | .goto _ | .halt => 1
theorem program_depth16 (c : Control) : depth (program c)≤8 := by cases c <;> norm_num [program,depth]

def machine : Turing.FinTM2 where
  K := Fin 5
  k₀ := 0
  k₁ := 3
  Γ := fun _ => Bool
  Λ := Control
  main := .indexStart
  σ := Option Bool
  initialState := none
  m := program
def pointerMachine : Turing.FinTM2 := {machine with main := .copyScan}
def machineStep : MachineConfig → Option MachineConfig := Turing.TM2.step program

theorem get0 (i k s o b) : wordBanks i k s o b 0=i := by simp [wordBanks]
theorem get1 (i k s o b) : wordBanks i k s o b 1=k := by simp [wordBanks]
theorem get2 (i k s o b) : wordBanks i k s o b 2=s := by simp [wordBanks]
theorem get3 (i k s o b) : wordBanks i k s o b 3=o := by simp [wordBanks]
theorem get4 (i k s o b) : wordBanks i k s o b 4=b := by simp [wordBanks]
theorem update0 (i k s o b x) : Function.update (wordBanks i k s o b) 0 x=wordBanks x k s o b := by
  funext r; fin_cases r <;> simp [wordBanks]
theorem update1 (i k s o b x) : Function.update (wordBanks i k s o b) 1 x=wordBanks i x s o b := by
  funext r; fin_cases r <;> simp [wordBanks]
theorem update2 (i k s o b x) : Function.update (wordBanks i k s o b) 2 x=wordBanks i k x o b := by
  funext r; fin_cases r <;> simp [wordBanks]
theorem update3 (i k s o b x) : Function.update (wordBanks i k s o b) 3 x=wordBanks i k s x b := by
  funext r; fin_cases r <;> simp [wordBanks]
theorem update4 (i k s o b x) : Function.update (wordBanks i k s o b) 4 x=wordBanks i k s o x := by
  funext r; fin_cases r <;> simp [wordBanks]

def nextFlag (c : Config) : Option Bool :=
  match c.control with
  | .indexStart => none
  | .copyRestore | .restore => c.scratch.head?
  | .pointer => c.index.head?
  | .choose => match c.input.head? with | some true => c.index.head? | other => other
  | _ => c.input.head?

theorem embed_step16 (c next : Config) (h : step c=some next) (flag : Option Bool) :
    machineStep (embed c flag)=some (embed next (nextFlag c)) := by
  rcases c with ⟨ctrl,i,k,s,o,b⟩
  cases ctrl with
  | indexStart => cases h; simp [machineStep,embed,program,Turing.TM2.step,Turing.TM2.stepAux,get1,update1,nextFlag]
  | copyScan => cases i <;> cases h <;>
      simp [machineStep,embed,program,Turing.TM2.step,Turing.TM2.stepAux,get0,get2,update0,update2,nextFlag]
  | copyRestore => cases s <;> cases h <;>
      simp [machineStep,embed,program,Turing.TM2.step,Turing.TM2.stepAux,get0,get2,get4,update0,update2,update4,nextFlag]
  | pointer => cases k <;> cases h <;>
      simp [machineStep,embed,program,Turing.TM2.step,Turing.TM2.stepAux,get1,update1,nextFlag]
  | choose => cases i with
    | nil => cases h; simp [machineStep,embed,program,Turing.TM2.step,Turing.TM2.stepAux,get0,update0,nextFlag]
    | cons x xs => cases x <;> cases k <;> cases h <;>
        simp [machineStep,embed,program,Turing.TM2.step,Turing.TM2.stepAux,get0,get1,update0,update1,nextFlag]
  | takeTag => cases i with
    | nil => cases h; simp [machineStep,embed,program,Turing.TM2.step,Turing.TM2.stepAux,get0,update0,nextFlag]
    | cons x xs => cases x <;> cases h <;>
        simp [machineStep,embed,program,Turing.TM2.step,Turing.TM2.stepAux,get0,update0,nextFlag]
  | takeBit => cases i <;> cases h <;>
      simp [machineStep,embed,program,Turing.TM2.step,Turing.TM2.stepAux,get0,get2,update0,update2,nextFlag]
  | skipTag => cases i with
    | nil => cases h; simp [machineStep,embed,program,Turing.TM2.step,Turing.TM2.stepAux,get0,update0,nextFlag]
    | cons x xs => cases x <;> cases h <;>
        simp [machineStep,embed,program,Turing.TM2.step,Turing.TM2.stepAux,get0,update0,nextFlag]
  | skipBit => cases i <;> cases h <;>
      simp [machineStep,embed,program,Turing.TM2.step,Turing.TM2.stepAux,get0,update0,nextFlag]
  | restore => cases s <;> cases h <;>
      simp [machineStep,embed,program,Turing.TM2.step,Turing.TM2.stepAux,get2,get3,update2,update3,nextFlag]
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

def machineAnswer (c : MachineConfig) : Option (List Bool) := if c.var=some true then some (c.stk 3) else none

theorem complete_run16 {c final : Config} {t : Nat} (run : Steps t c final) (halt : step final=none) :
    ∃ result, Nonempty (Turing.EvalsToInTime machineStep (embed c none) (some result) (t+1)) ∧
      machineStep result=none ∧ machineAnswer result=answer final ∧ result.stk 4=final.original := by
  obtain ⟨flag,⟨preRun⟩⟩ := embed_steps16 run none
  let result : MachineConfig := ⟨none,(if final.control=.done then some true else some false),
    wordBanks final.input final.index final.scratch final.output final.original⟩
  have lastStep : machineStep (embed final flag)=some result := by
    rcases halt_control16 final halt with h | h <;>
      simp [machineStep,embed,program,Turing.TM2.step,Turing.TM2.stepAux,h,result]
  have last : Turing.EvalsToInTime machineStep (embed final flag) (some result) 1 :=
    ⟨⟨1,lastStep⟩,Nat.le_refl _⟩
  have all := Turing.EvalsToInTime.trans machineStep t 1 _ _ _ preRun last
  have correct : machineAnswer result=answer final := by
    rcases halt_control16 final halt with h | h <;> simp [result,machineAnswer,answer,h,get3]
  exact ⟨result,⟨by simpa only [Nat.add_comm] using all⟩,rfl,correct,
    get4 final.input final.index final.scratch final.output final.original⟩

theorem read_index_machine16 (words : List (List Bool)) (k : Nat) :
    ∃ result, Nonempty (Turing.EvalsToInTime machineStep
      (embed ⟨.indexStart,InputEncoding10.words words,List.replicate k false,[],[],[]⟩ none)
      (some result) (5*(InputEncoding10.words words).length+7)) ∧
      machineStep result=none ∧ machineAnswer result=words[k]? ∧
      result.stk 4=InputEncoding10.words words := by
  obtain ⟨t,final,run,halt,correct,preserve,bound⟩ := read_index16 words k
  obtain ⟨result,⟨machineRun⟩,stop,answerEq,originalEq⟩ := complete_run16 run halt
  refine ⟨result,⟨⟨machineRun.toEvalsTo,machineRun.steps_le_m.trans (by omega)⟩⟩,stop,
    answerEq.trans correct,originalEq.trans preserve⟩

theorem read_pointer_machine16 (words : List (List Bool)) (p : Nat) :
    ∃ result, Nonempty (Turing.EvalsToInTime machineStep
      (embed ⟨.copyScan,InputEncoding10.words words,List.replicate p false,[],[],[]⟩ none)
      (some result) (5*(InputEncoding10.words words).length+6)) ∧
      machineStep result=none ∧ machineAnswer result=(match p with | 0 => none | k+1 => words[k]?) ∧
      result.stk 4=InputEncoding10.words words := by
  obtain ⟨t,final,run,halt,correct,preserve,bound⟩ := read_pointer16 words p
  obtain ⟨result,⟨machineRun⟩,stop,answerEq,originalEq⟩ := complete_run16 run halt
  refine ⟨result,⟨⟨machineRun.toEvalsTo,machineRun.steps_le_m.trans (by omega)⟩⟩,stop,
    answerEq.trans correct,originalEq.trans preserve⟩

end SmallDiameterColoring.SIM16.BinaryIndexStack
