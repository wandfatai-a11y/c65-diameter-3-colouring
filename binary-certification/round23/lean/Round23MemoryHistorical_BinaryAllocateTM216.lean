import Round23MemoryHistorical_BinaryAllocateStack16
import Round23MemoryHistorical_BinaryIndexTM216

namespace SmallDiameterColoring.SIM16.BinaryAllocateStack
open BinaryIndexStack (wordBanks get0 get1 get2 get3 get4 update0 update1 update2 update3 update4)

abbrev Statement := Turing.TM2.Stmt (fun _ : Fin 5 => Bool) Control (Option Bool)
abbrev MachineConfig := Turing.TM2.Cfg (fun _ : Fin 5 => Bool) Control (Option Bool)
def embed (c : Config) (flag : Option Bool) : MachineConfig :=
  ⟨some c.control,flag,wordBanks c.input c.cell c.scratch c.output c.address⟩

def program : Control → Statement
  | .header => .pop 0 (fun _ b => b)
    (.branch Option.isNone (.goto (fun _ => .fail))
      (.branch (fun b => b.getD false)
        (.push 2 (fun _ => true) (.push 4 (fun _ => false) (.goto (fun _ => .tag))))
        (.goto (fun _ => .appendHeader))))
  | .tag => .pop 0 (fun _ b => b)
    (.branch Option.isNone (.goto (fun _ => .fail))
      (.branch (fun b => b.getD false)
        (.push 2 (fun _ => true) (.goto (fun _ => .bit)))
        (.push 2 (fun _ => false) (.goto (fun _ => .header)))))
  | .bit => .pop 0 (fun _ b => b)
    (.branch Option.isNone (.goto (fun _ => .fail))
      (.push 2 (fun b => b.getD false) (.goto (fun _ => .tag))))
  | .appendHeader => .load (fun _ => none)
    (.push 2 (fun _ => true) (.push 4 (fun _ => false) (.goto (fun _ => .cell))))
  | .cell => .pop 1 (fun _ b => b)
    (.branch Option.isNone
      (.push 2 (fun _ => false) (.push 2 (fun _ => false) (.goto (fun _ => .restore))))
      (.push 2 (fun _ => true) (.push 2 (fun b => b.getD false) (.goto (fun _ => .cell)))))
  | .restore => .pop 2 (fun _ b => b)
    (.branch Option.isNone (.goto (fun _ => .done))
      (.push 3 (fun b => b.getD false) (.goto (fun _ => .restore))))
  | .done | .fail => .halt

def depth : Statement → Nat
  | .push _ _ next | .peek _ _ next | .pop _ _ next | .load _ next => 1+depth next
  | .branch _ yes no => 1+max (depth yes) (depth no)
  | .goto _ | .halt => 1
theorem program_depth16 (c : Control) : depth (program c)≤6 := by cases c <;> norm_num [program,depth]

def machine : Turing.FinTM2 where
  K := Fin 5
  k₀ := 0
  k₁ := 3
  Γ := fun _ => Bool
  Λ := Control
  main := .header
  σ := Option Bool
  initialState := none
  m := program

def machineStep : MachineConfig → Option MachineConfig := Turing.TM2.step program
def nextFlag (c : Config) : Option Bool :=
  match c.control with
  | .appendHeader => none
  | .cell => c.cell.head?
  | .restore => c.scratch.head?
  | _ => c.input.head?

theorem embed_step16 (c next : Config) (h : step c=some next) (flag : Option Bool) :
    machineStep (embed c flag)=some (embed next (nextFlag c)) := by
  rcases c with ⟨ctrl,i,c,s,o,a⟩
  cases ctrl with
  | header => cases i with
    | nil => cases h; simp [machineStep,embed,program,Turing.TM2.step,Turing.TM2.stepAux,get0,get1,get2,get3,get4,get0,update0,nextFlag]
    | cons b bs => cases b <;> cases h <;>
      simp [machineStep,embed,program,Turing.TM2.step,Turing.TM2.stepAux,get0,get1,get2,get3,get4,get0,update0,update2,update4,nextFlag]
  | tag => cases i with
    | nil => cases h; simp [machineStep,embed,program,Turing.TM2.step,Turing.TM2.stepAux,get0,get1,get2,get3,get4,get0,update0,nextFlag]
    | cons b bs => cases b <;> cases h <;>
      simp [machineStep,embed,program,Turing.TM2.step,Turing.TM2.stepAux,get0,get1,get2,get3,get4,get0,update0,update2,nextFlag]
  | bit => cases i <;> cases h <;>
      simp [machineStep,embed,program,Turing.TM2.step,Turing.TM2.stepAux,get0,get1,get2,get3,get4,get0,update0,update2,nextFlag]
  | appendHeader => cases h; simp [machineStep,embed,program,Turing.TM2.step,Turing.TM2.stepAux,get0,get1,get2,get3,get4,update2,update4,nextFlag]
  | cell => cases c <;> cases h <;>
      simp [machineStep,embed,program,Turing.TM2.step,Turing.TM2.stepAux,get0,get1,get2,get3,get4,get1,update1,update2,nextFlag]
  | restore => cases s <;> cases h <;>
      simp [machineStep,embed,program,Turing.TM2.step,Turing.TM2.stepAux,get0,get1,get2,get3,get4,get2,update2,update3,nextFlag]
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

theorem allocate_machine16 (words : List (List Bool)) (cell : List Bool) :
    ∃ result, Nonempty (Turing.EvalsToInTime machineStep
      (embed ⟨.header,InputEncoding10.words words,cell,[],[],[]⟩ none) (some result)
      (2*(InputEncoding10.words words).length+3*cell.length+6)) ∧
      machineStep result=none ∧ result.stk 0=[] ∧ result.stk 1=[] ∧ result.stk 2=[] ∧
      result.stk 3=InputEncoding10.words (words++[cell]) ∧
      result.stk 4=List.replicate (words.length+1) false := by
  obtain ⟨flag,⟨run⟩⟩ := embed_steps16 (allocate16 words cell) none
  let result : MachineConfig := ⟨none,flag,wordBanks [] [] []
    (InputEncoding10.words (words++[cell])) (List.replicate (words.length+1) false)⟩
  have halt : Turing.EvalsToInTime machineStep
      (embed ⟨.done,[],[],[],InputEncoding10.words (words++[cell]),List.replicate (words.length+1) false⟩ flag)
      (some result) 1 := ⟨⟨1,rfl⟩,Nat.le_refl _⟩
  refine ⟨result,⟨?self⟩,rfl,?_,?_,?_,?_,?_⟩
  · convert Turing.EvalsToInTime.trans machineStep _ 1 _ _ _ run halt using 1 <;> omega
  all_goals simp [result,wordBanks]

end SmallDiameterColoring.SIM16.BinaryAllocateStack
