import SmallDiameterColoring.InputEncoding10
import Mathlib.Computability.TMComputable

namespace SmallDiameterColoring.BinaryFrame13

-- A fixed parser for BinaryEquality10.frame. All registers/controls are finite.
inductive Control where
  | scan | read | restore | done | fail
  deriving DecidableEq, Fintype

structure Config where
  control : Control
  input : List Bool
  scratch : List Bool
  output : List Bool
  deriving DecidableEq

def step : Config → Option Config
  | ⟨.scan,[],s,o⟩ => some ⟨.fail,[],s,o⟩
  | ⟨.scan,false::xs,s,o⟩ => some ⟨.restore,xs,s,o⟩
  | ⟨.scan,true::xs,s,o⟩ => some ⟨.read,xs,s,o⟩
  | ⟨.read,[],s,o⟩ => some ⟨.fail,[],s,o⟩
  | ⟨.read,b::xs,s,o⟩ => some ⟨.scan,xs,b::s,o⟩
  | ⟨.restore,xs,[],o⟩ => some ⟨.done,xs,[],o⟩
  | ⟨.restore,xs,b::s,o⟩ => some ⟨.restore,xs,s,b::o⟩
  | ⟨.done,_,_,_⟩ => none
  | ⟨.fail,_,_,_⟩ => none

inductive Steps : Nat → Config → Config → Prop where
  | refl (cfg) : Steps 0 cfg cfg
  | next {n a b c} : step a=some b → Steps n b c → Steps (n+1) a c

theorem steps_trans {a b c : Config} {m n : Nat}
    (h : Steps m a b) (k : Steps n b c) : Steps (m+n) a c := by
  induction h with
  | refl => simpa using k
  | next hs ht ih => simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using Steps.next hs (ih k)

theorem scan_frame (bits tail saved output : List Bool) :
    Steps (2*bits.length+1) ⟨.scan,BinaryEquality10.frame bits++tail,saved,output⟩
      ⟨.restore,tail,bits.reverse++saved,output⟩ := by
  induction bits generalizing saved with
  | nil => exact Steps.next rfl (Steps.refl _)
  | cons b bs ih =>
    have h := Steps.next (rfl : step ⟨.read,b::(BinaryEquality10.frame bs++tail),saved,output⟩ =
      some ⟨.scan,BinaryEquality10.frame bs++tail,b::saved,output⟩) (ih (b::saved))
    have hh := Steps.next (rfl : step ⟨.scan,true::b::(BinaryEquality10.frame bs++tail),saved,output⟩ =
      some ⟨.read,b::(BinaryEquality10.frame bs++tail),saved,output⟩) h
    convert hh using 1
    simp [BinaryEquality10.frame,List.reverse_cons,List.append_assoc]

theorem restore_steps (input saved output : List Bool) :
    Steps (saved.length+1) ⟨.restore,input,saved,output⟩ ⟨.done,input,[],saved.reverse++output⟩ := by
  induction saved generalizing output with
  | nil => exact Steps.next rfl (Steps.refl _)
  | cons b bs ih =>
    have h := Steps.next (rfl : step ⟨.restore,input,b::bs,output⟩ =
      some ⟨.restore,input,bs,b::output⟩) (ih (b::output))
    simpa [List.reverse_cons,List.append_assoc] using h

def initial (input : List Bool) : Config := ⟨.scan,input,[],[]⟩

theorem parse_frame (bits tail : List Bool) :
    Steps (3*bits.length+2) (initial (BinaryEquality10.frame bits++tail)) ⟨.done,tail,[],bits⟩ := by
  have hscan := scan_frame bits tail [] []
  simp only [List.append_nil] at hscan
  have h := steps_trans hscan (restore_steps tail bits.reverse [])
  simp only [List.length_reverse,List.reverse_reverse,List.append_nil] at h
  have he : 2*bits.length+1+(bits.length+1)=3*bits.length+2 := by omega
  rw [he] at h
  exact h

theorem deterministic (a b c : Config) (hb : step a=some b) (hc : step a=some c) : b=c :=
  Option.some.inj (hb.symm.trans hc)

def storage (cfg : Config) : Nat := cfg.input.length+cfg.scratch.length+cfg.output.length

theorem step_storage (cfg next : Config) (h : step cfg=some next) : storage next≤storage cfg := by
  rcases cfg with ⟨c,i,s,o⟩
  cases c with
  | scan => cases i with
    | nil => cases h; simp [storage]
    | cons b xs => cases b <;> cases h <;> simp [storage]
  | read => cases i with
    | nil => cases h; simp [storage]
    | cons b xs => cases h; simp [storage]; omega
  | restore => cases s with
    | nil => cases h; simp [storage]
    | cons b xs => cases h; simp [storage]; omega
  | done => simp [step] at h
  | fail => simp [step] at h

theorem steps_storage {n : Nat} {cfg final : Config} (h : Steps n cfg final) :
    storage final≤storage cfg := by
  induction h with
  | refl => exact Nat.le_refl _
  | next hs ht ih => exact ih.trans (step_storage _ _ hs)

def potential (cfg : Config) : Nat := 4*cfg.input.length+2*cfg.scratch.length+
  match cfg.control with
  | .scan => 2
  | .read => 1
  | .restore => 1
  | .done => 0
  | .fail => 0

theorem step_decreases (cfg next : Config) (h : step cfg=some next) : potential next<potential cfg := by
  rcases cfg with ⟨c,i,s,o⟩
  cases c with
  | scan => cases i with
    | nil => cases h; simp [potential]
    | cons b xs => cases b <;> cases h <;> simp [potential] <;> omega
  | read => cases i with
    | nil => cases h; simp [potential]
    | cons b xs => cases h; simp [potential]; omega
  | restore => cases s with
    | nil => cases h; simp [potential]
    | cons b xs => cases h; simp [potential]
  | done => simp [step] at h
  | fail => simp [step] at h

-- This evaluator only constructs the trace witness. It is not an instruction
-- available to the finite machine, nor an uncharged execution of the observer.
def execute (cfg : Config) : Config × Nat :=
  match h : step cfg with
  | none => (cfg,0)
  | some next => let r := execute next; (r.1,r.2+1)
termination_by potential cfg
decreasing_by exact step_decreases _ _ (by assumption)

theorem execute_trace (cfg : Config) : Steps (execute cfg).2 cfg (execute cfg).1 := by
  rw [execute]
  split
  · exact Steps.refl _
  · rename_i next h
    exact Steps.next h (execute_trace next)
termination_by potential cfg
decreasing_by exact step_decreases _ _ (by assumption)

theorem execute_halts (cfg : Config) : step (execute cfg).1=none := by
  rw [execute]
  split
  · assumption
  · rename_i next h
    exact execute_halts next
termination_by potential cfg
decreasing_by exact step_decreases _ _ (by assumption)

theorem execute_bound (cfg : Config) : (execute cfg).2≤potential cfg := by
  rw [execute]
  split
  · exact Nat.zero_le _
  · rename_i next h
    have hp := step_decreases cfg next h
    have hi := execute_bound next
    dsimp only
    omega
termination_by potential cfg
decreasing_by exact step_decreases _ _ (by assumption)

theorem execute_of_steps {cfg final : Config} {ticks : Nat} (h : Steps ticks cfg final)
    (hf : step final=none) : execute cfg=(final,ticks) := by
  induction h with
  | refl => rw [execute,hf]
  | next hs ht ih => rw [execute,hs]; dsimp only; rw [ih hf]

-- The mathematical evaluator unframe is connected to an actual transition trace.
theorem frame_of_unframe (input bits tail : List Bool)
    (h : BinaryEquality10.unframe input=some (bits,tail)) :
    input=BinaryEquality10.frame bits++tail := by
  cases input with
  | nil => simp [BinaryEquality10.unframe] at h
  | cons b xs =>
    cases b with
    | false =>
      simp only [BinaryEquality10.unframe,Option.some.injEq,Prod.mk.injEq] at h
      rcases h with ⟨rfl,rfl⟩
      rfl
    | true =>
      cases xs with
      | nil => simp [BinaryEquality10.unframe] at h
      | cons a rest =>
        cases he : BinaryEquality10.unframe rest with
        | none => simp [BinaryEquality10.unframe,he] at h
        | some pair =>
          rcases pair with ⟨field,remaining⟩
          simp only [BinaryEquality10.unframe,he,Option.some.injEq,Prod.mk.injEq] at h
          rcases h with ⟨rfl,rfl⟩
          rw [frame_of_unframe rest field remaining he]
          rfl
termination_by input.length

theorem unframe_execution (input bits tail : List Bool)
    (h : BinaryEquality10.unframe input=some (bits,tail)) :
    Steps (3*bits.length+2) (initial input) ⟨.done,tail,[],bits⟩ := by
  rw [frame_of_unframe input bits tail h]
  exact parse_frame bits tail

abbrev Statement := Turing.TM2.Stmt (fun _ : Fin 3 => Bool) Control (Option Bool)
abbrev MachineConfig := Turing.TM2.Cfg (fun _ : Fin 3 => Bool) Control (Option Bool)
def tripleStacks (i s o : List Bool) : Fin 3 → List Bool := fun k => if k=0 then i else if k=1 then s else o
def embed (cfg : Config) (flag : Option Bool) : MachineConfig :=
  ⟨some cfg.control,flag,tripleStacks cfg.input cfg.scratch cfg.output⟩

-- Callbacks inspect at most Option Bool (three values), never an input word.
def program : Control → Statement
  | .scan => .pop 0 (fun _ b => b)
    (.branch Option.isNone (.goto (fun _ => .fail))
      (.branch (fun b => b.getD false) (.goto (fun _ => .read)) (.goto (fun _ => .restore))))
  | .read => .pop 0 (fun _ b => b)
    (.branch Option.isNone (.goto (fun _ => .fail))
      (.push 1 (fun b => b.getD false) (.goto (fun _ => .scan))))
  | .restore => .pop 1 (fun _ b => b)
    (.branch Option.isNone (.goto (fun _ => .done))
      (.push 2 (fun b => b.getD false) (.goto (fun _ => .restore))))
  | .done => .halt
  | .fail => .halt

def primitiveDepth : Statement → Nat
  | .push _ _ next => 1+primitiveDepth next
  | .peek _ _ next => 1+primitiveDepth next
  | .pop _ _ next => 1+primitiveDepth next
  | .load _ next => 1+primitiveDepth next
  | .branch _ yes no => 1+max (primitiveDepth yes) (primitiveDepth no)
  | .goto _ => 1
  | .halt => 1

theorem program_depth (c : Control) : primitiveDepth (program c)≤4 := by
  cases c <;> norm_num [program,primitiveDepth]

def machine : Turing.FinTM2 where
  K := Fin 3
  k₀ := 0
  k₁ := 2
  Γ := fun _ => Bool
  Λ := Control
  main := .scan
  σ := Option Bool
  initialState := none
  m := program

def machineStep : MachineConfig → Option MachineConfig := Turing.TM2.step program

theorem tripleStacks_get0 (i s o) : tripleStacks i s o 0=i := by simp [tripleStacks]
theorem tripleStacks_get1 (i s o) : tripleStacks i s o 1=s := by simp [tripleStacks]
theorem tripleStacks_get2 (i s o) : tripleStacks i s o 2=o := by simp [tripleStacks]
theorem update0 (i s o xs) : Function.update (tripleStacks i s o) 0 xs=tripleStacks xs s o := by
  funext k; fin_cases k <;> simp [tripleStacks]
theorem update1 (i s o xs) : Function.update (tripleStacks i s o) 1 xs=tripleStacks i xs o := by
  funext k; fin_cases k <;> simp [tripleStacks]
theorem update2 (i s o xs) : Function.update (tripleStacks i s o) 2 xs=tripleStacks i s xs := by
  funext k; fin_cases k <;> simp [tripleStacks]

def nextFlag (cfg : Config) : Option Bool :=
  if cfg.control=.restore then cfg.scratch.head? else cfg.input.head?

theorem embed_step (cfg next : Config) (h : step cfg=some next) (flag : Option Bool) :
    machineStep (embed cfg flag)=some (embed next (nextFlag cfg)) := by
  rcases cfg with ⟨control,input,scratch,output⟩
  cases control with
  | scan =>
    cases input with
    | nil => cases h; simp [machineStep,embed,program,Turing.TM2.step,Turing.TM2.stepAux,tripleStacks_get0,update0,nextFlag]
    | cons b xs => cases b <;> cases h <;> simp [machineStep,embed,program,Turing.TM2.step,Turing.TM2.stepAux,tripleStacks_get0,update0,nextFlag]
  | read =>
    cases input with
    | nil => cases h; simp [machineStep,embed,program,Turing.TM2.step,Turing.TM2.stepAux,tripleStacks_get0,update0,nextFlag]
    | cons b xs => cases h; simp [machineStep,embed,program,Turing.TM2.step,Turing.TM2.stepAux,tripleStacks_get0,tripleStacks_get1,update0,update1,nextFlag]
  | restore =>
    cases scratch with
    | nil => cases h; simp [machineStep,embed,program,Turing.TM2.step,Turing.TM2.stepAux,tripleStacks_get1,update1,nextFlag]
    | cons b xs => cases h; simp [machineStep,embed,program,Turing.TM2.step,Turing.TM2.stepAux,tripleStacks_get1,tripleStacks_get2,update1,update2,nextFlag]
  | done => simp [step] at h
  | fail => simp [step] at h

theorem embed_steps {n : Nat} {cfg final : Config} (h : Steps n cfg final) (flag : Option Bool) :
    ∃ finalFlag, Nonempty (Turing.EvalsToInTime machineStep (embed cfg flag) (some (embed final finalFlag)) n) := by
  induction h generalizing flag with
  | refl => exact ⟨flag,⟨Turing.EvalsToInTime.refl _ _⟩⟩
  | @next n a b c hs ht ih =>
    obtain ⟨f,⟨he⟩⟩ := ih (nextFlag a)
    have hfirst : Turing.EvalsToInTime machineStep (embed a flag) (some (embed b (nextFlag a))) 1 :=
      ⟨⟨1,embed_step a b hs flag⟩,Nat.le_refl _⟩
    exact ⟨f,⟨Turing.EvalsToInTime.trans machineStep 1 n _ _ _ hfirst he⟩⟩

theorem frame_machine_execution (bits tail : List Bool) :
    ∃ final, Nonempty (Turing.EvalsToInTime machineStep
      (embed (initial (BinaryEquality10.frame bits++tail)) none) (some final) (3*bits.length+3)) ∧
      machineStep final=none ∧ final.stk 0=tail ∧ final.stk 1=[] ∧ final.stk 2=bits := by
  obtain ⟨flag,⟨he⟩⟩ := embed_steps (parse_frame bits tail) none
  let final : MachineConfig := ⟨none,flag,tripleStacks tail [] bits⟩
  have hlast : Turing.EvalsToInTime machineStep (embed ⟨.done,tail,[],bits⟩ flag) (some final) 1 :=
    ⟨⟨1,rfl⟩,Nat.le_refl _⟩
  have hall := Turing.EvalsToInTime.trans machineStep (3*bits.length+2) 1 _ _ _ he hlast
  refine ⟨final,?_,rfl,tripleStacks_get0 tail [] bits,tripleStacks_get1 tail [] bits,tripleStacks_get2 tail [] bits⟩
  have ht : 1+(3*bits.length+2)=3*bits.length+3 := by omega
  rw [ht] at hall
  exact ⟨hall⟩

-- Even malformed words terminate within a linear bound. This is a field
-- parser only: acceptance/rejection of the nested D2 grammar is not asserted.
theorem arbitrary_input_machine (input : List Bool) :
    ∃ final, Nonempty (Turing.EvalsToInTime machineStep (embed (initial input) none)
      (some final) (4*input.length+3)) ∧ machineStep final=none := by
  let cfg := (execute (initial input)).1
  obtain ⟨flag,⟨he⟩⟩ := embed_steps (execute_trace (initial input)) none
  have hh : step cfg=none := execute_halts (initial input)
  have hc : cfg.control=.done ∨ cfg.control=.fail := by
    rcases cfg with ⟨c,i,s,o⟩
    cases c with
    | done => exact Or.inl rfl
    | fail => exact Or.inr rfl
    | scan => cases i with
      | nil => simp [step] at hh
      | cons b xs => cases b <;> simp [step] at hh
    | read => cases i <;> simp [step] at hh
    | restore => cases s <;> simp [step] at hh
  let final : MachineConfig := ⟨none,flag,tripleStacks cfg.input cfg.scratch cfg.output⟩
  have ht : machineStep (embed cfg flag)=some final := by
    rcases hc with hc | hc <;> simp [machineStep,embed,program,Turing.TM2.step,Turing.TM2.stepAux,hc,final]
  have hlast : Turing.EvalsToInTime machineStep (embed cfg flag) (some final) 1 :=
    ⟨⟨1,ht⟩,Nat.le_refl _⟩
  have hall := Turing.EvalsToInTime.trans machineStep (execute (initial input)).2 1 _ _ _ he hlast
  have hb := execute_bound (initial input)
  have htime : 1+(execute (initial input)).2≤4*input.length+3 := by
    change (execute (initial input)).2≤4*input.length+2 at hb
    omega
  exact ⟨final,⟨⟨hall.toEvalsTo,hall.steps_le_m.trans htime⟩⟩,rfl⟩

-- This reads the actual n-header encoding; nested lists and the full D2 parser remain separate obligations.
theorem input_header_machine {n : Nat} (g : Exec.EGraph n) (s : Exec.State n) :
    ∃ final, Nonempty (Turing.EvalsToInTime machineStep (embed (initial (InputEncoding10.input g s)) none)
      (some final) (3*n.size+3)) ∧ machineStep final=none ∧ final.stk 2=n.bits := by
  obtain ⟨f,he,hh,hi,hs,ho⟩ := frame_machine_execution n.bits
    (BinaryEquality10.frame (InputEncoding10.words (g.edges.map InputEncoding10.edgeWord))++
     BinaryEquality10.frame (InputEncoding10.words (s.map BinaryEquality10.encodePair)))
  refine ⟨f,?_,hh,ho⟩
  simpa [InputEncoding10.input,List.append_assoc,Nat.size_eq_bits_len] using he

end SmallDiameterColoring.BinaryFrame13
