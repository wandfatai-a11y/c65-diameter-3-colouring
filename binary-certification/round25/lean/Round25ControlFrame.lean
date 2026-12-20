import Round25ControlCall

namespace SmallDiameterColoring.SIM25.Control
open SIM24.Control
open SIM14 (Expr Program lookup)
open SIM14.Code
open SIM14.HeapControl14
open SIM16.UnaryAddress (unaryReference)
open BinaryEquality10 (frame)

-- The first frame field is the constant source tag for a call. The final
-- true starts the second (dynamic in execution) unary field.
def callPrefix : List Bool := true :: (frame (unaryReference 11) ++ [true])

inductive FrameLabel (p : Program) (entry : Expr)
  | prefix (i : Fin callPrefix.length)
  | data (i : Fin ((labelPool p entry).length+1))
  | bit (i : Fin ((labelPool p entry).length+1))
  | endRecord (i : Fin ((labelPool p entry).length+1))
  | exit (next : CallLabel p entry)
  deriving DecidableEq, Fintype

def frameROM (p : Program) (entry : Expr) : FrameLabel p entry → Stmt (FrameLabel p entry)
  | .prefix i => .pop 1 (fun _ b => b) (.goto (fun b =>
      if b = some (callPrefix.get i) then
        if h : i.val+1 < callPrefix.length then .prefix ⟨i.val+1,h⟩ else .data ⟨0,by omega⟩
      else .exit .fault))
  | .data i => .pop 1 (fun _ b => b) (.goto (fun b =>
      if b = some true then .bit i else if b = some false then .endRecord i else .exit .fault))
  | .bit i => .pop 1 (fun _ b => b) (.goto (fun b =>
      if b = some false then
        if h : i.val+1 < (labelPool p entry).length+1 then .data ⟨i.val+1,h⟩ else .exit .fault
      else .exit .fault))
  | .endRecord i => .pop 1 (fun _ b => b) (.goto (fun b =>
      if b = some false then .exit (onMatch p entry i.val) else .exit .fault))
  | .exit _ => .halt

def frameMachine (p : Program) (entry : Expr) : Turing.FinTM2 where
  K := Fin 5
  Γ := fun _ => Bool
  Λ := FrameLabel p entry
  σ := Reg
  k₀ := 1
  k₁ := 1
  main := .prefix ⟨0, by decide⟩
  initialState := none
  m := frameROM p entry

private def readData (p : Program) (entry : Expr) (banks : Fin 5 → List Bool)
    (i : Fin ((labelPool p entry).length+1)) (n : Nat)
    (within : i.val+n ≤ (labelPool p entry).length) (suffix : List Bool) (r : Reg) :
    Turing.EvalsToInTime (Turing.TM2.step (frameROM p entry))
      ⟨some (.data i),r,addressUpdate banks (frame (unaryReference n)++false::suffix)⟩
      (some ⟨some (.exit (onMatch p entry (i.val+n))),some false,addressUpdate banks suffix⟩)
      (2*n+2) := by
  induction n generalizing i r with
  | zero =>
    have fst : Turing.EvalsToInTime (Turing.TM2.step (frameROM p entry))
        ⟨some (.data i),r,addressUpdate banks (false::false::suffix)⟩
        (some ⟨some (.endRecord i),some false,addressUpdate banks (false::suffix)⟩) 1 := by
      apply one
      simp [frameROM,addressUpdate,Turing.TM2.step,Turing.TM2.stepAux]
    have snd : Turing.EvalsToInTime (Turing.TM2.step (frameROM p entry))
        ⟨some (.endRecord i),some false,addressUpdate banks (false::suffix)⟩
        (some ⟨some (.exit (onMatch p entry i.val)),some false,addressUpdate banks suffix⟩) 1 := by
      apply one
      simp [frameROM,addressUpdate,Turing.TM2.step,Turing.TM2.stepAux]
    simpa [unaryReference,frame] using Turing.EvalsToInTime.trans _ _ _ _ _ _ fst snd
  | succ n ih =>
    let j : Fin ((labelPool p entry).length+1) := ⟨i.val+1,by omega⟩
    let tail := frame (unaryReference n)++false::suffix
    have fst : Turing.EvalsToInTime (Turing.TM2.step (frameROM p entry))
        ⟨some (.data i),r,addressUpdate banks (true::false::tail)⟩
        (some ⟨some (.bit i),some true,addressUpdate banks (false::tail)⟩) 1 := by
      apply one
      simp [frameROM,addressUpdate,Turing.TM2.step,Turing.TM2.stepAux]
    have snd : Turing.EvalsToInTime (Turing.TM2.step (frameROM p entry))
        ⟨some (.bit i),some true,addressUpdate banks (false::tail)⟩
        (some ⟨some (.data j),some false,addressUpdate banks tail⟩) 1 := by
      apply one
      have good : i.val+1 < (labelPool p entry).length+1 := j.isLt
      simp [frameROM,addressUpdate,Turing.TM2.step,Turing.TM2.stepAux,good,j]
    have rel := ih j (by dsimp [j]; omega) (some false)
    have joined := Turing.EvalsToInTime.trans _ _ _ _ _ _
      (Turing.EvalsToInTime.trans _ _ _ _ _ _ fst snd) rel
    simpa [tail,j,unaryReference,List.replicate_succ,frame,Nat.add_comm,Nat.add_left_comm,
      Nat.mul_succ] using joined

private def readPrefix (p : Program) (entry : Expr) (banks : Fin 5 → List Bool)
    (fuel : Nat) (i : Fin callPrefix.length) (size : i.val+fuel+1 = callPrefix.length)
    (suffix : List Bool) (r : Reg) :
    Turing.EvalsToInTime (Turing.TM2.step (frameROM p entry))
      ⟨some (.prefix i),r,addressUpdate banks (callPrefix.drop i.val++suffix)⟩
      (some ⟨some (.data ⟨0,by omega⟩),some true,addressUpdate banks suffix⟩) (fuel+1) := by
  have split (pos : Fin callPrefix.length) :
      callPrefix.drop pos.val = callPrefix.get pos :: callPrefix.drop (pos.val+1) := by
    simpa only [List.get_eq_getElem] using List.drop_eq_getElem_cons (l := callPrefix) pos.isLt
  induction fuel generalizing i r with
  | zero =>
    have endPos : i.val+1 = callPrefix.length := by omega
    have lastBit : callPrefix.get i = true := by
      have eq : i = ⟨callPrefix.length-1,by decide⟩ := Fin.ext (by change i.val = callPrefix.length-1; omega)
      rw [eq]
      decide
    apply one
    rw [split i]
    simpa [endPos,frameROM,addressUpdate,Turing.TM2.step,Turing.TM2.stepAux] using lastBit
  | succ fuel ih =>
    let j : Fin callPrefix.length := ⟨i.val+1,by omega⟩
    have next : Turing.EvalsToInTime (Turing.TM2.step (frameROM p entry))
        ⟨some (.prefix i),r,addressUpdate banks (callPrefix.drop i.val++suffix)⟩
        (some ⟨some (.prefix j),some (callPrefix.get i),
          addressUpdate banks (callPrefix.drop j.val++suffix)⟩) 1 := by
      apply one
      have good : i.val+1 < callPrefix.length := j.isLt
      rw [split i]
      simp [frameROM,addressUpdate,Turing.TM2.step,Turing.TM2.stepAux,good,j]
    simpa [Nat.add_comm,Nat.add_left_comm] using
      Turing.EvalsToInTime.trans _ _ _ _ _ _ next (ih j (by dsimp [j]; omega) _)

/-- Consume the actual source call record on bank 1. The payload and suffix
    are separated by the archived record delimiter, so the suffix is untouched. -/
theorem call_record_run (p : Program) (entry : Expr) (banks : Fin 5 → List Bool)
    (id : Nat) (within : id < (labelPool p entry).length) (suffix : List Bool) (r : Reg) :
    Nonempty (Turing.EvalsToInTime (Turing.TM2.step (frameROM p entry))
      ⟨some (.prefix ⟨0,by decide⟩),r,addressUpdate banks (SIM23.unaryRecord [11,id]++suffix)⟩
      (some ⟨some (.exit (onMatch p entry id)),some false,addressUpdate banks suffix⟩)
      (callPrefix.length+(2*id+2))) := by
  let tail := frame (unaryReference id)++false::suffix
  have len : callPrefix.length-1+1 = callPrefix.length := by decide
  have prep := readPrefix p entry banks (callPrefix.length-1) ⟨0,by decide⟩ (by decide) tail r
  have data := readData p entry banks ⟨0,by omega⟩ id (by simp; omega) suffix (some true)
  have joined := Turing.EvalsToInTime.trans _ _ _ _ _ _ prep data
  refine ⟨?_⟩
  simpa [tail,len,callPrefix,SIM23.unaryRecord,InputEncoding10.words,List.append_assoc,Nat.add_comm] using joined

theorem frameROM_depth (p : Program) (entry : Expr) (l : FrameLabel p entry) :
    instructionDepth (frameROM p entry l) ≤ 2 := by
  cases l <;> simp [frameROM,instructionDepth]

/-- Source call dispatch from its archived field encoding, using real tape
    operations, with no address extraction or lookup at runtime outside the ROM. -/
theorem source_call_record_run {n : Nat} {L : Type}
    (p : Program) (entry : Expr) (h : CommonMemory14.Heap) (args : Nat) (rest : List Frame)
    (label : Nat) (body : Expr) (id : Nat)
    (field : SIM23.FrameFields p entry (.call label) [11,id]) (found : lookup p label = some body)
    (port : Fin 5 ↪ Fin n) (route : FrameLabel p entry → L) (ret : L)
    (m : L → PortStmt n L)
    (table : ∀ l, m (route l) = portStmt port route ret (frameROM p entry l))
    (banks : Fin 5 → List Bool) (suffix : List Bool) (r : Reg) (b : PortCfg n L)
    (rep : PortsRel port route ret
      ⟨some (.prefix ⟨0,by decide⟩),r,addressUpdate banks (SIM23.unaryRecord [11,id]++suffix)⟩ b) :
    ∃ (pc : Fin (pool p entry).length) (c : PortCfg n L),
      Nonempty (Turing.EvalsToInTime (Turing.TM2.step m) b (some c) (callPrefix.length+(2*id+2))) ∧
      PortsRel port route ret ⟨some (.exit (.enter pc)),some false,addressUpdate banks suffix⟩ c ∧
      ScratchStable port b c ∧ (pool p entry).get pc = body ∧
      dataStep p ⟨h,.retArgs args,.call label::rest⟩ = some ⟨h,.eval args body,rest⟩ := by
  cases field with
  | call position =>
    obtain ⟨within,_⟩ := List.getElem?_eq_some_iff.mp position
    obtain ⟨localRun⟩ := call_record_run p entry banks id within suffix r
    have hit := bodyPC_correct p entry label
    rw [found] at hit
    obtain ⟨pc,hpc,rendered⟩ := Option.map_eq_some_iff.mp hit
    have chosen : onMatch p entry id = .enter pc := by
      simp [onMatch,SIM23.Position] at position ⊢
      rw [position]
      simp [hpc]
    obtain ⟨c,run,next,keep⟩ := port_run port route ret (frameROM p entry) m table rep localRun
    exact ⟨pc,c,run,by simpa [chosen] using next,keep,rendered,by simp [dataStep,found]⟩

#print axioms call_record_run
#print axioms source_call_record_run
end SmallDiameterColoring.SIM25.Control
