import Round25ControlFrame

namespace SmallDiameterColoring.SIM25.Control
open SIM24.Control
open BinaryEquality10 (frame)

inductive OuterLabel
  | tag | marker | payload | reverse | ready | fault
  deriving DecidableEq, Fintype

def outerROM : OuterLabel → Stmt OuterLabel
  | .tag => .pop 2 (fun _ b => b) (.goto (fun b => if b = some true then .marker else .fault))
  | .marker => .pop 2 (fun _ b => b) (.goto (fun b =>
      if b = some true then .payload else if b = some false then .reverse else .fault))
  | .payload => .pop 2 (fun _ b => b) (.branch Option.isNone (.goto (fun _ => .fault))
      (.push 3 (fun b => b.getD false) (.goto (fun _ => .marker))))
  | .reverse => move 3 1 .reverse .ready
  | .ready | .fault => .halt

def outerBanks (base : Fin 5 → List Bool) (input rev : List Bool) : Fin 5 → List Bool :=
  keepTwo 2 3 base input rev

private theorem outer_source (base : Fin 5 → List Bool) (input rev : List Bool) :
    outerBanks base input rev 2 = input := by simp [outerBanks,keepTwo]

private theorem outer_scratch (base : Fin 5 → List Bool) (input rev : List Bool) :
    outerBanks base input rev 3 = rev := by simp [outerBanks,keepTwo]

private theorem outer_update_source (base : Fin 5 → List Bool) (input rev next : List Bool) :
    Function.update (outerBanks base input rev) 2 next = outerBanks base next rev := by
  funext i
  by_cases h₂ : i = 2
  · subst i; simp [outer_source]
  by_cases h₃ : i = 3
  · subst i; simp [outer_scratch]
  simp [outerBanks,keepTwo,h₂,h₃]

private theorem outer_update_scratch (base : Fin 5 → List Bool) (input rev next : List Bool) :
    Function.update (outerBanks base input rev) 3 next = outerBanks base input next := by
  simp [outerBanks,keepTwo,Function.update_idem]

private def peelOuter (base : Fin 5 → List Bool) (row rest reverse : List Bool) (r : Reg) :
    Turing.EvalsToInTime (Turing.TM2.step outerROM)
      ⟨some .marker,r,outerBanks base (frame row++rest) reverse⟩
      (some ⟨some .reverse,some false,outerBanks base rest (row.reverse++reverse)⟩)
      (2*row.length+1) := by
  induction row generalizing reverse r with
  | nil =>
    apply one
    simp [outerROM,outer_source,outer_update_source,frame,Turing.TM2.step,Turing.TM2.stepAux]
  | cons b row ih =>
    have marker : Turing.EvalsToInTime (Turing.TM2.step outerROM)
        ⟨some .marker,r,outerBanks base (true::b::(frame row++rest)) reverse⟩
        (some ⟨some .payload,some true,outerBanks base (b::(frame row++rest)) reverse⟩) 1 := by
      apply one
      simp [outerROM,outer_source,outer_update_source,Turing.TM2.step,Turing.TM2.stepAux]
    have payload : Turing.EvalsToInTime (Turing.TM2.step outerROM)
        ⟨some .payload,some true,outerBanks base (b::(frame row++rest)) reverse⟩
        (some ⟨some .marker,some b,outerBanks base (frame row++rest) (b::reverse)⟩) 1 := by
      apply one
      simp [outerROM,outer_source,outer_scratch,outer_update_source,outer_update_scratch,
        Turing.TM2.step,Turing.TM2.stepAux]
    have joined := Turing.EvalsToInTime.trans _ _ _ _ _ _
      (Turing.EvalsToInTime.trans _ _ _ _ _ _ marker payload) (ih (b::reverse) (some b))
    simpa [frame,List.reverse_cons,List.append_assoc,Nat.mul_succ,Nat.add_assoc,Nat.add_comm,
      Nat.add_left_comm] using joined

private theorem toMove (base : Fin 5 → List Bool) (rest row out : List Bool) :
    keepTwo 3 1 (Function.update base 2 rest) row out =
      addressUpdate (outerBanks base rest row) out := rfl

/-- Remove exactly the top outer word while preserving its contents on a
    separate bank and the encoded continuation on bank 2. The physical cost
    includes every delimiter, payload bit and temporary reversal. -/
theorem outer_record_run (base : Fin 5 → List Bool) (row rest : List Bool) (r : Reg) :
    Nonempty (Turing.EvalsToInTime (Turing.TM2.step outerROM)
      ⟨some .tag,r,addressUpdate (outerBanks base (true::(frame row++rest)) []) []⟩
      (some ⟨some .ready,none,addressUpdate (outerBanks base rest []) row⟩)
      (3*row.length+3)) := by
  let base' := addressUpdate base []
  have relocate (input rev : List Bool) : outerBanks base' input rev =
      addressUpdate (outerBanks base input rev) [] := by
    funext k
    by_cases a : k = 1
    · subst k; simp [base',outerBanks,keepTwo,addressUpdate]
    by_cases b : k = 2
    · subst k; simp [base',outerBanks,keepTwo,addressUpdate,a]
    by_cases c : k = 3
    · subst k; simp [base',outerBanks,keepTwo,addressUpdate,a,b]
    simp [base',outerBanks,keepTwo,addressUpdate,a,b,c]
  have skip : Turing.EvalsToInTime (Turing.TM2.step outerROM)
      ⟨some .tag,r,outerBanks base' (true::(frame row++rest)) []⟩
      (some ⟨some .marker,some true,outerBanks base' (frame row++rest) []⟩) 1 := by
    apply one
    simp [outerROM,outer_source,outer_update_source,Turing.TM2.step,Turing.TM2.stepAux]
  have peel := peelOuter base' row rest [] (some true)
  have back := move_run outerROM 3 1 (by decide) .reverse .ready rfl
    (Function.update base 2 rest) row.reverse [] (some false)
  have back' : Turing.EvalsToInTime (Turing.TM2.step outerROM)
      ⟨some .reverse,some false,outerBanks base' rest (row.reverse++[])⟩
      (some ⟨some .ready,none,addressUpdate (outerBanks base rest []) row⟩) (row.length+1) := by
    simpa [toMove,relocate] using back
  have finalRun := Turing.EvalsToInTime.trans _ _ _ _ _ _
    (Turing.EvalsToInTime.trans _ _ _ _ _ _ skip peel) back'
  have cost : row.length+1+(2*row.length+1+1) = 3*row.length+3 := by omega
  exact ⟨by simpa [relocate,cost] using finalRun⟩

#print axioms outer_record_run
end SmallDiameterColoring.SIM25.Control
