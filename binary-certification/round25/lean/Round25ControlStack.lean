import Round25ControlOuter

namespace SmallDiameterColoring.SIM25.Control
open SIM24.Control
open SIM14 (Expr Program lookup)
open SIM14.Code
open SIM14.HeapControl14
open BinaryEquality10 (frame)

inductive StackLabel (p : Program) (entry : Expr)
  | outer (l : OuterLabel)
  | inside (l : FrameLabel p entry)
  | finish
  | fault
  deriving DecidableEq, Fintype

-- Keep the local outer routine's table entry definitionally uniform, including
-- its unused fault case. The composition concerns well-formed source records.
def callStackROM {n : Nat} (p : Program) (entry : Expr) (port : Fin 5 ↪ Fin n) :
    StackLabel p entry → PortStmt n (StackLabel p entry)
  | .outer l => portStmt port .outer (.inside (.prefix ⟨0,by decide⟩)) (outerROM l)
  | .inside l => portStmt port .inside .finish (frameROM p entry l)
  | .finish | .fault => .halt

theorem dispatch_call_from_stack {n : Nat} (p : Program) (entry : Expr) (port : Fin 5 ↪ Fin n)
    (h : CommonMemory14.Heap) (args : Nat) (rest : List Frame)
    (label : Nat) (body : Expr) (id : Nat)
    (field : SIM23.FrameFields p entry (.call label) [11,id]) (found : lookup p label = some body)
    (base : Fin 5 → List Bool) (tail : List (List Bool)) (r : Reg) (b : PortCfg n (StackLabel p entry))
    (rep : PortsRel port StackLabel.outer (.inside (.prefix ⟨0,by decide⟩))
      ⟨some .tag,r,addressUpdate (outerBanks base
        (InputEncoding10.words (SIM23.unaryRecord [11,id]::tail)) []) []⟩ b) :
    ∃ (pc : Fin (pool p entry).length) (c : PortCfg n (StackLabel p entry)),
      Nonempty (Turing.EvalsToInTime (Turing.TM2.step (callStackROM p entry port)) b (some c)
        (callPrefix.length+(2*id+2)+1+(3*(SIM23.unaryRecord [11,id]).length+3))) ∧
      PortsRel port StackLabel.inside .finish
        ⟨some (.exit (.enter pc)),some false,
          addressUpdate (outerBanks base (InputEncoding10.words tail) []) []⟩ c ∧
      ScratchStable port b c ∧ (pool p entry).get pc = body ∧
      dataStep p ⟨h,.retArgs args,.call label::rest⟩ = some ⟨h,.eval args body,rest⟩ := by
  let row := SIM23.unaryRecord [11,id]
  let afterOuter := addressUpdate (outerBanks base (InputEncoding10.words tail) []) row
  obtain ⟨localRun⟩ := outer_record_run base row (InputEncoding10.words tail) r
  obtain ⟨mid,⟨run⟩,rel,keeps⟩ := port_run port StackLabel.outer (.inside (.prefix ⟨0,by decide⟩))
    outerROM (callStackROM p entry port) (fun _ => rfl) rep localRun
  let mid' : PortCfg n (StackLabel p entry) := ⟨some (.inside (.prefix ⟨0,by decide⟩)),none,mid.stk⟩
  have next : Turing.EvalsToInTime (Turing.TM2.step (callStackROM p entry port)) mid (some mid') 1 := by
    refine ⟨⟨1,?_⟩,le_rfl⟩
    have pos : mid.l = some (.outer .ready) := rel.1
    have reg : mid.var = none := rel.2.1
    change Turing.TM2.step (callStackROM p entry port) mid = some mid'
    cases mid
    simp_all [mid',Turing.TM2.step,Turing.TM2.stepAux,callStackROM,outerROM,portStmt]
  have rel' : PortsRel port StackLabel.inside StackLabel.finish
      ⟨some (.prefix ⟨0,by decide⟩),none,addressUpdate (outerBanks base (InputEncoding10.words tail) []) (row++[])⟩ mid' := by
    refine ⟨rfl,rfl,?_⟩
    simpa [afterOuter] using rel.2.2
  obtain ⟨pc,c,⟨exec⟩,last,stable,bodyAt,step⟩ := source_call_record_run p entry h args rest label body id
    field found port StackLabel.inside .finish (callStackROM p entry port) (fun _ => rfl)
    (outerBanks base (InputEncoding10.words tail) []) [] none mid' rel'
  have total := Turing.EvalsToInTime.trans _ _ _ _ _ _
    (Turing.EvalsToInTime.trans _ _ _ _ _ _ run next) exec
  refine ⟨pc,c,⟨by convert total using 1; dsimp [row]; omega⟩,last,?_,bodyAt,step⟩
  exact fun j unused => (stable j unused).trans (keeps j unused)

#print axioms dispatch_call_from_stack
end SmallDiameterColoring.SIM25.Control
