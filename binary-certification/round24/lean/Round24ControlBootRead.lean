import Round24ControlPorts
import Round24ControlTaggedRead
import Round24Loader

namespace SmallDiameterColoring.SIM24.Control
open SIM16
open SIM16.UnaryAddress (unaryReference unaryReference_length)
open SIM16.BinaryIndexStack (wordBanks)
open CommonMemory14 SIM14.HeapControl14 Round23.Memory

def loaderPorts : Fin 6 ↪ Fin 6 := Function.Embedding.refl _

def taggedReaderPorts : Fin 5 ↪ Fin 6 :=
  ⟨fun i => if i=0 then 5 else if i=1 then 1 else if i=2 then 3 else if i=3 then 4 else 0,
    by decide⟩

inductive BootPC
  | loader (c : Loader.Label)
  | lookup (c : TaggedReadPC)
  | terminal
  deriving DecidableEq, Fintype

def bootProgram : BootPC → PortStmt 6 BootPC
  | .loader c => portStmt loaderPorts BootPC.loader (.lookup .reverseAddr) (Loader.program c)
  | .lookup c => portStmt taggedReaderPorts BootPC.lookup .terminal (taggedReadProgram c)
  | .terminal => .halt

def bootReadMachine : Turing.FinTM2 where
  K := Fin 6
  k₀ := 0
  k₁ := 4
  Γ := fun _ => Bool
  Λ := BootPC
  main := .loader .scan
  σ := Reg
  initialState := none
  m := bootProgram

def bootStep := Turing.TM2.step bootProgram

theorem load_read_root (v : SIM14.Value) :
    let init := initialize15 [] v
    let L := (Loader.wire v).length
    ∃ final,
      Nonempty (Turing.EvalsToInTime bootStep (Turing.initList bootReadMachine (Loader.wire v))
        (some final) (220*(L+1)^2+2*init.root+5*(heapCode init.memory).length+12)) ∧
      bootStep final = none ∧
      (if final.var=some true then some (final.stk 4) else none) =
        (readData init.memory init.root).map cellCode ∧
      final.stk 0 = heapCode init.memory ∧
      InputBuild15 [] v init.memory init.root init.cost := by
  let init := initialize15 [] v
  obtain ⟨l,⟨loadRun⟩,stopL,l5,l1,l0,l3,l4,build⟩ := Loader.load_value v
  have initialRel : PortsRel loaderPorts BootPC.loader (.lookup .reverseAddr)
      (Turing.initList Loader.machine (Loader.wire v)) (Turing.initList bootReadMachine (Loader.wire v)) :=
    ⟨rfl,rfl,rfl⟩
  obtain ⟨mid,⟨boot⟩,hm,_⟩ := port_run loaderPorts BootPC.loader (.lookup .reverseAddr)
    Loader.program bootProgram (fun _ => rfl) initialRel loadRun
  have stop' : l.l=none := by cases l with | mk pc r s => cases pc <;> simp_all [Loader.step,Turing.TM2.step]
  let readStart : Cfg TaggedReadPC :=
    ⟨some .reverseAddr,l.var,wordBanks (heapCode init.memory) (Loader.refWord init.root) [] [] []⟩
  have middleRel : PortsRel taggedReaderPorts BootPC.lookup .terminal readStart mid := by
    refine ⟨?_,hm.2.1,?_⟩
    · simpa [PortsRel,readStart,stop'] using hm.1
    · have eq : mid.stk = l.stk := hm.2.2
      rw [eq]
      funext i
      fin_cases i <;> simp [ports,taggedReaderPorts,readStart,wordBanks,l0,l1,l3,l4,l5,init]
  obtain ⟨reader,⟨readRun⟩,rStop,answer,kept⟩ := tagged_read init.memory init.root l.var
  obtain ⟨output,⟨readWhole⟩,outRel,_⟩ := port_run taggedReaderPorts BootPC.lookup .terminal
    taggedReadProgram bootProgram (fun _ => rfl) middleRel readRun
  let final : PortCfg 6 BootPC := ⟨none,output.var,output.stk⟩
  have last : Turing.EvalsToInTime bootStep output (some final) 1 := by
    have loc : output.l=some .terminal := by simpa [halt_label rStop] using outRel.1
    refine ⟨⟨1,?_⟩,le_rfl⟩
    change bootStep output = some final
    cases output
    simp_all [bootStep,bootProgram,final,Turing.TM2.step]
  have exactOutput : output.stk 4 = reader.stk 3 := congrFun outRel.2.2 3
  have exactHeap : output.stk 0 = reader.stk 4 := congrFun outRel.2.2 4
  refine ⟨final,⟨?_⟩,rfl,?_,exactHeap.trans kept,build⟩
  · have both := Turing.EvalsToInTime.trans bootStep _ _ _ _ _ boot readWhole
    convert Turing.EvalsToInTime.trans bootStep _ _ _ _ _ both last using 1 <;>
      dsimp [init] <;> omega
  · simpa [final,outRel.2.1,exactOutput] using answer

theorem load_read_root_quadratic (v : SIM14.Value) :
    let init := initialize15 [] v
    let L := (Loader.wire v).length
    ∃ final,
      Nonempty (Turing.EvalsToInTime bootStep (Turing.initList bootReadMachine (Loader.wire v))
        (some final) (1234*(L+1)^2)) ∧
      bootStep final = none ∧
      (if final.var=some true then some (final.stk 4) else none) =
        (readData init.memory init.root).map cellCode ∧
      final.stk 0 = heapCode init.memory ∧
      InputBuild15 [] v init.memory init.root init.cost := by
  let init := initialize15 [] v
  let L := (Loader.wire v).length
  obtain ⟨final,⟨run⟩,halt,read,heap,build⟩ := load_read_root v
  have root : init.root ≤ L := by
    have ptr := (initialize_representation15 [] v).1.address_bound
    have len := Loader.initialized_length [] v
    simp only [List.length_nil,Nat.zero_add] at len
    have nodes := Loader.nodes_weight v
    have weight := Loader.input_weight_wire v
    dsimp [init,L]
    omega
  have hs : (heapCode init.memory).length ≤ 200*(L+1)^2 := Loader.heap_bound v
  have hp : L+1 ≤ (L+1)^2 := Nat.le_pow (by decide)
  have price : 220*(L+1)^2+2*init.root+5*(heapCode init.memory).length+12 ≤
      1234*(L+1)^2 := by nlinarith
  exact ⟨final,⟨⟨run.toEvalsTo,run.steps_le_m.trans price⟩⟩,halt,read,heap,build⟩


private def bootFuel : Nat → PortCfg 6 BootPC → PortCfg 6 BootPC
  | 0, cfg => cfg
  | n+1, cfg =>
    match bootStep cfg with
    | none => cfg
    | some next => bootFuel n next

private def smokeBootRead (v : SIM14.Value) : Bool :=
  let init := initialize15 [] v
  let h := heapCode init.memory
  let wire := Loader.wire v
  let final := bootFuel (220*(wire.length+1)^2+2*init.root+5*h.length+12)
    (Turing.initList bootReadMachine wire)
  let answer := if final.var = some true then some (final.stk 4) else none
  (bootStep final).isNone && (final.stk 0 == h) &&
    (answer == (readData init.memory init.root).map cellCode)

#guard smokeBootRead .nil
#guard smokeBootRead (.pair (.nat 5) (.pair (.nat 0) .nil))

#print axioms load_read_root
#print axioms load_read_root_quadratic
end SmallDiameterColoring.SIM24.Control
