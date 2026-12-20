import Round24ControlPorts
import Round24ControlTransfer
import Round23Memory


namespace SmallDiameterColoring.SIM24.Control
open SIM16
open SIM16.UnaryAddress (unaryReference unaryReference_length)
open SIM16.BinaryIndexStack (wordBanks)
open CommonMemory14 SIM14.HeapControl14 Round23.Memory

inductive TaggedReadPC
  | reverseAddr | strip | restoreAddr
  | read (c : BinaryIndexStack.Control)
  | done | fault
  deriving DecidableEq, Fintype

def taggedReadProgram : TaggedReadPC → Stmt TaggedReadPC
  | .reverseAddr => move 1 2 .reverseAddr .strip
  | .strip => .pop 2 (fun _ b => b) (.branch (· == some true)
      (.goto (fun _ => .restoreAddr)) (.goto (fun _ => .fault)))
  | .restoreAddr => move 2 1 .restoreAddr (.read .copyScan)
  | .read c => routeStmt TaggedReadPC.read .done (BinaryIndexStack.program c)
  | .done | .fault => .halt

def taggedReadStep := Turing.TM2.step taggedReadProgram

private theorem addressBanks (h x y : List Bool) :
    keepTwo 1 2 (wordBanks h [] [] [] []) x y = wordBanks h x y [] [] ∧
    keepTwo 2 1 (wordBanks h [] [] [] []) x y = wordBanks h y x [] [] := by
  refine ⟨?_,?_⟩ <;> funext k <;> fin_cases k <;> simp [keepTwo,wordBanks]

def inputAddress (p : Nat) := unaryReference p ++ [true]

theorem strip_address (heap : List Bool) (p : Nat) (r : Reg) :
    Nonempty (Turing.EvalsToInTime taggedReadStep
      ⟨some .reverseAddr,r,wordBanks heap (inputAddress p) [] [] []⟩
      (some ⟨some (.read .copyScan),none,wordBanks heap (unaryReference p) [] [] []⟩)
      (2*p+4)) := by
  let addr := unaryReference p
  have h0 := (addressBanks heap (inputAddress p) []).1
  have h1 := (addressBanks heap [] (true::addr.reverse)).1
  have h2 := (addressBanks heap addr.reverse []).2
  have h3 := (addressBanks heap [] addr).2
  have reverseEq : (inputAddress p).reverse = true::addr.reverse := by
    simp [inputAddress,addr]
  have pull := move_run taggedReadProgram 1 2 (by decide) .reverseAddr .strip rfl
    (wordBanks heap [] [] [] []) (inputAddress p) [] r
  have pull' : Turing.EvalsToInTime taggedReadStep
      ⟨some .reverseAddr,r,wordBanks heap (inputAddress p) [] [] []⟩
      (some ⟨some .strip,none,wordBanks heap [] (true::addr.reverse) [] []⟩) (p+2) := by
    rw [h0,List.append_nil,reverseEq,h1] at pull
    simpa [inputAddress,unaryReference_length,Nat.add_assoc] using pull
  have remove : Turing.EvalsToInTime taggedReadStep
      ⟨some .strip,none,wordBanks heap [] (true::addr.reverse) [] []⟩
      (some ⟨some .restoreAddr,some true,wordBanks heap [] addr.reverse [] []⟩) 1 := by
    apply one
    simp [taggedReadProgram,Turing.TM2.step,Turing.TM2.stepAux,
      BinaryIndexStack.get2,BinaryIndexStack.update2]
  have restore := move_run taggedReadProgram 2 1 (by decide) .restoreAddr (.read .copyScan) rfl
    (wordBanks heap [] [] [] []) addr.reverse [] (some true)
  have restore' : Turing.EvalsToInTime taggedReadStep
      ⟨some .restoreAddr,some true,wordBanks heap [] addr.reverse [] []⟩
      (some ⟨some (.read .copyScan),none,wordBanks heap (unaryReference p) [] [] []⟩) (p+1) := by
    simpa [List.reverse_reverse,List.append_nil,h2,h3,addr,unaryReference_length] using restore
  have both := Turing.EvalsToInTime.trans taggedReadStep _ _ _ _ _ pull' remove
  refine ⟨?_⟩
  convert Turing.EvalsToInTime.trans taggedReadStep _ _ _ _ _ both restore' using 1 <;> omega

theorem tagged_read (h : Heap) (p : Nat) (r : Reg) :
    ∃ final, Nonempty (Turing.EvalsToInTime taggedReadStep
      ⟨some .reverseAddr,r,wordBanks (heapCode h) (inputAddress p) [] [] []⟩
      (some final) (2*p+5*(heapCode h).length+11)) ∧
      taggedReadStep final = none ∧
      (if final.var=some true then some (final.stk 3) else none) = (readData h p).map cellCode ∧
      final.stk 4 = heapCode h := by
  obtain ⟨before⟩ := strip_address (heapCode h) p r
  obtain ⟨b,⟨runB⟩,stopB,answerB,heapB⟩ := read_pointer_binary h p
  have scan := route_run TaggedReadPC.read .done BinaryIndexStack.program taggedReadProgram
    (fun _ => rfl) runB
  have scan' : Turing.EvalsToInTime taggedReadStep
      ⟨some (.read .copyScan),none,wordBanks (heapCode h) (unaryReference p) [] [] []⟩
      (some (routeCfg TaggedReadPC.read .done b)) (5*(heapCode h).length+6) := scan
  let final : Cfg TaggedReadPC := ⟨none,b.var,b.stk⟩
  have last : Turing.EvalsToInTime taggedReadStep (routeCfg TaggedReadPC.read .done b) (some final) 1 := by
    apply one
    simp [taggedReadStep,routeCfg,halt_label stopB,taggedReadProgram,final,Turing.TM2.step]
  refine ⟨final,⟨?_⟩,rfl,answerB,heapB⟩
  have both := Turing.EvalsToInTime.trans taggedReadStep _ _ _ _ _ before scan'
  convert Turing.EvalsToInTime.trans taggedReadStep _ _ _ _ _ both last using 1 <;> omega

#print axioms strip_address
#print axioms tagged_read
end SmallDiameterColoring.SIM24.Control
