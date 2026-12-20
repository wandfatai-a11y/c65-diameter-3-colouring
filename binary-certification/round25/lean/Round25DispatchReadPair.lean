import Round25DispatchPair
import Round23MemoryDispatch

namespace SmallDiameterColoring.SIM25.Dispatch
open SIM24.Control SIM14.HeapControl14 CommonMemory14 Round23.Memory
open SIM16.BinaryIndexStack (wordBanks)

inductive ProjectionPC
  | read (pc : TaggedReadPC) | inspect | parse (pc : PairPC) | done | fault
  deriving DecidableEq, Fintype

def readPort : Fin 5 ↪ Fin 7 := ⟨fun i => ⟨i.val,by omega⟩,
  fun a b eq => Fin.ext (congrArg (fun j : Fin 7 => j.val) eq)⟩

def splitIndex (i : Fin 3) : Fin 7 := if i=0 then 3 else if i=1 then 5 else 6
def splitPort : Fin 3 ↪ Fin 7 := ⟨splitIndex,by
  intro a b eq
  fin_cases a <;> fin_cases b <;> simp_all [splitIndex]⟩

def projectionProgram : ProjectionPC → PortStmt 7 ProjectionPC
  | .read pc => portStmt readPort .read .inspect (taggedReadProgram pc)
  | .inspect => .branch (· == some true)
      (.peek 3 (fun _ b => b) (.branch (· == some true)
        (.goto (fun _ => .parse .start)) (.goto (fun _ => .fault))))
      (.goto (fun _ => .fault))
  | .parse pc => portStmt splitPort .parse .done (pairProgram pc)
  | .done => .load (fun _ => some true) .halt
  | .fault => .load (fun _ => some false) .halt

def projectionStep := Turing.TM2.step projectionProgram

def projectionMachine : Turing.FinTM2 where
  K := Fin 7
  k₀ := 0
  k₁ := 5
  Γ := fun _ => Bool
  Λ := ProjectionPC
  main := .read .reverseAddr
  σ := Reg
  initialState := none
  m := projectionProgram

def projectionBanks (h : Heap) (p : Nat) (j : Fin 7) : List Bool :=
  if j=0 then heapCode h else if j=1 then inputAddress p else []

def projectionStart (h : Heap) (p : Nat) (r : Reg) : PortCfg 7 ProjectionPC :=
  ⟨some (.read .reverseAddr),r,projectionBanks h p⟩

theorem heap_projection_run (h : Heap) (p a b : Nat) (r : Reg)
    (read : readData h p = some (.pair a b)) :
    ∃ final,
      Nonempty (Turing.EvalsToInTime projectionStep (projectionStart h p r) (some final)
        (2*p+5*(heapCode h).length+2*a+2*b+19)) ∧
      final.l = none ∧ final.stk 4 = heapCode h ∧
      final.stk 5 = inputAddress a ∧ final.stk 6 = inputAddress b := by
  obtain ⟨encoded,⟨readRun⟩,stop,answer,save⟩ := tagged_read h p r
  have label : encoded.l = none := halt_label stop
  have good : encoded.var = some true := by
    by_contra fail
    simp [read, fail] at answer
  have encodedCell : encoded.stk 3 = cellCode (.pair a b) := by simpa [good,read] using answer
  have initial : PortsRel readPort ProjectionPC.read ProjectionPC.inspect
      ⟨some .reverseAddr,r,wordBanks (heapCode h) (inputAddress p) [] [] []⟩
      (projectionStart h p r) := by
    refine ⟨rfl,rfl,?_⟩
    funext j
    fin_cases j <;> rfl
  obtain ⟨inspected,⟨first⟩,rep,keep⟩ := port_run readPort ProjectionPC.read ProjectionPC.inspect
    taggedReadProgram projectionProgram (fun _ => rfl) initial readRun
  have atInspect : inspected.l = some .inspect := by simpa [label] using rep.1
  have hasFlag : inspected.var = some true := rep.2.1.trans good
  have haveHeap : inspected.stk 4 = heapCode h :=
    (congrFun rep.2.2 4).trans save
  have haveCell : inspected.stk 3 = cellCode (.pair a b) :=
    (congrFun rep.2.2 3).trans encodedCell
  have haveLeft : inspected.stk 5 = [] := keep 5 (by intro i; fin_cases i <;> decide)
  have haveRight : inspected.stk 6 = [] := keep 6 (by intro i; fin_cases i <;> decide)
  let parseStart : PortCfg 7 ProjectionPC := ⟨some (.parse .start),some true,inspected.stk⟩
  have test : Turing.EvalsToInTime projectionStep inspected (some parseStart) 1 := by
    refine ⟨⟨1,?_⟩,le_rfl⟩
    change projectionStep inspected = some parseStart
    rcases inspected with ⟨l,v,s⟩
    change l = some .inspect at atInspect
    change v = some true at hasFlag
    subst l
    subst v
    change s 3 = cellCode (.pair a b) at haveCell
    simp [projectionStep,Turing.TM2.step,projectionProgram,Turing.TM2.stepAux,
      parseStart,haveCell,cellCode]
  obtain ⟨pairRun⟩ := split_pair a b [] (some true)
  have enter : PortsRel splitPort ProjectionPC.parse ProjectionPC.done
      (pairCfg (some .start) (some true) (cellCode (.pair a b)) [] []) parseStart := by
    refine ⟨rfl,rfl,?_⟩
    funext j
    fin_cases j
    · exact haveCell
    · exact haveLeft
    · exact haveRight
  obtain ⟨decoded,⟨second⟩,out,untouched⟩ := port_run splitPort ProjectionPC.parse ProjectionPC.done
    pairProgram projectionProgram (fun _ => rfl) enter (by simpa only [List.append_nil] using pairRun)
  have atDone : decoded.l = some .done := out.1
  let final : PortCfg 7 ProjectionPC := ⟨none,some true,decoded.stk⟩
  have last : Turing.EvalsToInTime projectionStep decoded (some final) 1 := by
    refine ⟨⟨1,?_⟩,le_rfl⟩
    change projectionStep decoded = some final
    rcases decoded with ⟨l,v,s⟩
    change l = some .done at atDone
    subst l
    rfl
  have firstAnd := Turing.EvalsToInTime.trans projectionStep _ _ _ _ _ first test
  have secondAnd := Turing.EvalsToInTime.trans projectionStep _ _ _ _ _ firstAnd second
  have all := Turing.EvalsToInTime.trans projectionStep _ _ _ _ _ secondAnd last
  refine ⟨final,⟨?_⟩,rfl,?_,congrFun out.2.2 1,congrFun out.2.2 2⟩
  · convert all using 1 <;> omega
  · exact (untouched 4 (by intro i; fin_cases i <;> decide)).trans haveHeap

theorem heap_projection_fault (h : Heap) (p : Nat) (r : Reg)
    (invalid : ∀ a b, readData h p ≠ some (.pair a b)) :
    ∃ final,
      Nonempty (Turing.EvalsToInTime projectionStep (projectionStart h p r) (some final)
        (2*p+5*(heapCode h).length+13)) ∧
      final.l = none ∧ final.var = some false ∧ final.stk 4 = heapCode h := by
  obtain ⟨encoded,⟨readRun⟩,stop,answer,save⟩ := tagged_read h p r
  have label : encoded.l = none := halt_label stop
  have initial : PortsRel readPort ProjectionPC.read ProjectionPC.inspect
      ⟨some .reverseAddr,r,wordBanks (heapCode h) (inputAddress p) [] [] []⟩
      (projectionStart h p r) := by
    refine ⟨rfl,rfl,?_⟩
    funext j
    fin_cases j <;> rfl
  obtain ⟨inspected,⟨first⟩,rep,_⟩ := port_run readPort ProjectionPC.read ProjectionPC.inspect
    taggedReadProgram projectionProgram (fun _ => rfl) initial readRun
  have atInspect : inspected.l = some .inspect := by simpa [label] using rep.1
  have haveHeap : inspected.stk 4 = heapCode h := (congrFun rep.2.2 4).trans save
  have observed : (if inspected.var=some true then some (inspected.stk 3) else none) =
      (readData h p).map cellCode := by
    simpa only [rep.2.1,show inspected.stk 3 = encoded.stk 3 from congrFun rep.2.2 3] using answer
  have rejected : inspected.var ≠ some true ∨ (inspected.stk 3).head? = some false := by
    by_cases success : inspected.var = some true
    · right
      cases found : readData h p with
      | none => simp [success,found] at observed
      | some c =>
        cases c with
        | pair a b => exact False.elim (invalid a b found)
        | atom n =>
          have cell : inspected.stk 3 = cellCode (.atom n) := by simpa [success,found] using observed
          simp [cell,cellCode]
    · exact Or.inl success
  have inspectStep : ∃ next, projectionStep inspected = some next ∧
      next.l = some .fault ∧ next.stk = inspected.stk := by
    rcases inspected with ⟨pc,v,s⟩
    change pc = some .inspect at atInspect
    subst pc
    by_cases yes : v = some true
    · have bit : (s 3).head? = some false := rejected.resolve_left (fun no => no yes)
      refine ⟨⟨.some .fault,some false,s⟩,?_,rfl,rfl⟩
      simp [projectionStep,Turing.TM2.step,projectionProgram,Turing.TM2.stepAux,yes,bit]
    · refine ⟨⟨.some .fault,v,s⟩,?_,rfl,rfl⟩
      have test : (v == some true) = false := by simpa using yes
      simp [projectionStep,Turing.TM2.step,projectionProgram,Turing.TM2.stepAux,test]
  obtain ⟨next,check,nextLabel,same⟩ := inspectStep
  let final : PortCfg 7 ProjectionPC := ⟨none,some false,next.stk⟩
  have lastCheck : projectionStep next = some final := by
    rcases next with ⟨pc,v,s⟩
    change pc = some .fault at nextLabel
    subst pc
    rfl
  have mid : Turing.EvalsToInTime projectionStep inspected (some next) 1 := ⟨⟨1,check⟩,le_rfl⟩
  have last : Turing.EvalsToInTime projectionStep next (some final) 1 := ⟨⟨1,lastCheck⟩,le_rfl⟩
  have all := Turing.EvalsToInTime.trans projectionStep _ _ _ _ _
    (Turing.EvalsToInTime.trans projectionStep _ _ _ _ _ first mid) last
  refine ⟨final,⟨?_⟩,rfl,rfl,(congrFun same 4).trans haveHeap⟩
  convert all using 1 <;> omega

theorem projection_data_step (P : SIM14.Program) (h : Heap) (rest : List Frame)
    (p a b : Nat) (field : Fin 2) (read : readData h p = some (.pair a b)) :
    let value := if field.val = 0 then a else b
    dataStep P ⟨h,.ret p,SIM23.projectFrame field::rest⟩ = some ⟨h,.ret value,rest⟩ ∧
    ∃ final,
      Nonempty (Turing.EvalsToInTime projectionStep (projectionStart h p none) (some final)
        (2*p+5*(heapCode h).length+2*a+2*b+19)) ∧
      final.l = none ∧ final.stk 4 = heapCode h ∧
      final.stk (if field.val=0 then 5 else 6) = inputAddress value := by
  obtain ⟨final,run,stop,save,left,right⟩ := heap_projection_run h p a b none read
  refine ⟨?_,final,run,stop,save,?_⟩
  · fin_cases field <;> simp [SIM23.projectFrame,dataStep,read]
  · fin_cases field
    · exact left
    · exact right

theorem variable_zero_data_step (P : SIM14.Program) (h : Heap) (rest : List Frame)
    (p a b : Nat) (read : readData h p = some (.pair a b)) :
    dataStep P ⟨h,.eval p (.var 0),rest⟩ = some ⟨h,.ret a,rest⟩ ∧
    ∃ final,
      Nonempty (Turing.EvalsToInTime projectionStep (projectionStart h p none) (some final)
        (2*p+5*(heapCode h).length+2*a+2*b+19)) ∧
      final.l = none ∧ final.stk 4 = heapCode h ∧ final.stk 5 = inputAddress a := by
  obtain ⟨final,run,stop,save,left,_⟩ := heap_projection_run h p a b none read
  exact ⟨by simp [dataStep,readListData,read],final,run,stop,save,left⟩

#print axioms heap_projection_run
#print axioms heap_projection_fault
#print axioms projection_data_step
#print axioms variable_zero_data_step
end SmallDiameterColoring.SIM25.Dispatch
