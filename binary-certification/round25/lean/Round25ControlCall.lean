import Round24ControlTransfer
import Round24ControlPorts
import Round23MixedControl

namespace SmallDiameterColoring.SIM25.Control
open SIM24.Control
open SIM14 (Expr Program lookup)
open SIM14.Code
open SIM14.HeapControl14
open SIM16.UnaryAddress (unaryReference)

-- The body of the first matching procedure begins at this position in the
-- flattened procedure forest. This is computed when constructing the table.
def bodyOffset : Program → Nat → Option Nat
  | [], _ => none
  | (tag,body)::rest, key =>
    if tag = key then some 0
    else (bodyOffset rest key).map ((subcodes body).length + ·)

private theorem code_root (e : Expr) : (subcodes e)[0]? = some e := by
  cases e <;> rw [subcodes] <;> rfl

private theorem lookup_cons (tag : Nat) (e : Expr) (p : Program) (key : Nat) :
    lookup ((tag,e)::p) key = if tag = key then some e else lookup p key := by
  by_cases h : tag = key <;> simp [lookup,List.find?_cons,h]

private theorem bodyOffset_correct (p : Program) (key : Nat) :
    match lookup p key with
    | none => bodyOffset p key = none
    | some body => ∃ i, bodyOffset p key = some i ∧ (listCodes (p.map Prod.snd))[i]? = some body := by
  induction p with
  | nil => rfl
  | cons pair p ih =>
    obtain ⟨tag,e⟩ := pair
    rw [lookup_cons]
    by_cases h : tag = key
    · simp only [h,if_true,bodyOffset,List.map_cons]
      refine ⟨0,rfl,?_⟩
      rw [listCodes]
      have z := (List.getElem?_eq_some_iff.mp (code_root e)).choose
      rw [List.getElem?_append_left z]
      exact code_root e
    · simp only [h,if_false,bodyOffset,List.map_cons]
      cases seen : lookup p key <;> rw [seen] at ih
      · simp [ih]
      · obtain ⟨i,eq,code⟩ := ih
        refine ⟨_,by rw [eq]; rfl,?_⟩
        rw [listCodes,List.getElem?_append_right (by dsimp; omega)]
        simpa using code

def bodyPC (p : Program) (entry : Expr) (key : Nat) : Option (Fin (pool p entry).length) := do
  let i ← bodyOffset p key
  let offset := (subcodes entry).length+i
  if h : offset < (pool p entry).length then some ⟨offset,h⟩ else none

theorem bodyPC_correct (p : Program) (entry : Expr) (key : Nat) :
    (bodyPC p entry key).map (fun i => (pool p entry).get i) = lookup p key := by
  have rel := bodyOffset_correct p key
  cases source : lookup p key <;> rw [source] at rel
  · simp [bodyPC,rel]
  · rename_i body
    obtain ⟨i,offset,decoded⟩ := rel
    have read : (pool p entry)[(subcodes entry).length+i]?=some body := by
      rw [pool,listCodes,List.getElem?_append_right (by omega)]
      simpa using decoded
    obtain ⟨within,bodyEq⟩ := List.getElem?_eq_some_iff.mp read
    simp [bodyPC,offset,within,bodyEq]

inductive CallLabel (p : Program) (entry : Expr)
  | seek (i : Fin ((labelPool p entry).length+1))
  | enter (i : Fin (pool p entry).length)
  | fault
  deriving DecidableEq, Fintype

def onMatch (p : Program) (entry : Expr) (i : Nat) : CallLabel p entry :=
  match (labelPool p entry)[i]? >>= bodyPC p entry with
  | some pc => .enter pc
  | none => .fault

-- Only a bit is inspected at runtime. An all-zero prefix advances a finite
-- program counter, and a true delimiter selects the table entry.
def callROM (p : Program) (entry : Expr) : CallLabel p entry → Stmt (CallLabel p entry)
  | .seek i =>
    .pop 1 (fun _ b => b)
      (.branch (· == some false)
        (.goto (fun _ => if h : i.val+1 < (labelPool p entry).length+1 then .seek ⟨i.val+1,h⟩ else .fault))
        (.goto (fun b => if b == some true then onMatch p entry i.val else .fault)))
  | .enter _ | .fault => .halt

def callMachine (p : Program) (entry : Expr) : Turing.FinTM2 where
  K := Fin 5
  Γ := fun _ => Bool
  Λ := CallLabel p entry
  σ := Reg
  k₀ := 1
  k₁ := 1
  main := .seek ⟨0, by omega⟩
  initialState := none
  m := callROM p entry

theorem callROM_depth (p : Program) (entry : Expr) (l : CallLabel p entry) :
    instructionDepth (callROM p entry l) ≤ 3 := by
  cases l <;> simp [callROM,instructionDepth]

def addressUpdate (banks : Fin 5 → List Bool) (w : List Bool) :=
  Function.update banks 1 w

/-- Scan a well-formed unary offset, keeping every bank besides the address.
    The trailing data on the address bank is left verbatim. -/
def scanROM (p : Program) (entry : Expr) (banks : Fin 5 → List Bool)
    (i : Fin ((labelPool p entry).length+1)) (n : Nat)
    (within : i.val+n ≤ (labelPool p entry).length) (suffix : List Bool) (r : Reg) :
    Turing.EvalsToInTime (Turing.TM2.step (callROM p entry))
      ⟨some (.seek i),r,addressUpdate banks (unaryReference n++true::suffix)⟩
      (some ⟨some (onMatch p entry (i.val+n)),some true,addressUpdate banks suffix⟩)
      (n+1) := by
  induction n generalizing i r with
  | zero =>
    apply one
    simp [callROM,addressUpdate,Turing.TM2.step,Turing.TM2.stepAux,unaryReference]
  | succ n ih =>
    let j : Fin ((labelPool p entry).length+1) := ⟨i.val+1,by omega⟩
    have advance : Turing.EvalsToInTime (Turing.TM2.step (callROM p entry))
        ⟨some (.seek i),r,addressUpdate banks (unaryReference (n+1)++true::suffix)⟩
        (some ⟨some (.seek j),some false,addressUpdate banks (unaryReference n++true::suffix)⟩) 1 := by
      apply one
      have good : i.val+1 < (labelPool p entry).length+1 := j.isLt
      simp [callROM,addressUpdate,Turing.TM2.step,Turing.TM2.stepAux,unaryReference,
        List.replicate_succ,good,j]
    simpa [Nat.add_assoc,Nat.add_left_comm,Nat.add_comm,j] using
      Turing.EvalsToInTime.trans _ _ _ _ _ _ advance (ih j (by dsimp [j]; omega) (some false))

theorem call_by_position
    (p : Program) (entry : Expr) (h : CommonMemory14.Heap) (args : Nat) (rest : List Frame)
    (label : Nat) (body : Expr) (id : Fin (labelPool p entry).length)
    (labelAt : (labelPool p entry).get id = label) (found : lookup p label = some body)
    (banks : Fin 5 → List Bool) (suffix : List Bool) (r : Reg) :
    ∃ pc : Fin (pool p entry).length,
      Nonempty (Turing.EvalsToInTime (Turing.TM2.step (callROM p entry))
        ⟨some (CallLabel.seek ⟨0,by omega⟩),r,addressUpdate banks (unaryReference id.val++true::suffix)⟩
        (some ⟨some (CallLabel.enter pc),some true,addressUpdate banks suffix⟩)
        (id.val+1)) ∧
      (pool p entry).get pc = body ∧
      dataStep p ⟨h,.retArgs args,.call label::rest⟩ = some ⟨h,.eval args body,rest⟩ := by
  have hit := bodyPC_correct p entry label
  rw [found] at hit
  obtain ⟨pc,hpc,rendered⟩ := Option.map_eq_some_iff.mp hit
  have key : (labelPool p entry)[id.val]? = some label := by
    rw [List.getElem?_eq_some_iff]
    exact ⟨id.isLt,labelAt⟩
  have chosen : onMatch p entry id.val = .enter pc := by
    simp [onMatch,key,hpc]
  have run := scanROM p entry banks ⟨0,by omega⟩ id.val (by simp) suffix r
  refine ⟨pc,⟨?_⟩,rendered,?_⟩
  · simpa [chosen] using run
  · simp [dataStep,found]

/-- Place the call table on a fixed collection of physical ports. This lemma
    links the actual larger machine step sequence to the source call, keeping
    all banks outside the port assignment intact. -/
theorem call_port_run {n : Nat} {L : Type}
    (p : Program) (entry : Expr) (h : CommonMemory14.Heap) (args : Nat) (rest : List Frame)
    (label : Nat) (body : Expr) (id : Fin (labelPool p entry).length)
    (labelAt : (labelPool p entry).get id = label) (found : lookup p label = some body)
    (port : Fin 5 ↪ Fin n) (route : CallLabel p entry → L) (ret : L)
    (m : L → PortStmt n L)
    (table : ∀ l, m (route l) = portStmt port route ret (callROM p entry l))
    (banks : Fin 5 → List Bool) (suffix : List Bool) (r : Reg) (b : PortCfg n L)
    (rep : PortsRel port route ret
      ⟨some (.seek ⟨0,by omega⟩),r,addressUpdate banks (unaryReference id.val++true::suffix)⟩ b) :
    ∃ (pc : Fin (pool p entry).length) (c : PortCfg n L),
      Nonempty (Turing.EvalsToInTime (Turing.TM2.step m) b (some c) (id.val+1)) ∧
      PortsRel port route ret ⟨some (.enter pc),some true,addressUpdate banks suffix⟩ c ∧
      ScratchStable port b c ∧ (pool p entry).get pc = body ∧
      dataStep p ⟨h,.retArgs args,.call label::rest⟩ = some ⟨h,.eval args body,rest⟩ := by
  obtain ⟨pc,⟨localRun⟩,bodyCode,sourceStep⟩ :=
    call_by_position p entry h args rest label body id labelAt found banks suffix r
  obtain ⟨c,run,next,keep⟩ := port_run port route ret (callROM p entry) m table rep localRun
  exact ⟨pc,c,run,next,keep,bodyCode,sourceStep⟩

theorem call_by_frame_field
    (p : Program) (entry : Expr) (h : CommonMemory14.Heap) (args : Nat) (rest : List Frame)
    (label : Nat) (body : Expr) (id : Nat)
    (frame : SIM23.FrameFields p entry (.call label) [11,id]) (found : lookup p label = some body)
    (banks : Fin 5 → List Bool) (suffix : List Bool) (r : Reg) :
    ∃ pc : Fin (pool p entry).length,
      Nonempty (Turing.EvalsToInTime (Turing.TM2.step (callROM p entry))
        ⟨some (CallLabel.seek ⟨0,by omega⟩),r,addressUpdate banks (unaryReference id++true::suffix)⟩
        (some ⟨some (CallLabel.enter pc),some true,addressUpdate banks suffix⟩) (id+1)) ∧
      (pool p entry).get pc = body ∧
      dataStep p ⟨h,.retArgs args,.call label::rest⟩ = some ⟨h,.eval args body,rest⟩ := by
  cases frame with
  | call position =>
    obtain ⟨within,read⟩ := List.getElem?_eq_some_iff.mp position
    exact call_by_position p entry h args rest label body ⟨id,within⟩ read found banks suffix r

#print axioms bodyPC_correct
#print axioms call_by_position
#print axioms call_port_run
#print axioms call_by_frame_field
end SmallDiameterColoring.SIM25.Control
