import SmallDiameterColoring.HeapMachineTheorem14
import SmallDiameterColoring.InputHeap15

namespace SmallDiameterColoring.SIM16.UnaryAddress
open SIM14 HeapControl14 CommonMemory14
set_option maxHeartbeats 4000000

-- Code labels, source variable indices and atom DATA are not heap addresses.
def cellBound (H : Nat) : Cell → Prop
  | .atom _ => True
  | .pair a b => a≤H ∧ b≤H

def heapBound (h : Heap) : Prop := ∀ c∈h,cellBound h.length c

def modeAddress : HeapControl14.Mode → Nat
  | .eval env _ | .args env _ => env
  | .ret ptr | .retArgs ptr => ptr

def frameAddress : HeapControl14.Frame → Nat
  | .pairLeft _ env | .binLeft _ _ env | .ite _ _ env | .letE _ env | .argsHead _ env => env
  | .pairRight ptr | .binRight _ ptr | .argsTail ptr => ptr
  | .fst | .snd | .isnil | .call _ => 0

def stackBound (H : Nat) (stack : List HeapControl14.Frame) : Prop :=
  ∀ f∈stack,frameAddress f≤H

def AddressBound (cfg : HeapControl14.Config) : Prop :=
  heapBound cfg.heap ∧ modeAddress cfg.mode≤cfg.heap.length ∧ stackBound cfg.heap.length cfg.stack

theorem stackBound_cons (H : Nat) (f : HeapControl14.Frame) (fs : List HeapControl14.Frame) :
    stackBound H (f::fs) ↔ frameAddress f≤H ∧ stackBound H fs := by
  simp [stackBound]

theorem stackBound_mono {H K : Nat} {s : List HeapControl14.Frame} (hs : stackBound H s) (hk : H≤K) :
    stackBound K s := by
  intro f hf
  exact (hs f hf).trans hk

theorem cellBound_mono {H K : Nat} {c : Cell} (hc : cellBound H c) (hk : H≤K) :
    cellBound K c := by
  cases c with
  | atom n => trivial
  | pair a b => exact ⟨hc.1.trans hk,hc.2.trans hk⟩

theorem allocateData_memory (h : Heap) (c : Cell) : (allocateData h c).1=h++[c] := by
  rw [allocateData_exact,allocate_memory]

theorem allocateData_address (h : Heap) (c : Cell) : (allocateData h c).2=h.length+1 := by
  rw [allocateData_exact,allocate_address]

theorem allocate_bound (h : Heap) (c : Cell) (hh : heapBound h) (hc : cellBound h.length c) :
    heapBound (allocateData h c).1 ∧
      (allocateData h c).2≤(allocateData h c).1.length ∧ h.length≤(allocateData h c).1.length := by
  rw [allocateData_memory,allocateData_address]
  have len : (h++[c]).length=h.length+1 := by simp
  refine ⟨?_,by omega,by omega⟩
  intro d hd
  rcases List.mem_append.mp hd with old|new
  · exact cellBound_mono (hh d old) (by omega)
  · have eq : d=c := by simpa only [List.mem_singleton] using new
    subst d
    exact cellBound_mono hc (by omega)

theorem readAtData_mem {h : Heap} {i : Nat} {c : Cell} (get : readAtData h i=some c) : c∈h := by
  induction h generalizing i with
  | nil => simp [readAtData] at get
  | cons d tail ih =>
    cases i with
    | zero => simp only [readAtData,Option.some.injEq] at get; subst c; exact List.mem_cons_self
    | succ i => exact List.mem_cons_of_mem _ (ih get)

theorem readData_mem {h : Heap} {ptr : Nat} {c : Cell} (get : readData h ptr=some c) : c∈h := by
  cases ptr with
  | zero => simp [readData] at get
  | succ p => exact readAtData_mem get

theorem readData_pair_bound {h : Heap} {ptr a b : Nat} (hh : heapBound h)
    (get : readData h ptr=some (.pair a b)) : a≤h.length ∧ b≤h.length :=
  hh _ (readData_mem get)

theorem readListData_bound {h : Heap} (hh : heapBound h) (ptr i out : Nat)
    (get : readListData h ptr i=some out) : out≤h.length := by
  induction i generalizing ptr with
  | zero =>
    cases got : readData h ptr with
    | none => simp [readListData,got] at get
    | some c =>
      cases c with
      | atom n => simp [readListData,got] at get
      | pair a b =>
        have eq : a=out := by simpa [readListData,got] using get
        rw [←eq]
        exact (readData_pair_bound hh got).1
  | succ i ih =>
    cases got : readData h ptr with
    | none => simp [readListData,got] at get
    | some c =>
      cases c with
      | atom n => simp [readListData,got] at get
      | pair a b => exact ih b (by simpa [readListData,got] using get)

-- Every successful data-only transition preserves numerical bounds on ALL
-- references, including stored pair fields and suspended environment frames.
theorem dataStep_address_bound {p : Program} {before after : HeapControl14.Config}
    (bound : AddressBound before) (step : dataStep p before=some after) :
    before.heap.length≤after.heap.length ∧ AddressBound after := by
  rcases before with ⟨h,mode,stack⟩
  rcases bound with ⟨hh,hm,hs⟩
  cases mode with
  | eval env e =>
    cases e with
    | var i =>
      cases got : readListData h env i with
      | none => simp [dataStep,got] at step
      | some ptr =>
        simp only [dataStep,got,Option.map,Option.some.injEq] at step
        subst after
        exact ⟨le_rfl,hh,readListData_bound hh env i ptr got,hs⟩
    | lit n =>
      simp only [dataStep,Option.some.injEq] at step
      subst after
      obtain ⟨heapFit,ptrFit,mono⟩ := allocate_bound h (.atom n) hh trivial
      exact ⟨mono,heapFit,ptrFit,stackBound_mono hs mono⟩
    | nil =>
      simp only [dataStep,Option.some.injEq] at step
      subst after
      exact ⟨le_rfl,hh,Nat.zero_le _,hs⟩
    | pair a b =>
      simp only [dataStep,Option.some.injEq] at step
      subst after
      refine ⟨le_rfl,hh,hm,?_⟩
      exact (stackBound_cons _ _ _).mpr ⟨hm,hs⟩
    | fst e =>
      simp only [dataStep,Option.some.injEq] at step
      subst after
      exact ⟨le_rfl,hh,hm,(stackBound_cons _ _ _).mpr ⟨Nat.zero_le _,hs⟩⟩
    | snd e =>
      simp only [dataStep,Option.some.injEq] at step
      subst after
      exact ⟨le_rfl,hh,hm,(stackBound_cons _ _ _).mpr ⟨Nat.zero_le _,hs⟩⟩
    | isnil e =>
      simp only [dataStep,Option.some.injEq] at step
      subst after
      exact ⟨le_rfl,hh,hm,(stackBound_cons _ _ _).mpr ⟨Nat.zero_le _,hs⟩⟩
    | bin op a b =>
      simp only [dataStep,Option.some.injEq] at step
      subst after
      exact ⟨le_rfl,hh,hm,(stackBound_cons _ _ _).mpr ⟨hm,hs⟩⟩
    | ite c y n =>
      simp only [dataStep,Option.some.injEq] at step
      subst after
      exact ⟨le_rfl,hh,hm,(stackBound_cons _ _ _).mpr ⟨hm,hs⟩⟩
    | letE e body =>
      simp only [dataStep,Option.some.injEq] at step
      subst after
      exact ⟨le_rfl,hh,hm,(stackBound_cons _ _ _).mpr ⟨hm,hs⟩⟩
    | call label es =>
      simp only [dataStep,Option.some.injEq] at step
      subst after
      exact ⟨le_rfl,hh,hm,(stackBound_cons _ _ _).mpr ⟨Nat.zero_le _,hs⟩⟩
  | args env es =>
    cases es with
    | nil =>
      simp only [dataStep,Option.some.injEq] at step
      subst after
      exact ⟨le_rfl,hh,Nat.zero_le _,hs⟩
    | cons e es =>
      simp only [dataStep,Option.some.injEq] at step
      subst after
      exact ⟨le_rfl,hh,hm,(stackBound_cons _ _ _).mpr ⟨hm,hs⟩⟩
  | retArgs args =>
    cases stack with
    | nil => simp [dataStep] at step
    | cons f rest =>
      have parts := (stackBound_cons _ _ _).mp hs
      cases f with
      | argsTail head =>
        simp only [dataStep,Option.some.injEq] at step
        subst after
        obtain ⟨heapFit,ptrFit,mono⟩ := allocate_bound h (.pair head args) hh ⟨parts.1,hm⟩
        exact ⟨mono,heapFit,ptrFit,stackBound_mono parts.2 mono⟩
      | call label =>
        cases code : lookup p label with
        | none => simp [dataStep,code] at step
        | some body =>
          simp only [dataStep,code,Option.map,Option.some.injEq] at step
          subst after
          exact ⟨le_rfl,hh,hm,parts.2⟩
      | pairLeft e env | pairRight ptr | fst | snd | isnil | binLeft op e env |
          binRight op ptr | ite y n env | letE body env | argsHead es env =>
        simp [dataStep] at step
  | ret ptr =>
    cases stack with
    | nil => simp [dataStep] at step
    | cons f rest =>
      have parts := (stackBound_cons _ _ _).mp hs
      cases f with
      | pairLeft right env =>
        simp only [dataStep,Option.some.injEq] at step
        subst after
        exact ⟨le_rfl,hh,parts.1,(stackBound_cons _ _ _).mpr ⟨hm,parts.2⟩⟩
      | pairRight head =>
        simp only [dataStep,Option.some.injEq] at step
        subst after
        obtain ⟨heapFit,ptrFit,mono⟩ := allocate_bound h (.pair head ptr) hh ⟨parts.1,hm⟩
        exact ⟨mono,heapFit,ptrFit,stackBound_mono parts.2 mono⟩
      | fst =>
        cases got : readData h ptr with
        | none => simp [dataStep,got] at step
        | some c =>
          cases c with
          | atom n => simp [dataStep,got] at step
          | pair a b =>
            simp only [dataStep,got,Option.some.injEq] at step
            subst after
            exact ⟨le_rfl,hh,(readData_pair_bound hh got).1,parts.2⟩
      | snd =>
        cases got : readData h ptr with
        | none => simp [dataStep,got] at step
        | some c =>
          cases c with
          | atom n => simp [dataStep,got] at step
          | pair a b =>
            simp only [dataStep,got,Option.some.injEq] at step
            subst after
            exact ⟨le_rfl,hh,(readData_pair_bound hh got).2,parts.2⟩
      | isnil =>
        simp only [dataStep,Option.some.injEq] at step
        subst after
        obtain ⟨heapFit,ptrFit,mono⟩ := allocate_bound h (.atom (if ptr=0 then 1 else 0)) hh trivial
        exact ⟨mono,heapFit,ptrFit,stackBound_mono parts.2 mono⟩
      | binLeft op right env =>
        simp only [dataStep,Option.some.injEq] at step
        subst after
        exact ⟨le_rfl,hh,parts.1,(stackBound_cons _ _ _).mpr ⟨hm,parts.2⟩⟩
      | binRight op first =>
        cases left : readData h first with
        | none => simp [dataStep,left] at step
        | some c =>
          cases c with
          | pair a b => simp [dataStep,left] at step
          | atom a =>
            cases right : readData h ptr with
            | none => simp [dataStep,left,right] at step
            | some d =>
              cases d with
              | pair a b => simp [dataStep,left,right] at step
              | atom b =>
                simp only [dataStep,left,right,Option.some.injEq] at step
                subst after
                obtain ⟨heapFit,ptrFit,mono⟩ := allocate_bound h (.atom (evalOp op a b)) hh trivial
                exact ⟨mono,heapFit,ptrFit,stackBound_mono parts.2 mono⟩
      | ite y n env =>
        cases got : readData h ptr with
        | none => simp [dataStep,got] at step
        | some c =>
          cases c with
          | pair a b => simp [dataStep,got] at step
          | atom v =>
            simp only [dataStep,got,Option.some.injEq] at step
            subst after
            exact ⟨le_rfl,hh,parts.1,parts.2⟩
      | letE body env =>
        simp only [dataStep,Option.some.injEq] at step
        subst after
        obtain ⟨heapFit,ptrFit,mono⟩ := allocate_bound h (.pair ptr env) hh ⟨hm,parts.1⟩
        exact ⟨mono,heapFit,ptrFit,stackBound_mono parts.2 mono⟩
      | argsHead es env =>
        simp only [dataStep,Option.some.injEq] at step
        subst after
        exact ⟨le_rfl,hh,parts.1,(stackBound_cons _ _ _).mpr ⟨hm,parts.2⟩⟩
      | argsTail head | call label => simp [dataStep] at step

theorem dataRuns_address_bound {p : Program} {a b : HeapControl14.Config}
    (run : DataRuns p a b) (bound : AddressBound a) :
    a.heap.length≤b.heap.length ∧ AddressBound b := by
  induction run with
  | refl => exact ⟨le_rfl,bound⟩
  | next step tail ih =>
    obtain ⟨mono,good⟩ := dataStep_address_bound bound step
    obtain ⟨rest,final⟩ := ih good
    exact ⟨mono.trans rest,final⟩

theorem runs_address_bound {p : Program} {cw ticks : Nat} {a b : HeapControl14.Config}
    (run : Runs p cw ticks a b) (bound : AddressBound a) :
    a.heap.length≤b.heap.length ∧ AddressBound b :=
  dataRuns_address_bound (erase_run run) bound

theorem growth_heap_bound {h h' : Heap} {budget : Nat} (growth : Growth h h' budget)
    (good : heapBound h) : heapBound h' := by
  obtain ⟨extra,eq,_,fresh⟩ := growth
  subst h'
  intro c hc
  rcases List.mem_append.mp hc with old|new
  · exact cellBound_mono (good c old) (by simp)
  · have fields := fresh c new
    cases c with
    | atom n => trivial
    | pair a b => exact fields

theorem initialize_address_bound (v : Value) (entry : Expr) :
    let initial := initialize15 [] v
    AddressBound ⟨initial.memory,.eval initial.root entry,[]⟩ := by
  obtain ⟨rep,growth⟩ := initialize_representation15 [] v
  refine ⟨growth_heap_bound growth ?_,rep.address_bound,?_⟩
  · intro c hc; contradiction
  · intro f hf; contradiction

theorem dataRuns_prefix_suffix {p : Program} {a final middle : HeapControl14.Config}
    (full : DataRuns p a final) (halt : dataStep p final=none)
    (preRun : DataRuns p a middle) : DataRuns p middle final := by
  induction preRun generalizing final with
  | refl => exact full
  | next step tail ih =>
    cases full with
    | refl => rw [halt] at step; contradiction
    | next first rest =>
      have same := Option.some.inj (step.symm.trans first)
      cases same
      exact ih rest halt

theorem prefix_address_numeric_bound {p : Program} {initial final middle : HeapControl14.Config} {N : Nat}
    (full : DataRuns p initial final) (halt : dataStep p final=none)
    (bound : AddressBound initial) (heapCap : final.heap.length≤N)
    (preRun : DataRuns p initial middle) :
    AddressBound middle ∧ middle.heap.length≤N ∧
      modeAddress middle.mode≤N ∧ ∀ f∈middle.stack,frameAddress f≤N := by
  have good := (dataRuns_address_bound preRun bound).2
  have suffix := dataRuns_prefix_suffix full halt preRun
  have cap := (dataRuns_address_bound suffix good).1.trans heapCap
  exact ⟨good,cap,good.2.1.trans cap,fun f hf => (good.2.2 f hf).trans cap⟩

def unaryReference (p : Nat) : List Bool := List.replicate p false

theorem unaryReference_length (p : Nat) : (unaryReference p).length=p := by simp [unaryReference]

theorem prefix_unary_lengths {p : Program} {initial final middle : HeapControl14.Config} {N : Nat}
    (full : DataRuns p initial final) (halt : dataStep p final=none)
    (bound : AddressBound initial) (heapCap : final.heap.length≤N)
    (preRun : DataRuns p initial middle) :
    (unaryReference (modeAddress middle.mode)).length≤N ∧
      ∀ f∈middle.stack,(unaryReference (frameAddress f)).length≤N := by
  obtain ⟨_,_,mode,stack⟩ := prefix_address_numeric_bound full halt bound heapCap preRun
  simpa only [unaryReference_length] using And.intro mode stack


-- The cap is obtained from the existing operational simulation, not assumed.
theorem eval_pointer_unary_bound {p : Program} {env : List Value} {entry : Expr}
    {v : Value} {t : Nat} (ev : Eval p env entry v t)
    (h : Heap) (root : Nat) (hr : EnvRoot h env root)
    (initialBound : AddressBound ⟨h,.eval root entry,[]⟩) :
    ∃ hFinal out,
      DataRuns p ⟨h,.eval root entry,[]⟩ ⟨hFinal,.ret out,[]⟩ ∧
      Represents hFinal out v ∧ hFinal.length ≤ h.length+t ∧
      ∀ middle, DataRuns p ⟨h,.eval root entry,[]⟩ middle →
        AddressBound middle ∧ middle.heap.length ≤ h.length+t ∧
        (unaryReference (modeAddress middle.mode)).length ≤ h.length+t ∧
        (∀ f∈middle.stack,(unaryReference (frameAddress f)).length ≤ h.length+t) ∧
        (∀ a b, Cell.pair a b ∈ middle.heap →
          (unaryReference a).length ≤ h.length+t ∧
          (unaryReference b).length ≤ h.length+t) := by
  obtain ⟨hFinal,out,charge,_,full,halt,rep,_,heapCap,_⟩ :=
    eval_pointer_execution ev h root hr
  refine ⟨hFinal,out,full,rep,heapCap,?_⟩
  intro middle preRun
  obtain ⟨good,cap,mode,stack⟩ :=
    prefix_address_numeric_bound full halt initialBound heapCap preRun
  refine ⟨good,cap,?_,?_,?_⟩
  · simpa only [unaryReference_length] using mode
  · simpa only [unaryReference_length] using stack
  · intro a b cell
    have fields := good.1 (.pair a b) cell
    exact ⟨by simpa only [unaryReference_length] using fields.1.trans cap,
      by simpa only [unaryReference_length] using fields.2.trans cap⟩

end SmallDiameterColoring.SIM16.UnaryAddress
