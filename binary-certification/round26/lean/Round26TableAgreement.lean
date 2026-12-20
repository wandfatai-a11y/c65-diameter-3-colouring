import Round26Machine

namespace SmallDiameterColoring.SIM26

def tapeView (tape : Array (List Bool)) (k : Banks) : List Bool :=
  tape[k.val]?.getD []

def index (p : BinaryProgram) (n : Nat) : Fin (p.table.size+1) :=
  ⟨n % (p.table.size+1),Nat.mod_lt _ (by omega)⟩

def realCfg (p : BinaryProgram) (s : TestState) (r : Option Bool) :
    Turing.TM2.Cfg (fun _ : Banks => Bool) (Fin (p.table.size+1)) (Option Bool) :=
  ⟨some (index p s.pc),r,tapeView s.tapes⟩

private theorem tape_update {tapes : Array (List Bool)} (length : tapes.size = 96)
    (k : Banks) (word : List Bool) :
    tapeView (tapes.set! k.val word) = Function.update (tapeView tapes) k word := by
  funext j
  have hk : k.val < tapes.size := by rw [length]; exact k.isLt
  by_cases e : k = j
  · subst j
    simp [tapeView,hk,Array.getElem?_setIfInBounds]
  · have diff : k.val ≠ j.val := (e ∘ Fin.ext)
    simp [tapeView,diff,Function.update_of_ne (Ne.symm e),Array.getElem?_setIfInBounds]


private def testRegister (tapes : Banks → List Bool) : Test → Option Bool
  | .empty k | .head k _ => (tapes (bank k)).head?
  | .not t => testRegister tapes t

private theorem compiled_test {L : Type} (t : Test) (yes no : Stmt L)
    (r : Option Bool) (tapes : Banks → List Bool) :
    Turing.TM2.stepAux (compileTest yes no t) r tapes =
      Turing.TM2.stepAux (if testResult (fun k => (tapes (bank k)).head?) t then yes else no)
        (testRegister tapes t) tapes := by
  induction t generalizing yes no with
  | empty k =>
    cases h : (tapes (bank k)).head? <;>
      simp [compileTest,testRegister,testResult,Turing.TM2.stepAux,h]
  | head k b =>
    cases h : (tapes (bank k)).head? <;> cases b <;>
      simp_all [compileTest,testRegister,testResult,Turing.TM2.stepAux]
    next v => cases v <;> simp_all
    next v => cases v <;> simp_all
  | not t ih =>
    simp only [compileTest,testRegister,testResult,ih]
    by_cases h : testResult (fun k => (tapes (bank k)).head?) t = true
    · simp [h]
    · simp [h]
/-- The executable checker uses the concrete ROM and the same bit-stack updates
    as FinTM2. A reported halt corresponds to the single final halt instruction.
    Before a ROM step the current index must lie inside the label type. -/
theorem table_step_real (p : BinaryProgram) (s : TestState) (r : Option Bool)
    (length : s.tapes.size = 96) (pc : s.pc < p.table.size+1) :
    match tableStep p s with
    | none => Turing.TM2.step (finiteMachine p).m (realCfg p s r) =
        some ⟨none,none,tapeView s.tapes⟩
    | some t => ∃ r', Turing.TM2.step (finiteMachine p).m (realCfg p s r) = some (realCfg p t r') := by
  have ix : (index p s.pc).val = s.pc := Nat.mod_eq_of_lt pc
  have view : ∀ k : Nat, s.tapes[k % 96]?.getD [] = tapeView s.tapes (bank k) := fun _ => rfl
  simp only [tableStep,realCfg,finiteMachine,Turing.TM2.step,ix]
  generalize p.table[s.pc]?.getD Instr.halt = instruction
  cases instruction with
  | halt => rfl
  | jump j => exact ⟨_,rfl⟩
  | test t yes no =>
    simp only [compiled_test,view]
    by_cases hx : testResult (fun k => (tapeView s.tapes (bank k)).head?) t = true <;>
      simp [hx,Turing.TM2.stepAux,index]
  | step op j =>
    cases op with
    | push k bit =>
      simp only [Turing.TM2.stepAux,view]
      refine ⟨r,?_⟩
      exact congrArg
        (fun tape => some (⟨some (index p j),r,tape⟩ :
          Turing.TM2.Cfg (fun _ : Banks => Bool) (Fin (p.table.size+1)) (Option Bool)))
        (tape_update length (bank k) _).symm
    | pop k =>
      simp only [Turing.TM2.stepAux,view]
      refine ⟨(tapeView s.tapes (bank k)).head?,?_⟩
      have updateK := tape_update length (bank k) (tapeView s.tapes (bank k)).tail
      change tapeView (s.tapes.set! (k % 96) _) = _ at updateK
      rw [updateK]; rfl
    | transfer k l =>
      simp only [Turing.TM2.stepAux,view]
      have hl : (s.tapes.set! (k % 96) (tapeView s.tapes (bank k)).tail).size = 96 := by
        simp [length]
      have tapeL :=
        congrFun (tape_update length (bank k) (tapeView s.tapes (bank k)).tail) (bank l)
      refine ⟨(tapeView s.tapes (bank k)).head?,?_⟩
      let afterPop := s.tapes.set! (k % 96) (tapeView s.tapes (bank k)).tail
      let bit := (tapeView s.tapes (bank k)).head?
      have popAt : tapeView afterPop (bank l) =
          Function.update (tapeView s.tapes) (bank k) (tapeView s.tapes (bank k)).tail (bank l) :=
        tapeL
      have updateL := tape_update hl (bank l)
        (bit.getD false :: tapeView afterPop (bank l))
      change tapeView (afterPop.set! (l % 96) _) = _ at updateL
      have head : (tapeView s.tapes (bank k)).headD false = bit.getD false := by
        unfold bit
        cases tapeView s.tapes (bank k) <;> rfl
      change some _ = some (⟨some (index p j),bit,
        tapeView (afterPop.set! (l % 96)
          ((tapeView s.tapes (bank k)).headD false :: tapeView afterPop (bank l)))⟩ :
            Turing.TM2.Cfg (fun _ : Banks => Bool) (Fin (p.table.size+1)) (Option Bool))
      have popAll := tape_update length (bank k) (tapeView s.tapes (bank k)).tail
      change tapeView (s.tapes.set! (k % 96) _) = _ at popAll
      rw [head,updateL,popAt,popAll]; rfl
  | select k zeroPC succPC =>
    simp only [Turing.TM2.stepAux,view]
    have he : (tapeView s.tapes (bank k)).head?.isNone =
        (tapeView s.tapes (bank k)).isEmpty := by
      cases tapeView s.tapes (bank k) <;> rfl
    have updated := tape_update length (bank k) (tapeView s.tapes (bank k)).tail
    change tapeView (s.tapes.setIfInBounds (k % 96) _) = _ at updated
    rw [he]
    by_cases hx : (tapeView s.tapes (bank k)).isEmpty = true <;>
      simp [hx,Turing.TM2.stepAux,index,updated]
theorem table_step_keeps_size {p : BinaryProgram} {s t : TestState}
    (h : tableStep p s = some t) : t.tapes.size = s.tapes.size := by
  simp only [tableStep] at h
  split at h <;> try contradiction
  all_goals
    have eq := Option.some.inj h
    subst t
    simp

/-- Finite checker execution recording the program-counter range at each
    instruction. This relation deliberately counts the final halt instruction. -/
inductive CheckerRun (p : BinaryProgram) : TestState → TestState → Nat → Prop where
  | halt {s} (pc : s.pc < p.table.size+1) (stop : tableStep p s = none) :
      CheckerRun p s s 1
  | next {s t z k} (pc : s.pc < p.table.size+1) (step : tableStep p s = some t)
      (tail : CheckerRun p t z k) : CheckerRun p s z (k+1)

theorem checker_run_real {p : BinaryProgram} {s z : TestState} {k : Nat}
    (trace : CheckerRun p s z k) (length : s.tapes.size = 96) (r : Option Bool) :
    (flip bind (Turing.TM2.step (finiteMachine p).m))^[k]
        (some (realCfg p s r)) = some ⟨none,none,tapeView z.tapes⟩ := by
  induction trace generalizing r with
  | halt pc stop =>
    have run := table_step_real p _ r length pc
    rw [stop] at run
    exact run
  | next pc stepEq tail ih =>
    have run := table_step_real p _ r length pc
    rw [stepEq] at run
    obtain ⟨rMid,mid⟩ := run
    have sz := (table_step_keeps_size stepEq).trans length
    have last := ih sz rMid
    rw [Function.iterate_succ_apply]
    exact (congrArg (flip bind (Turing.TM2.step (finiteMachine p).m))^[_] mid).trans last

/-- A tail-recursive bit execution with a validity check at every PC. A
    successful result counts the actual final halt as one step. In particular,
    exhausted fuel, an out-of-range PC, and ordinary halt are distinct outcomes. -/
inductive CheckedResult
  | exhausted
  | badPC
  | done (ticks : Nat) (last : TestState)

def executeChecked (p : BinaryProgram) :
    Nat → TestState → Nat → CheckedResult
  | 0, _, _ => .exhausted
  | fuel+1, s, spent =>
    if s.pc < p.table.size+1 then
      match tableStep p s with
      | none => .done (spent+1) s
      | some next => executeChecked p fuel next (spent+1)
    else .badPC

private theorem execute_checked_trace (p : BinaryProgram) (fuel : Nat)
    (s : TestState) (spent total : Nat) (z : TestState)
    (run : executeChecked p fuel s spent = .done total z) :
    ∃ k, CheckerRun p s z k ∧ total = spent+k := by
  induction fuel generalizing s spent with
  | zero => contradiction
  | succ fuel ih =>
    simp only [executeChecked] at run
    split at run
    next pc =>
      split at run
      next h =>
        cases run
        exact ⟨1,.halt pc h,rfl⟩
      next t h =>
        obtain ⟨k,tail,totalEq⟩ := ih t (spent+1) run
        exact ⟨k+1,.next pc h tail,by omega⟩
    next => contradiction

theorem checked_result_real (p : BinaryProgram) (fuel : Nat)
    (s z : TestState) (total : Nat) (r : Option Bool) (length : s.tapes.size=96)
    (run : executeChecked p fuel s 0 = .done total z) :
    (flip bind (Turing.TM2.step (finiteMachine p).m))^[total]
        (some (realCfg p s r)) = some ⟨none,none,tapeView z.tapes⟩ := by
  obtain ⟨k,trace,eq⟩ := execute_checked_trace p fuel s 0 total z run
  simpa [eq] using checker_run_real trace length r

theorem test_initial_real (p : BinaryProgram) (input : List Bool) :
    realCfg p (testInitial p input) none = Turing.initList (finiteMachine p) input := by
  have count : (Array.replicate 96 ([] : List Bool)).size = 96 := by simp
  have hv := tape_update count (0 : Banks) input
  change tapeView ((Array.replicate 96 []).set! 0 input) = _ at hv
  have eq : tapeView (Array.replicate 96 ([] : List Bool)) = fun _ => [] := by
    funext k
    simp [tapeView,k.isLt]
  have tapes : tapeView (testInitial p input).tapes = Function.update (fun _ => []) 0 input := by
    simpa only [testInitial,eq] using hv
  change (⟨some (index p p.start),none,tapeView (testInitial p input).tapes⟩ :
    Turing.TM2.Cfg (fun _ : Banks => Bool) (Fin (p.table.size+1)) (Option Bool)) = _
  simp only [tapes]
  have eqInit : (Turing.initList (finiteMachine p) input).stk =
      Function.update (fun _ : Banks => ([] : List Bool)) (0 : Banks) input := by
    funext k
    change Banks at k
    by_cases hk : k = (0 : Banks)
    · subst k; simp [Turing.initList,finiteMachine]
    · simp [Turing.initList,finiteMachine,hk,Function.update_of_ne]
  exact congrArg (fun tape => (⟨some (index p p.start),none,tape⟩ :
    Turing.TM2.Cfg (fun _ : Banks => Bool) (Fin (p.table.size+1)) (Option Bool))) eqInit.symm

theorem checked_input_real (p : BinaryProgram) (fuel : Nat)
    (input : List Bool) (z : TestState) (total : Nat)
    (run : executeChecked p fuel (testInitial p input) 0 = .done total z) :
    (flip bind (Turing.TM2.step (finiteMachine p).m))^[total]
        (some (Turing.initList (finiteMachine p) input)) = some ⟨none,none,tapeView z.tapes⟩ := by
  have len : (testInitial p input).tapes.size = 96 := by simp [testInitial]
  simpa only [test_initial_real] using checked_result_real p fuel _ z total none len run

/-- The checked run gives the exact public output tapes under the explicit
    clean-tape check. The terminal instruction clears the register. -/
theorem checked_halt_tapes_real (p : BinaryProgram) (fuel : Nat)
    (input : List Bool) (z : TestState) (total : Nat)
    (run : executeChecked p fuel (testInitial p input) 0 = .done total z)
    (clean : ∀ k : Banks, k ≠ 1 → tapeView z.tapes k = []) :
    (flip bind (Turing.TM2.step (finiteMachine p).m))^[total]
        (some (Turing.initList (finiteMachine p) input)) =
      some (Turing.haltList (finiteMachine p) (tapeView z.tapes 1)) := by
  have tapes : ∀ k : Banks,
      (Turing.haltList (finiteMachine p) (tapeView z.tapes 1)).stk k = tapeView z.tapes k := by
    intro k
    by_cases hk : k = 1
    · subst k; simp [Turing.haltList,finiteMachine]
    · simp [Turing.haltList,finiteMachine,hk,clean _ hk]
  have ending := checked_input_real p fuel input z total run
  refine ending.trans ?_
  exact congrArg (fun tape =>
    some (⟨none,none,tape⟩ :
      Turing.TM2.Cfg (fun _ : Banks => Bool) (Fin (p.table.size+1)) (Option Bool)))
    (funext tapes).symm

#print axioms table_step_real
#print axioms checker_run_real
#print axioms checked_input_real
#print axioms checked_halt_tapes_real

end SmallDiameterColoring.SIM26














