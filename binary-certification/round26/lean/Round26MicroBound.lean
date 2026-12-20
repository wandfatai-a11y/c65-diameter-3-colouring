import Round26Machine

namespace SmallDiameterColoring.SIM26
open SIM24 Turing

theorem test_depth {L : Type} (yes no : Stmt L) (t : Test) :
    stmtDepth (compileTest yes no t) = max (stmtDepth yes) (stmtDepth no) + 2 := by
  induction t generalizing yes no with
  | empty k | head k => simp [compileTest,stmtDepth,Nat.add_assoc]
  | not t ih => simp [compileTest,ih,max_comm]

theorem instruction_depth (p : BinaryProgram) (pc : (finiteMachine p).Λ) :
    stmtDepth ((finiteMachine p).m pc) ≤ 3 := by
  change Fin (p.table.size+1) at pc
  unfold finiteMachine
  cases h : p.table[pc.val]?.getD .halt with
  | halt | jump | select => simp [h,stmtDepth]
  | test t yes no => simp [h,test_depth,stmtDepth]
  | step op j => cases op <;> simp [h,stmtDepth]

theorem finite_depth (p : BinaryProgram) : machineDepth (finiteMachine p) ≤ 4 := by
  letI := (finiteMachine p).ΛFin
  unfold machineDepth
  have hs : (Finset.univ : Finset (finiteMachine p).Λ).sup
      (stmtDepth ∘ (finiteMachine p).m) ≤ 3 := by
    exact Finset.sup_le (fun pc _ => instruction_depth p pc)
  omega

theorem binary_micro_bound (p : BinaryProgram) {initial final : (finiteMachine p).Cfg} {B : Nat}
    (run : Nonempty (EvalsToInTime (finiteMachine p).step initial (some final) B)) :
    ∃ cost, cost ≤ 4*B ∧
      SIM23.Counted
        (fun start stop => microStep (finiteMachine p) start = some stop)
        cost (boundary (finiteMachine p) initial) (boundary (finiteMachine p) final) := by
  obtain ⟨q, price, trace⟩ := bounded_micro_trace (finiteMachine p) run
  exact ⟨q,price.trans (Nat.mul_le_mul_right B (finite_depth p)),trace⟩

end SmallDiameterColoring.SIM26
