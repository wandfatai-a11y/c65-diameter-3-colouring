import Round24Cost

namespace SmallDiameterColoring.SIM24
open SIM23
open Turing

/-- A label boundary, or a cursor at one explicit stack instruction. -/
structure MicroCfg (tm : FinTM2) where
  cursor : Sum (Option tm.Λ) (TM2.Stmt tm.Γ tm.Λ tm.σ)
  regs : tm.σ
  tapes : ∀ k, List (tm.Γ k)

def boundary (tm : FinTM2) (c : tm.Cfg) : MicroCfg tm :=
  ⟨.inl c.l,c.var,c.stk⟩

def microStep (tm : FinTM2) (c : MicroCfg tm) : Option (MicroCfg tm) :=
  match c.cursor with
  | .inl none => none
  | .inl (some l) => some ⟨.inr (tm.m l),c.regs,c.tapes⟩
  | .inr (.push k f next) => some
      ⟨.inr next,c.regs,Function.update c.tapes k (f c.regs :: c.tapes k)⟩
  | .inr (.peek k f next) => some ⟨.inr next,f c.regs (c.tapes k).head?,c.tapes⟩
  | .inr (.pop k f next) => some
      ⟨.inr next,f c.regs (c.tapes k).head?,Function.update c.tapes k (c.tapes k).tail⟩
  | .inr (.load f next) => some ⟨.inr next,f c.regs,c.tapes⟩
  | .inr (.branch f yes no) => some ⟨.inr (if f c.regs then yes else no),c.regs,c.tapes⟩
  | .inr (.goto f) => some ⟨.inl (some (f c.regs)),c.regs,c.tapes⟩
  | .inr .halt => some ⟨.inl none,c.regs,c.tapes⟩

def stmtDepth {K : Type} {Γ : K → Type} {Λ σ : Type} : TM2.Stmt Γ Λ σ → Nat
  | .push _ _ next | .peek _ _ next | .pop _ _ next | .load _ next => stmtDepth next+1
  | .branch _ yes no => max (stmtDepth yes) (stmtDepth no)+1
  | .goto _ | .halt => 1

theorem statement_micro_trace (tm : FinTM2)
    (s : TM2.Stmt tm.Γ tm.Λ tm.σ) (v : tm.σ) (tapes : ∀ k, List (tm.Γ k)) :
    ∃ n, n ≤ stmtDepth s ∧
      Counted (fun a b => microStep tm a = some b) n
        ⟨.inr s,v,tapes⟩ (boundary tm (TM2.stepAux s v tapes)) := by
  induction s generalizing v tapes with
  | push k f next ih =>
    obtain ⟨n, h, steps⟩ := ih v (Function.update tapes k (f v :: tapes k))
    exact ⟨n+1, Nat.succ_le_succ h, .next rfl steps⟩
  | peek k f next ih =>
    obtain ⟨n, h, steps⟩ := ih (f v (tapes k).head?) tapes
    exact ⟨n+1, Nat.succ_le_succ h, .next rfl steps⟩
  | pop k f next ih =>
    obtain ⟨n, h, steps⟩ := ih (f v (tapes k).head?) (Function.update tapes k (tapes k).tail)
    exact ⟨n+1, Nat.succ_le_succ h, .next rfl steps⟩
  | load f next ih =>
    obtain ⟨n, h, steps⟩ := ih (f v) tapes
    exact ⟨n+1, Nat.succ_le_succ h, .next rfl steps⟩
  | branch f yes no ly ln =>
    cases h : f v
    · obtain ⟨n, size, steps⟩ := ln v tapes
      refine ⟨n+1,Nat.succ_le_succ (size.trans (le_max_right _ _)),
        Counted.next (b := ⟨.inr no,v,tapes⟩) ?_ ?_⟩
      · simp [microStep,h]
      · simpa [h] using steps
    · obtain ⟨n, size, steps⟩ := ly v tapes
      refine ⟨n+1,Nat.succ_le_succ (size.trans (le_max_left _ _)),
        Counted.next (b := ⟨.inr yes,v,tapes⟩) ?_ ?_⟩
      · simp [microStep,h]
      · simpa [h] using steps
  | goto f => exact ⟨1,le_rfl,.next rfl (.zero _)⟩
  | halt => exact ⟨1,le_rfl,.next rfl (.zero _)⟩

noncomputable def machineDepth (tm : FinTM2) : Nat :=
  letI := tm.ΛFin
  1+(Finset.univ : Finset tm.Λ).sup (stmtDepth ∘ tm.m)

theorem step_micro_trace (tm : FinTM2) {a b : tm.Cfg} (s : tm.step a = some b) :
    ∃ n, n ≤ machineDepth tm ∧
      Counted (fun x y => microStep tm x = some y) n (boundary tm a) (boundary tm b) := by
  obtain ⟨label,v,tapes⟩ := a
  cases label with
  | none => contradiction
  | some l =>
    cases s
    obtain ⟨n, size, steps⟩ := statement_micro_trace tm (tm.m l) v tapes
    have hstatic : 1+stmtDepth (tm.m l) ≤ machineDepth tm := by
      letI := tm.ΛFin
      exact Nat.add_le_add_left (Finset.le_sup (s := (Finset.univ : Finset tm.Λ))
        (f := stmtDepth ∘ tm.m) (Finset.mem_univ l)) 1
    exact ⟨n+1,by omega,Counted.next rfl steps⟩

theorem bounded_micro_trace (tm : FinTM2) {a b : tm.Cfg} {t : Nat}
    (run : Nonempty (EvalsToInTime tm.step a (some b) t)) :
    ∃ n, n ≤ machineDepth tm*t ∧
      Counted (fun x y => microStep tm x = some y) n (boundary tm a) (boundary tm b) := by
  obtain ⟨trace⟩ := run
  have actual := iterate_counted trace.evals_in_steps
  have collect {start stop : tm.Cfg} {q : Nat}
      (runSteps : Counted (fun x y => tm.step x = some y) q start stop) :
      ∃ n, n ≤ machineDepth tm*q ∧
        Counted (fun x y => microStep tm x = some y) n (boundary tm start) (boundary tm stop) := by
    induction runSteps with
    | zero => exact ⟨0,by simp,.zero _⟩
    | next step _ ih =>
      obtain ⟨u,ub,first⟩ := step_micro_trace tm step
      obtain ⟨v,vb,rest⟩ := ih
      exact ⟨u+v,by rw [Nat.mul_add,Nat.mul_one]; omega,first.compose rest⟩
  obtain ⟨n,h,trace'⟩ := collect actual
  exact ⟨n,h.trans (Nat.mul_le_mul_left _ trace.steps_le_m),trace'⟩

#print axioms statement_micro_trace
#print axioms bounded_micro_trace
end SmallDiameterColoring.SIM24
