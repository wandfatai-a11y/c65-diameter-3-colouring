import SmallDiameterColoring.CompositionalCosts
import SmallDiameterColoring.D2AbstractBound

namespace SmallDiameterColoring
namespace Costed

inductive Decision (State Answer : Type) where
  | done (answer : Option Answer)
  | split (children : List State)

def executeC (node : State → Run (Decision State Answer)) : Nat → State → Run (Option Answer)
  | 0,_ => (none,1)
  | fuel+1,s =>
    let step := node s
    match step.1 with
    | .done answer => (answer,step.2+1)
    | .split children =>
      let result := findSomeM (executeC node fuel) children
      (result.1,step.2+result.2+1)

def execute (node : State → Decision State Answer) : Nat → State → Option Answer
  | 0,_ => none
  | fuel+1,s => match node s with
    | .done answer => answer
    | .split children => children.findSome? (execute node fuel)

theorem executeC_value (node : State → Run (Decision State Answer)) (fuel : Nat) (s : State) :
    (executeC node fuel s).1 = execute (fun s => (node s).1) fuel s := by
  induction fuel generalizing s with
  | zero => rfl
  | succ fuel ih =>
    simp only [executeC,execute]
    cases he : (node s).1 with
    | done answer => rfl
    | split children =>
      simp only [findSomeM_value]
      congr 1
      funext child
      exact ih child

-- Pays a possible prefix of the list by the sum over all possible calls.
-- It never multiplies one worst-case child cost by an assumed measure class.
theorem findSomeM_sum_bound (f : α → Run (Option β)) (xs : List α) :
    (findSomeM f xs).2 ≤ (xs.map (fun x => (f x).2)).sum+2*xs.length+1 := by
  induction xs with
  | nil => simp [findSomeM]
  | cons x xs ih =>
    simp only [findSomeM]
    split <;> simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.mul_add,Nat.mul_one] <;> omega

theorem executeC_potential (node : State → Run (Decision State Answer)) (V : State → ℝ)
    (P : ℝ) (hP : 1 ≤ P) (hV : ∀ s, 1 ≤ V s)
    (budget : ∀ s, match (node s).1 with
      | .done _ => ((node s).2+1 : Nat) ≤ P*V s
      | .split children => ((node s).2+2*children.length+2 : Nat)+
          P*(children.map V).sum ≤ P*V s)
    (fuel : Nat) (s : State) : ((executeC node fuel s).2 : ℝ) ≤ P*V s := by
  induction fuel generalizing s with
  | zero =>
    simp only [executeC,Nat.cast_one]
    exact one_le_mul_of_one_le_of_one_le hP (hV s)
  | succ fuel ih =>
    have hb := budget s
    simp only [executeC]
    cases he : (node s).1 with
    | done answer => simpa only [he] using hb
    | split children =>
      simp only [he] at hb
      have hlist := findSomeM_sum_bound (executeC node fuel) children
      have hsumcast : (((children.map (fun child => (executeC node fuel child).2)).sum : Nat) : ℝ) =
          (children.map (fun child => ((executeC node fuel child).2 : ℝ))).sum := by
        simp [Function.comp_def]
      have hcast : ((findSomeM (executeC node fuel) children).2 : ℝ) ≤
          (children.map (fun child => ((executeC node fuel child).2 : ℝ))).sum+(2 : ℝ)*children.length+1 := by
        have hh := Nat.cast_le (α := ℝ).mpr hlist
        simpa only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one,hsumcast] using hh
      have hsum : (children.map (fun child => ((executeC node fuel child).2 : ℝ))).sum ≤
          P*(children.map V).sum := by
        rw [← Recurrence.scale_sum]
        apply List.sum_le_sum
        intro child hc
        exact ih child
      push_cast at hb ⊢
      linarith

end Costed

namespace Sampling

-- A semantic adapter; it does not assert a cost for evaluating a node.
def integratedDecision {n : Nat} (g : Exec.EGraph n) (initial : Nat) (s : Exec.State n) :
    Costed.Decision (Exec.State n) (Coloring n) :=
  let t := Exec.saturate g s
  if Exec.reject t then .done none
  else if Exec.mu t=0 then .done (TwoSAT.terminal g t)
  else if Exec.mu t ≤ D2.smallCutoff initial compositionM0 then .done (leafSolve g t)
  else .split (branches g t initial (1+certifiedModuli (Exec.mu t)) (by omega))

theorem integratedDecision_execute {n : Nat} (g : Exec.EGraph n) (initial fuel : Nat) (s : Exec.State n) :
    Costed.execute (integratedDecision g initial) fuel s = search g initial certifiedModuli fuel s := by
  induction fuel generalizing s with
  | zero => rfl
  | succ fuel ih =>
    by_cases hr : Exec.reject (Exec.saturate g s) = true
    · simp only [Costed.execute,integratedDecision,search,Bool.false_eq_true,hr,ite_true]
    · by_cases hz : Exec.mu (Exec.saturate g s) = 0
      · simp only [Costed.execute,integratedDecision,search,Bool.false_eq_true,hr,ite_false,hz,ite_true]
      · by_cases hsmall : Exec.mu (Exec.saturate g s) ≤ D2.smallCutoff initial compositionM0
        · simp only [Costed.execute,integratedDecision,search,Bool.false_eq_true,hr,ite_false,hz,hsmall,ite_true]
        · simp only [Costed.execute,integratedDecision,search,Bool.false_eq_true,hr,ite_false,hz,hsmall]
          congr 1
          funext child
          exact ih child

theorem instrumented_search_refines {n : Nat} (g : Exec.EGraph n) (initial fuel : Nat) (s : Exec.State n)
    (node : Exec.State n → Costed.Run (Costed.Decision (Exec.State n) (Coloring n)))
    (hnode : ∀ state, (node state).1=integratedDecision g initial state) :
    (Costed.executeC node fuel s).1 = search g initial certifiedModuli fuel s := by
  rw [Costed.executeC_value]
  have he : (fun state => (node state).1) = integratedDecision g initial := funext hnode
  rw [he]
  exact integratedDecision_execute g initial fuel s

end Sampling
end SmallDiameterColoring
