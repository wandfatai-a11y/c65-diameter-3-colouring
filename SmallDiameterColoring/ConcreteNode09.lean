import SmallDiameterColoring.OperationalRules09
import SmallDiameterColoring.FamilyConstructionCost09
import SmallDiameterColoring.LeafCost09
import SmallDiameterColoring.AdmissibleExecution09

namespace SmallDiameterColoring
namespace Costed

def eraseDecision (erase : Answer → OldAnswer) : Decision State Answer → Decision State OldAnswer
  | .done answer => .done (answer.map erase)
  | .split children => .split children

theorem findSome_map_result (xs : List α) (f : α → Option β) (erase : β → γ) :
    (xs.findSome? f).map erase=xs.findSome? (fun x => (f x).map erase) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => cases he : f x <;> simp [List.findSome?_cons,he,ih]

theorem executeC_erased (node : State → Run (Decision State Answer)) (erase : Answer → OldAnswer)
    (fuel : Nat) (s : State) :
    (executeC node fuel s).1.map erase = execute (fun s => eraseDecision erase (node s).1) fuel s := by
  rw [executeC_value]
  induction fuel generalizing s with
  | zero => rfl
  | succ fuel ih =>
    simp only [execute]
    cases he : (node s).1 with
    | done answer => rfl
    | split children =>
      simp only [eraseDecision,findSome_map_result]
      congr 1
      funext child
      exact ih child

end Costed
namespace Sampling

def branchesC {n : Nat} (g : Exec.EGraph n) (s : Exec.State n) (initial p : Nat) (hp : 0<p) :
    Costed.Run (List (Exec.State n)) :=
  let measure := Exec.muC s
  let degree := D2.DC measure.1
  let first := Exec.findB1C g s degree.1
  match first.1 with
  | some v =>
    let children := Exec.b1ChildrenC g s v
    let states := Costed.mapM (fun pair => Costed.ret pair.2) children.1
    (states.1,measure.2+degree.2+first.2+children.2+states.2+4)
  | none =>
    let threshold := D2.EC initial measure.1
    let second := Exec.findB2C g s threshold.1
    match second.1 with
    | some v =>
      let children := Exec.b2ChildrenC g s v
      (children.1,measure.2+degree.2+first.2+threshold.2+second.2+children.2+5)
    | none =>
      let family := fullFamilyC g s p hp
      let children := candidatesC g s family.1
      (children.1,measure.2+degree.2+first.2+threshold.2+second.2+family.2+children.2+6)

theorem branchesC_value {n : Nat} (g : Exec.EGraph n) (s : Exec.State n) (initial p : Nat) (hp : 0<p) :
    (branchesC g s initial p hp).1=branches g s initial p hp := by
  simp only [branchesC,branches,(Exec.muC_spec _).1,D2.DC_value,Exec.findB1C_value]
  cases hfirst : findB1 g s (D2.D (Exec.mu s)) with
  | some v => simp only [Costed.mapM_value,Costed.ret,Exec.b1ChildrenC_value]
  | none =>
    simp only [D2.EC_value,Exec.findB2C_value]
    cases hsecond : Exec.findB2 g s (D2.E initial (Exec.mu s)) with
    | some v => exact Exec.b2ChildrenC_value g s v
    | none => simp only [candidatesC_value,fullFamilyC_value]

def nodeC {n : Nat} (g : Exec.EGraph n) (initial : Nat) (s : Exec.State n) :
    Costed.Run (Costed.Decision (Exec.State n) (TwoSAT.ColoringC n)) :=
  let state := Exec.saturateC g s
  let rejected := Exec.rejectC state.1
  if rejected.1 then (.done none,state.2+rejected.2+2)
  else
    let measure := Exec.muC state.1
    if measure.1=0 then
      let terminal := TwoSAT.terminalFullC g state.1
      (.done terminal.1,state.2+rejected.2+measure.2+terminal.2+4)
    else
      let cutoff := D2.smallCutoffC initial compositionM0
      if measure.1≤cutoff.1 then
        let leaf := leafSolveC g state.1
        (.done leaf.1,state.2+rejected.2+measure.2+cutoff.2+leaf.2+5)
      else
        let modulus := certifiedModuliC measure.1
        let children := branchesC g state.1 initial (1+modulus.1) (by omega)
        (.split children.1,state.2+rejected.2+measure.2+cutoff.2+modulus.2+children.2+7)

theorem nodeC_value {n : Nat} (g : Exec.EGraph n) (initial : Nat) (s : Exec.State n) :
    Costed.eraseDecision TwoSAT.eraseColoring (nodeC g initial s).1=integratedDecision g initial s := by
  simp only [nodeC,integratedDecision,Exec.saturateC_result,(Exec.rejectC_spec _).1,(Exec.muC_spec _).1]
  by_cases hr : Exec.reject (Exec.saturate g s)=true
  · simp only [hr,ite_true,Costed.eraseDecision,Option.map_none]
    rfl
  · simp only [hr,Bool.false_eq_true,ite_false]
    by_cases hz : Exec.mu (Exec.saturate g s)=0
    · simp only [hz,ite_true,Costed.eraseDecision,TwoSAT.terminalFullC_value]
    · simp only [hz,ite_false,D2.smallCutoffC_value]
      by_cases hsmall : Exec.mu (Exec.saturate g s)≤D2.smallCutoff initial compositionM0
      · simp only [hsmall,ite_true,Costed.eraseDecision,leafSolveC_value]
      · simp only [hsmall,ite_false,Costed.eraseDecision,branchesC_value,certifiedModuliC_value]

theorem nodeC_search_value {n : Nat} (g : Exec.EGraph n) (initial fuel : Nat) (s : Exec.State n) :
    (Costed.executeC (nodeC g initial) fuel s).1.map TwoSAT.eraseColoring =
      search g initial certifiedModuli fuel s := by
  rw [Costed.executeC_erased]
  have he : (fun state => Costed.eraseDecision TwoSAT.eraseColoring (nodeC g initial state).1) =
      integratedDecision g initial := funext (nodeC_value g initial)
  rw [he]
  exact integratedDecision_execute g initial fuel s

def articleSolveC {n : Nat} (g : Exec.EGraph n) (s : Exec.State n) :
    Costed.Run (Option (TwoSAT.ColoringC n)) :=
  let normalized := Exec.normalizeC g s
  match normalized.1 with
  | none => (none,normalized.2+1)
  | some t =>
    let initial := Exec.muC t
    let answer := Costed.executeC (nodeC g initial.1) (initial.1+1) t
    (answer.1,normalized.2+initial.2+answer.2+3)

theorem articleSolveC_value {n : Nat} (g : Exec.EGraph n) (s : Exec.State n) :
    (articleSolveC g s).1.map TwoSAT.eraseColoring=articleSolve g s := by
  simp only [articleSolveC,articleSolve]
  cases he : (Exec.normalizeC g s).1 with
  | none => rfl
  | some t =>
    simp only [(Exec.muC_spec _).1,nodeC_search_value,solveD2Executable,solveD2]

theorem articleSolveC_spec {n : Nat} (g : Exec.EGraph n) (s : Exec.State n) (hd : Exec.DiameterTwo g) :
    (∀ f, (articleSolveC g s).1=some f → Valid g.graph (Exec.sem s) (TwoSAT.eraseColoring f)) ∧
    ((articleSolveC g s).1=none ↔ ¬ ∃ f, Valid g.graph (Exec.sem s) f) := by
  have hs := articleSolve_spec g s hd
  have hv := articleSolveC_value g s
  constructor
  · intro f hf
    apply hs.1
    rw [← hv,hf]
    rfl
  · rw [← hs.2,← hv]
    cases (articleSolveC g s).1 <;> simp

end Sampling
end SmallDiameterColoring
