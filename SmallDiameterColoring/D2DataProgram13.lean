import SmallDiameterColoring.ColoringClosure13
import SmallDiameterColoring.SATDataEval13
import SmallDiameterColoring.D2CounterTheorem09

namespace SmallDiameterColoring.Sampling

-- This module closes the DATA interfaces of the concrete D2 source program.
-- It is not a reification of every primitive into a RAM/bit instruction set.

def terminalFirstOrderC {n : Nat} (g : Exec.EGraph n) (s : Exec.State n) :
    Costed.Run (Option (TwoSAT.TerminalColorData n)) :=
  let reduced := TwoSAT.reduceC g s
  let answer := TwoSAT.solveFirstOrderC n reduced.1
  (answer.1.map (fun a => ⟨s,a⟩),reduced.2+answer.2+3)

theorem terminalFirstOrderC_exact {n : Nat} (g : Exec.EGraph n) (s : Exec.State n) :
    terminalFirstOrderC g s=TwoSAT.terminalDataC g s := by
  simp only [terminalFirstOrderC,TwoSAT.terminalDataC,TwoSAT.solveFirstOrderC_exact]

def leafTrialFirstOrderC {n : Nat} (g : Exec.EGraph n) (s : Exec.State n) (vertices : List (Fin n))
    (guess : ColoringData n) : Costed.Run (Option (TwoSAT.TerminalColorData n)) :=
  let child := pinChildC g s vertices guess.query
  let answer := terminalFirstOrderC g child.1
  (answer.1,child.2+answer.2+1)

theorem leafTrialFirstOrderC_exact {n : Nat} (g : Exec.EGraph n) (s : Exec.State n)
    (vertices : List (Fin n)) (guess : ColoringData n) :
    leafTrialFirstOrderC g s vertices guess=leafTrialDataC g s vertices guess := by
  simp only [leafTrialFirstOrderC,leafTrialDataC,terminalFirstOrderC_exact]

def leafFirstOrderC {n : Nat} (g : Exec.EGraph n) (s : Exec.State n) :
    Costed.Run (Option (TwoSAT.TerminalColorData n)) :=
  let vertices := ternaryVerticesC s
  let guesses := coloringsDataC vertices.1
  let answer := Costed.findSomeM (leafTrialFirstOrderC g s vertices.1) guesses.1
  (answer.1,vertices.2+guesses.2+answer.2+2)

theorem leafFirstOrderC_exact {n : Nat} (g : Exec.EGraph n) (s : Exec.State n) :
    leafFirstOrderC g s=leafSolveDataC g s := by
  have he : leafTrialFirstOrderC g s (ternaryVerticesC s).1=
      leafTrialDataC g s (ternaryVerticesC s).1 := by
    funext guess
    exact leafTrialFirstOrderC_exact g s (ternaryVerticesC s).1 guess
  simp only [leafFirstOrderC,leafSolveDataC,he]

def branchesDataC {n : Nat} (g : Exec.EGraph n) (s : Exec.State n) (initial p : Nat) (hp : 0<p) :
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
      let children := candidatesDataC g s family.1
      (children.1,measure.2+degree.2+first.2+threshold.2+second.2+family.2+children.2+6)

theorem branchesDataC_exact {n : Nat} (g : Exec.EGraph n) (s : Exec.State n)
    (initial p : Nat) (hp : 0<p) : branchesDataC g s initial p hp=branchesC g s initial p hp := by
  simp only [branchesDataC,branchesC,candidatesDataC_exact]
  rfl

def nodeDataC {n : Nat} (g : Exec.EGraph n) (initial : Nat) (s : Exec.State n) :
    Costed.Run (Costed.Decision (Exec.State n) (TwoSAT.TerminalColorData n)) :=
  let state := Exec.saturateC g s
  let rejected := Exec.rejectC state.1
  if rejected.1 then (.done none,state.2+rejected.2+2)
  else
    let measure := Exec.muC state.1
    if measure.1=0 then
      let terminal := terminalFirstOrderC g state.1
      (.done terminal.1,state.2+rejected.2+measure.2+terminal.2+4)
    else
      let cutoff := D2.smallCutoffC initial compositionM0
      if measure.1≤cutoff.1 then
        let leaf := leafFirstOrderC g state.1
        (.done leaf.1,state.2+rejected.2+measure.2+cutoff.2+leaf.2+5)
      else
        let modulus := certifiedModuliC measure.1
        let children := branchesDataC g state.1 initial (1+modulus.1) (by omega)
        (.split children.1,state.2+rejected.2+measure.2+cutoff.2+modulus.2+children.2+7)

theorem nodeDataC_exact {n : Nat} (g : Exec.EGraph n) (initial : Nat) (s : Exec.State n) :
    (Costed.eraseDecision TwoSAT.TerminalColorData.query (nodeDataC g initial s).1,
      (nodeDataC g initial s).2)=nodeC g initial s := by
  dsimp only [nodeDataC,nodeC]
  split
  · rfl
  · split
    · rw [terminalFirstOrderC_exact,←TwoSAT.terminalDataC_exact]
      rfl
    · split
      · rw [leafFirstOrderC_exact,←leafSolveDataC_exact]
        rfl
      · rw [branchesDataC_exact]
        rfl

-- Specialized source executor: the node is fixed, not an input callback.
mutual
  def executeDataC {n : Nat} (g : Exec.EGraph n) (initial : Nat) :
      Nat → Exec.State n → Costed.Run (Option (TwoSAT.TerminalColorData n))
    | 0,_ => (none,1)
    | fuel+1,s =>
      let step := nodeDataC g initial s
      match step.1 with
      | .done answer => (answer,step.2+1)
      | .split children =>
        let result := scanChildrenDataC g initial fuel children
        (result.1,step.2+result.2+1)
  def scanChildrenDataC {n : Nat} (g : Exec.EGraph n) (initial : Nat) :
      Nat → List (Exec.State n) → Costed.Run (Option (TwoSAT.TerminalColorData n))
    | _,[] => (none,1)
    | fuel,s::states =>
      let first := executeDataC g initial fuel s
      match first.1 with
      | some answer => (some answer,first.2+2)
      | none => let rest := scanChildrenDataC g initial fuel states; (rest.1,first.2+rest.2+2)
end

theorem scanChildrenDataC_as_find {n : Nat} (g : Exec.EGraph n) (initial fuel : Nat)
    (states : List (Exec.State n)) :
    scanChildrenDataC g initial fuel states=Costed.findSomeM (executeDataC g initial fuel) states := by
  induction states with
  | nil => simp only [scanChildrenDataC,Costed.findSomeM]
  | cons s states ih =>
    simp only [scanChildrenDataC,Costed.findSomeM,ih]
    cases (executeDataC g initial fuel s).1 <;> rfl

theorem executeDataC_exact {n : Nat} (g : Exec.EGraph n) (initial fuel : Nat) (s : Exec.State n) :
    ((executeDataC g initial fuel s).1.map TwoSAT.TerminalColorData.query,
      (executeDataC g initial fuel s).2)=Costed.executeC (nodeC g initial) fuel s := by
  induction fuel generalizing s with
  | zero => simp only [executeDataC,Costed.executeC,Option.map_none]; rfl
  | succ fuel ih =>
    have hn := nodeDataC_exact g initial s
    simp only [executeDataC,Costed.executeC]
    rw [←hn]
    cases hd : (nodeDataC g initial s).1 with
    | done answer => rfl
    | split children =>
      simp only [Costed.eraseDecision,scanChildrenDataC_as_find]
      have hf := findSomeM_output13 TwoSAT.TerminalColorData.query
        (executeDataC g initial fuel) children
      have he : (fun child =>
          let z := executeDataC g initial fuel child
          (z.1.map TwoSAT.TerminalColorData.query,z.2))=Costed.executeC (nodeC g initial) fuel := by
        funext child
        exact ih child
      rw [he] at hf
      rw [←hf]

def articleSolveDataC {n : Nat} (g : Exec.EGraph n) (s : Exec.State n) :
    Costed.Run (Option (TwoSAT.TerminalColorData n)) :=
  let normalized := Exec.normalizeC g s
  match normalized.1 with
  | none => (none,normalized.2+1)
  | some t =>
    let initial := Exec.muC t
    let answer := executeDataC g initial.1 (initial.1+1) t
    (answer.1,normalized.2+initial.2+answer.2+3)

theorem articleSolveDataC_exact {n : Nat} (g : Exec.EGraph n) (s : Exec.State n) :
    ((articleSolveDataC g s).1.map TwoSAT.TerminalColorData.query,
      (articleSolveDataC g s).2)=articleSolveC g s := by
  dsimp only [articleSolveDataC,articleSolveC]
  cases hn : (Exec.normalizeC g s).1 with
  | none => rfl
  | some t => dsimp only; rw [←executeDataC_exact]

def terminalLookupDataC {n : Nat} (answer : TwoSAT.TerminalColorData n) (v : Fin n) : Costed.Run Color :=
  let d := TwoSAT.viewC answer.state v
  let q := answer.assignment.queryDataC v
  (TwoSAT.decode d.1 q.1,d.2+q.2+3)

theorem terminalLookupDataC_exact {n : Nat} (answer : TwoSAT.TerminalColorData n) (v : Fin n) :
    terminalLookupDataC answer v=answer.query v := by
  simp only [terminalLookupDataC,TwoSAT.TerminalColorData.query,TwoSAT.AssignmentData.queryDataC_exact]

def materializeScanDataC {n : Nat} (answer : TwoSAT.TerminalColorData n) :
    List (Fin n) → Costed.Run (List Color)
  | [] => ([],1)
  | v::vs =>
    let q := terminalLookupDataC answer v
    let rest := materializeScanDataC answer vs
    (q.1::rest.1,q.2+rest.2+3)

theorem materializeScanDataC_exact {n : Nat} (answer : TwoSAT.TerminalColorData n)
    (vertices : List (Fin n)) : materializeScanDataC answer vertices=Costed.mapM answer.query vertices := by
  induction vertices with
  | nil => rfl
  | cons v vs ih => simp only [materializeScanDataC,Costed.mapM,terminalLookupDataC_exact,ih]

def materializeDataC {n : Nat} (answer : TwoSAT.TerminalColorData n) : Costed.Run (List Color) :=
  let vertices := Exec.ofFnC (fun v : Fin n => v)
  let output := materializeScanDataC answer vertices.1
  (output.1,vertices.2+output.2+1)

theorem materializeDataC_exact {n : Nat} (answer : TwoSAT.TerminalColorData n) :
    materializeDataC answer=TwoSAT.materializeC answer.query := by
  simp only [materializeDataC,TwoSAT.materializeC,materializeScanDataC_exact]

def articleMaterializedDataC {n : Nat} (g : Exec.EGraph n) (s : Exec.State n) :
    Costed.Run (Option (List Color)) :=
  let result := articleSolveDataC g s
  match result.1 with
  | none => (none,result.2+1)
  | some answer => let output := materializeDataC answer; (some output.1,result.2+output.2+2)

theorem articleMaterializedDataC_exact {n : Nat} (g : Exec.EGraph n) (s : Exec.State n) :
    articleMaterializedDataC g s=articleMaterializedC g s := by
  have h := articleSolveDataC_exact g s
  dsimp only [articleMaterializedDataC,articleMaterializedC]
  rw [←h]
  cases ha : (articleSolveDataC g s).1 with
  | none => rfl
  | some answer => simp only [materializeDataC_exact]; rfl

theorem articleSolveDataC_value {n : Nat} (g : Exec.EGraph n) (s : Exec.State n) :
    (articleSolveDataC g s).1.map (fun a => TwoSAT.eraseColoring a.query)=articleSolve g s := by
  have h := congrArg Prod.fst (articleSolveDataC_exact g s)
  have hv := articleSolveC_value g s
  rw [←h] at hv
  simpa only [Option.map_map,Function.comp_def] using hv

theorem articleSolveDataC_spec {n : Nat} (g : Exec.EGraph n) (s : Exec.State n)
    (hd : Exec.DiameterTwo g) :
    (∀ answer, (articleSolveDataC g s).1=some answer →
      Valid g.graph (Exec.sem s) (TwoSAT.eraseColoring answer.query)) ∧
    ((articleSolveDataC g s).1=none ↔ ¬∃ f, Valid g.graph (Exec.sem s) f) := by
  have hs := articleSolve_spec g s hd
  have hv := articleSolveDataC_value g s
  constructor
  · intro answer ha
    apply hs.1
    rw [←hv,ha]
    rfl
  · rw [←hs.2,←hv]
    cases (articleSolveDataC g s).1 <;> simp

noncomputable section

-- This is a source-counter theorem. No conclusion about RAM/Turing time is
-- inferred from return-value equality or from the use of first-order data.
theorem d2_data_source_counter_correctness13 :
    ∃ B : ℝ, 0<B ∧ ∀ {n : Nat} (g : Exec.EGraph n) (s : Exec.State n),
      s.length≤3*n → s.Nodup → g.edges.length≤n*n → Exec.DiameterTwo g →
      ((articleMaterializedDataC g s).1=(articleSolve g s).map (fun f => (List.finRange n).map f)) ∧
      ((articleSolveDataC g s).1=none ↔ ¬∃ f, Valid g.graph (Exec.sem s) f) ∧
      (∀ answer, (articleSolveDataC g s).1=some answer →
        Valid g.graph (Exec.sem s) (TwoSAT.eraseColoring answer.query)) ∧
      ((articleMaterializedDataC g s).2 : ℝ)≤B*(n+2 : ℝ)^12*
        Recurrence.weight (constantC09+2) (articleInitialMeasure g s) := by
  obtain ⟨B,hB,hbound⟩ := d2_counter_monomial09
  refine ⟨B,hB,?_⟩
  intro n g s hs hn he hd
  have hspec := articleSolveDataC_spec g s hd
  rw [articleMaterializedDataC_exact]
  exact ⟨articleMaterializedC_value g s,hspec.2,hspec.1,hbound g s hs hn he⟩

end
end SmallDiameterColoring.Sampling
