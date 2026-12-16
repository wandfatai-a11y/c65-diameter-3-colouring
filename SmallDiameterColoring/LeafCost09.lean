import SmallDiameterColoring.ParameterCost09
import SmallDiameterColoring.ColoringGenerationCost

namespace SmallDiameterColoring
namespace Sampling

-- All guesses are constructed and paid before findSomeM scans a prefix.
-- Returned color functions retain their query counters until materialization.
def ternaryVerticesC {n : Nat} (s : Exec.State n) : Costed.Run (List (Fin n)) :=
  let vs := Exec.ofFnC (fun v : Fin n => v)
  let ts := Costed.filterM (Exec.ternaryC s) vs.1
  (ts.1,vs.2+ts.2+1)

theorem ternaryVerticesC_value {n : Nat} (s : Exec.State n) :
    (ternaryVerticesC s).1=ternaryVertices s := by
  simp only [ternaryVerticesC,Costed.filterM_value,Exec.ternaryC_result,(Exec.ofFnC_spec _).1,ternaryVertices,List.finRange]

theorem ternaryVerticesC_bound {n : Nat} (s : Exec.State n) :
    (ternaryVerticesC s).2 ≤ n*(3*s.length+10)+n+3 := by
  have hb := Costed.filterM_bound (Exec.ternaryC s) (Exec.ofFnC (fun v : Fin n => v)).1 (3*s.length+6)
    (by intro v hv; exact Exec.ternaryC_bound s v)
  simp only [(Exec.ofFnC_spec _).1,List.length_ofFn] at hb
  simp only [Nat.add_assoc,Nat.reduceAdd] at hb
  simp only [ternaryVerticesC,(Exec.ofFnC_spec _).1,(Exec.ofFnC_spec _).2]
  omega

def leafTrialC {n : Nat} (g : Exec.EGraph n) (s : Exec.State n) (vertices : List (Fin n))
    (guess : TwoSAT.ColoringC n) : Costed.Run (Option (TwoSAT.ColoringC n)) :=
  let child := pinChildC g s vertices guess
  let answer := TwoSAT.terminalFullC g child.1
  (answer.1,child.2+answer.2+1)

theorem leafTrialC_value {n : Nat} (g : Exec.EGraph n) (s : Exec.State n) (vertices : List (Fin n))
    (guess : TwoSAT.ColoringC n) :
    (leafTrialC g s vertices guess).1.map TwoSAT.eraseColoring =
      TwoSAT.terminal g (Exec.pinChild g s vertices (TwoSAT.eraseColoring guess)) := by
  simp only [leafTrialC,TwoSAT.terminalFullC_value,pinChildC_value]

theorem leafTrialC_length {n : Nat} (g : Exec.EGraph n) (s : Exec.State n) (vertices : List (Fin n))
    (guess : TwoSAT.ColoringC n) : (pinChildC g s vertices guess).1.length ≤ s.length := by
  rw [pinChildC_value]
  exact Nat.le_trans (Exec.saturate_spec g _).2.2.1 (List.length_filter_le _ _)

def leafTrialBudget (n : Nat) : Nat := 3*n*(2*n+9)+Exec.polynomial n+TwoSAT.terminalBudget n+4

theorem leafTrialC_bound {n : Nat} (g : Exec.EGraph n) (s : Exec.State n) (vertices : List (Fin n))
    (guess : TwoSAT.ColoringC n) (hv : vertices.length ≤ n)
    (hq : ∀ v, (guess v).2 ≤ n+1) (hs : s.length ≤ 3*n) (he : g.edges.length ≤ n*n) :
    (leafTrialC g s vertices guess).2 ≤ leafTrialBudget n := by
  have hp := pinChildC_bound g s vertices guess (n+1) hq hs he
  have ht := TwoSAT.terminalFullC_polynomial g (pinChildC g s vertices guess).1
    (Nat.le_trans (leafTrialC_length g s vertices guess) hs) he
  have hm : s.length*(vertices.length+(n+1)+8) ≤ 3*n*(2*n+9) := Nat.mul_le_mul hs (by omega)
  simp only [leafTrialC,leafTrialBudget]
  omega

theorem leafTrialC_query {n : Nat} (g : Exec.EGraph n) (s : Exec.State n) (vertices : List (Fin n))
    (guess answer : TwoSAT.ColoringC n) (ha : (leafTrialC g s vertices guess).1=some answer)
    (hs : s.length ≤ 3*n) : ∀ v, (answer v).2 ≤ 10*n+13 := by
  have hh := TwoSAT.terminalFullC_query g (pinChildC g s vertices guess).1 answer ha
  have hl := leafTrialC_length g s vertices guess
  intro v
  have hv := hh v
  omega

def leafSolveC {n : Nat} (g : Exec.EGraph n) (s : Exec.State n) : Costed.Run (Option (TwoSAT.ColoringC n)) :=
  let vertices := ternaryVerticesC s
  let guesses := coloringsC vertices.1
  let answer := Costed.findSomeM (leafTrialC g s vertices.1) guesses.1
  (answer.1,vertices.2+guesses.2+answer.2+2)

theorem leafTrials_value {n : Nat} (g : Exec.EGraph n) (s : Exec.State n) (vertices : List (Fin n))
    (guesses : List (TwoSAT.ColoringC n)) :
    (Costed.findSomeM (leafTrialC g s vertices) guesses).1.map TwoSAT.eraseColoring =
      guesses.findSome? (fun guess => TwoSAT.terminal g (Exec.pinChild g s vertices (TwoSAT.eraseColoring guess))) := by
  induction guesses with
  | nil => rfl
  | cons guess guesses ih =>
    have ht := leafTrialC_value g s vertices guess
    simp only [Costed.findSomeM,List.findSome?_cons]
    cases ha : (leafTrialC g s vertices guess).1 with
    | none => simp only [ha,Option.map_none] at ht; rw [← ht]; exact ih
    | some answer => simp only [ha,Option.map_some] at ht; rw [← ht]; rfl

theorem leafSolveC_value {n : Nat} (g : Exec.EGraph n) (s : Exec.State n) :
    (leafSolveC g s).1.map TwoSAT.eraseColoring=leafSolve g s := by
  simp only [leafSolveC,leafTrials_value,ternaryVerticesC_value,leafSolve]
  rw [← coloringsC_value,List.findSome?_map]
  rfl

def leafBudget (n : Nat) : Nat :=
  n*(9*n+10)+n+100*(n+1)+leafTrialBudget n+8

theorem leafSolveC_bound {n : Nat} (g : Exec.EGraph n) (s : Exec.State n)
    (hs : s.length ≤ 3*n) (he : g.edges.length ≤ n*n) :
    (leafSolveC g s).2 ≤ leafBudget n*3^(Exec.mu s) := by
  have hv : (ternaryVerticesC s).1.length=Exec.mu s := by rw [ternaryVerticesC_value,ternaryVertices_length]
  have hmu := D2.mu_le_vertices s
  have hlen : (coloringsC (ternaryVerticesC s).1).1.length=3^(Exec.mu s) := by
    have hh := congrArg List.length (coloringsC_value (ternaryVerticesC s).1)
    simpa only [List.length_map,colorings_length,hv] using hh
  have hfind := Costed.findSomeM_bound (leafTrialC g s (ternaryVerticesC s).1)
    (coloringsC (ternaryVerticesC s).1).1 (leafTrialBudget n) (by
      intro guess hg
      apply leafTrialC_bound g s _ guess (by omega) _ hs he
      intro v
      have hq := coloringsC_query (ternaryVerticesC s).1 guess hg v
      omega)
  rw [hlen] at hfind
  have hgen := coloringsC_generation_bound (ternaryVerticesC s).1
  rw [hv] at hgen
  have hgen' : 100*(Exec.mu s+1)*3^(Exec.mu s) ≤ 100*(n+1)*3^(Exec.mu s) := by gcongr
  have hvs := ternaryVerticesC_bound s
  have hvs' : n*(3*s.length+10) ≤ n*(9*n+10) := Nat.mul_le_mul_left n (by omega)
  have hpow : 1 ≤ 3^(Exec.mu s) := Nat.one_le_pow _ _ (by decide)
  have haux := Nat.mul_le_mul_left (n*(9*n+10)+n+6) hpow
  simp only [leafSolveC,leafBudget]
  nlinarith

theorem leafSolveC_query {n : Nat} (g : Exec.EGraph n) (s : Exec.State n) (answer : TwoSAT.ColoringC n)
    (ha : (leafSolveC g s).1=some answer) (hs : s.length ≤ 3*n) : ∀ v, (answer v).2 ≤ 10*n+13 := by
  have hex : ∃ guess ∈ (coloringsC (ternaryVerticesC s).1).1,
      (leafTrialC g s (ternaryVerticesC s).1 guess).1=some answer := by
    have he : ((coloringsC (ternaryVerticesC s).1).1.findSome?
      (fun guess => (leafTrialC g s (ternaryVerticesC s).1 guess).1))=some answer := by
      simpa only [leafSolveC,Costed.findSomeM_value] using ha
    exact List.exists_of_findSome?_eq_some he
  obtain ⟨guess,hg,he⟩ := hex
  exact leafTrialC_query g s _ guess answer he hs

theorem leafSolveC_materialize {n : Nat} (g : Exec.EGraph n) (s : Exec.State n) (answer : TwoSAT.ColoringC n)
    (ha : (leafSolveC g s).1=some answer) (hs : s.length ≤ 3*n) :
    (TwoSAT.materializeC answer).2 ≤ n*(10*n+17)+3 :=
  (TwoSAT.materializeC_spec answer (10*n+13) (leafSolveC_query g s answer ha hs)).2

end Sampling
end SmallDiameterColoring
