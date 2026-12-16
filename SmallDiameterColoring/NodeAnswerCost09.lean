import SmallDiameterColoring.ConcreteNode09

namespace SmallDiameterColoring
namespace Sampling

attribute [local irreducible] compositionM0 certifiedModuli

theorem nodeC_answer_query {n : Nat} (g : Exec.EGraph n) (initial : Nat) (s : Exec.State n)
    (answer : TwoSAT.ColoringC n) (ha : (nodeC g initial s).1=.done (some answer))
    (hs : s.length≤3*n) : ∀ v, (answer v).2≤10*n+13 := by
  have hlen : (Exec.saturateC g s).1.length≤3*n := by
    rw [Exec.saturateC_result]
    exact Nat.le_trans (Exec.saturate_spec g s).2.2.1 hs
  simp only [nodeC] at ha
  split at ha
  · cases ha
  · split at ha
    · have he := Costed.Decision.done.inj ha
      have hq := TwoSAT.terminalFullC_query g (Exec.saturateC g s).1 answer he
      intro v
      have hh := hq v
      omega
    · split at ha
      · exact leafSolveC_query g (Exec.saturateC g s).1 answer (Costed.Decision.done.inj ha) hlen
      · cases ha

theorem nodeC_children_closed {n : Nat} (g : Exec.EGraph n) (initial : Nat) (s : Exec.State n)
    (hs : Exec.Admissible g initial s) (children : List (Exec.State n))
    (he : (nodeC g initial s).1=.split children) : ∀ t∈children, Exec.Admissible g initial t := by
  have hv := nodeC_value g initial s
  rw [he] at hv
  exact integratedDecision_closed g initial s hs children hv.symm

theorem executeC_answer_query {n : Nat} (g : Exec.EGraph n) (initial fuel : Nat) (s : Exec.State n)
    (hs : Exec.Admissible g initial s) (answer : TwoSAT.ColoringC n)
    (ha : (Costed.executeC (nodeC g initial) fuel s).1=some answer) :
    ∀ v, (answer v).2≤10*n+13 := by
  induction fuel generalizing s with
  | zero => simp only [Costed.executeC] at ha; cases ha
  | succ fuel ih =>
    simp only [Costed.executeC] at ha
    cases he : (nodeC g initial s).1 with
    | done output =>
      simp only [he] at ha
      exact nodeC_answer_query g initial s answer (by rw [he,ha]) hs.size
    | split children =>
      simp only [he,Costed.findSomeM_value] at ha
      obtain ⟨child,hc,ha⟩ := List.exists_of_findSome?_eq_some ha
      exact ih child (nodeC_children_closed g initial s hs children he child hc) ha

theorem articleSolveC_query {n : Nat} (g : Exec.EGraph n) (s : Exec.State n)
    (hs : s.length≤3*n) (hn : s.Nodup) (answer : TwoSAT.ColoringC n)
    (ha : (articleSolveC g s).1=some answer) : ∀ v, (answer v).2≤10*n+13 := by
  simp only [articleSolveC] at ha
  cases he : (Exec.normalizeC g s).1 with
  | none => simp only [he] at ha; cases ha
  | some t =>
    simp only [he,(Exec.muC_spec _).1] at ha
    exact executeC_answer_query g (Exec.mu t) (Exec.mu t+1) t
      (Exec.normalization_admissible g s t hs hn he) answer ha

theorem articleSolveC_materialize_bound {n : Nat} (g : Exec.EGraph n) (s : Exec.State n)
    (hs : s.length≤3*n) (hn : s.Nodup) (answer : TwoSAT.ColoringC n)
    (ha : (articleSolveC g s).1=some answer) :
    (TwoSAT.materializeC answer).2≤n*(10*n+17)+3 :=
  (TwoSAT.materializeC_spec answer (10*n+13) (articleSolveC_query g s hs hn answer ha)).2

def articleMaterializedC {n : Nat} (g : Exec.EGraph n) (s : Exec.State n) :
    Costed.Run (Option (List Color)) :=
  let result := articleSolveC g s
  match result.1 with
  | none => (none,result.2+1)
  | some answer => let output := TwoSAT.materializeC answer; (some output.1,result.2+output.2+2)

theorem articleMaterializedC_value {n : Nat} (g : Exec.EGraph n) (s : Exec.State n) :
    (articleMaterializedC g s).1 = (articleSolve g s).map
      (fun f => (List.finRange n).map f) := by
  have hv := articleSolveC_value g s
  simp only [articleMaterializedC]
  cases he : (articleSolveC g s).1 with
  | none => simp only [he,Option.map_none] at hv ⊢; rw [← hv]; rfl
  | some answer =>
    simp only [he,Option.map_some] at hv ⊢
    rw [← hv]
    simp only [TwoSAT.materializeC,Costed.mapM_value,(Exec.ofFnC_spec _).1,Option.map_some]
    rfl

theorem articleMaterializedC_bound {n : Nat} (g : Exec.EGraph n) (s : Exec.State n)
    (hs : s.length≤3*n) (hn : s.Nodup) :
    (articleMaterializedC g s).2≤(articleSolveC g s).2+n*(10*n+17)+5 := by
  simp only [articleMaterializedC]
  cases he : (articleSolveC g s).1 with
  | none => simp only [he]; omega
  | some answer =>
    have hb := articleSolveC_materialize_bound g s hs hn answer he
    simp only [he]
    omega

end Sampling
end SmallDiameterColoring
