import SmallDiameterColoring.D2DataProgram13

namespace SmallDiameterColoring.Sampling

set_option maxHeartbeats 4000000
attribute [local irreducible] compositionM0 certifiedModuli certifiedModuliC

-- The representation invariant needed by execution follows from the actual
-- source branches for every state; no admissibility hypothesis is assumed.
theorem branches_child_sublist15 {n : Nat} (g : Exec.EGraph n) (s : Exec.State n)
    (initial p : Nat) (hp : 0<p) (t : Exec.State n) (ht : t∈branches g s initial p hp) :
    t.Sublist s := by
  unfold branches at ht
  split at ht
  · obtain ⟨⟨c,u⟩,hu,he⟩ := List.mem_map.mp ht
    change u=t at he
    subst t
    obtain ⟨_,hr,rfl⟩ := (Exec.mem_b1Children g s _ c u).mp hu
    exact Exec.child_sublist g s _ _
  · split at ht
    · have hh := List.mem_filter.mp ht
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hh
      rcases hh.1 with rfl | rfl
      · exact Exec.shortChild_sublist g s _ _
      · exact Exec.child_sublist g s _ _
    · have hh := List.mem_filter.mp ht
      obtain ⟨vs,hvs,ht⟩ := List.mem_flatMap.mp hh.1
      obtain ⟨f,hf,rfl⟩ := List.mem_map.mp ht
      exact Exec.pinChild_sublist g s _ _

theorem integratedDecision_child_sublist15 {n : Nat} (g : Exec.EGraph n) (initial : Nat)
    (s : Exec.State n) (children : List (Exec.State n))
    (step : integratedDecision g initial s=.split children) (t : Exec.State n) (ht : t∈children) :
    t.Sublist s := by
  unfold integratedDecision at step
  dsimp only at step
  split at step
  · contradiction
  · split at step
    · contradiction
    · split at step
      · contradiction
      · have hc := Costed.Decision.split.inj step
        rw [←hc] at ht
        exact (branches_child_sublist15 g (Exec.saturate g s) initial _ (by omega) t ht).trans (Exec.saturate_sublist g s)

theorem nodeDataC_child_sublist15 {n : Nat} (g : Exec.EGraph n) (initial : Nat)
    (s : Exec.State n) (children : List (Exec.State n))
    (step : (nodeDataC g initial s).1=.split children) (t : Exec.State n) (ht : t∈children) :
    t.Sublist s := by
  have hd := congrArg Prod.fst (nodeDataC_exact g initial s)
  rw [step] at hd
  have hcost : (nodeC g initial s).1=.split children := by
    simpa only [Costed.eraseDecision] using hd.symm
  have hv := nodeC_value g initial s
  rw [hcost] at hv
  have hsource : integratedDecision g initial s=.split children := by
    simpa only [Costed.eraseDecision] using hv.symm
  exact integratedDecision_child_sublist15 g initial s children hsource t ht

theorem nodeDataC_child_size15 {n : Nat} (g : Exec.EGraph n) (initial : Nat)
    (s : Exec.State n) (hs : s.length≤3*n) (children : List (Exec.State n))
    (step : (nodeDataC g initial s).1=.split children) : ∀t∈children, t.length≤3*n := by
  intro t ht
  exact (nodeDataC_child_sublist15 g initial s children step t ht).length_le.trans hs

theorem terminalFirstOrderC_answer_state15 {n : Nat} (g : Exec.EGraph n) (s : Exec.State n)
    (answer : TwoSAT.TerminalColorData n) (h : (terminalFirstOrderC g s).1=some answer) : answer.state=s := by
  change (TwoSAT.solveFirstOrderC n (TwoSAT.reduceC g s).1).1.map (fun a => TwoSAT.TerminalColorData.mk s a)=some answer at h
  obtain ⟨a,ha,rfl⟩ := Option.map_eq_some_iff.mp h
  rfl

theorem leafTrialFirstOrderC_answer_sublist15 {n : Nat} (g : Exec.EGraph n) (s : Exec.State n)
    (vertices : List (Fin n)) (a : ColoringData n) (answer : TwoSAT.TerminalColorData n)
    (h : (leafTrialFirstOrderC g s vertices a).1=some answer) : answer.state.Sublist s := by
  change (terminalFirstOrderC g (pinChildC g s vertices a.query).1).1=some answer at h
  have hs := terminalFirstOrderC_answer_state15 g (pinChildC g s vertices a.query).1 answer h
  rw [hs,pinChildC_value]
  exact Exec.pinChild_sublist g s _ _

theorem leafFind_answer_sublist15 {n : Nat} (g : Exec.EGraph n) (s : Exec.State n)
    (vertices : List (Fin n)) (guesses : List (ColoringData n)) (answer : TwoSAT.TerminalColorData n)
    (h : (Costed.findSomeM (leafTrialFirstOrderC g s vertices) guesses).1=some answer) : answer.state.Sublist s := by
  induction guesses with
  | nil => simp [Costed.findSomeM] at h
  | cons a guesses ih =>
    cases ha : (leafTrialFirstOrderC g s vertices a).1 with
    | none =>
      simp only [Costed.findSomeM,ha] at h
      exact ih h
    | some b =>
      simp only [Costed.findSomeM,ha,Option.some.injEq] at h
      subst answer
      exact leafTrialFirstOrderC_answer_sublist15 g s vertices a b ha

theorem leafFirstOrderC_answer_sublist15 {n : Nat} (g : Exec.EGraph n) (s : Exec.State n)
    (answer : TwoSAT.TerminalColorData n) (h : (leafFirstOrderC g s).1=some answer) : answer.state.Sublist s := by
  exact leafFind_answer_sublist15 g s (ternaryVerticesC s).1 (coloringsDataC (ternaryVerticesC s).1).1 answer h

theorem nodeDataC_answer_sublist15 {n : Nat} (g : Exec.EGraph n) (initial : Nat)
    (s : Exec.State n) (answer : TwoSAT.TerminalColorData n)
    (h : (nodeDataC g initial s).1=.done (some answer)) : answer.state.Sublist s := by
  simp only [nodeDataC] at h
  split at h
  · cases Costed.Decision.done.inj h
  · split at h
    · have ht := Costed.Decision.done.inj h
      have ha := terminalFirstOrderC_answer_state15 g (Exec.saturateC g s).1 answer ht
      rw [ha,Exec.saturateC_result]
      exact Exec.saturate_sublist g s
    · split at h
      · have ht := Costed.Decision.done.inj h
        have ha := leafFirstOrderC_answer_sublist15 g (Exec.saturateC g s).1 answer ht
        rw [Exec.saturateC_result] at ha
        exact ha.trans (Exec.saturate_sublist g s)
      · cases h

theorem scanChildrenDataC_some_mem15 {n : Nat} (g : Exec.EGraph n) (initial fuel : Nat)
    (states : List (Exec.State n)) (answer : TwoSAT.TerminalColorData n)
    (h : (scanChildrenDataC g initial fuel states).1=some answer) :
    ∃s∈states, (executeDataC g initial fuel s).1=some answer := by
  induction states with
  | nil => simp [scanChildrenDataC] at h
  | cons s states ih =>
    cases hs : (executeDataC g initial fuel s).1 with
    | none =>
      simp only [scanChildrenDataC,hs] at h
      obtain ⟨t,ht,he⟩ := ih h
      exact ⟨t,by simp [ht],he⟩
    | some b =>
      simp only [scanChildrenDataC,hs,Option.some.injEq] at h
      subst answer
      exact ⟨s,by simp,hs⟩

theorem executeDataC_answer_sublist15 {n : Nat} (g : Exec.EGraph n) (initial fuel : Nat)
    (s : Exec.State n) (answer : TwoSAT.TerminalColorData n)
    (h : (executeDataC g initial fuel s).1=some answer) : answer.state.Sublist s := by
  induction fuel generalizing s with
  | zero => simp [executeDataC] at h
  | succ fuel ih =>
    cases hn : (nodeDataC g initial s).1 with
    | done out =>
      simp only [executeDataC,hn] at h
      exact nodeDataC_answer_sublist15 g initial s answer (hn.trans (congrArg Costed.Decision.done h))
    | split children =>
      simp only [executeDataC,hn] at h
      obtain ⟨t,ht,he⟩ := scanChildrenDataC_some_mem15 g initial fuel children answer h
      exact (ih t he).trans (nodeDataC_child_sublist15 g initial s children hn t ht)

theorem articleSolveDataC_answer_sublist15 {n : Nat} (g : Exec.EGraph n) (s : Exec.State n)
    (answer : TwoSAT.TerminalColorData n) (h : (articleSolveDataC g s).1=some answer) : answer.state.Sublist s := by
  cases hn : (Exec.normalizeC g s).1 with
  | none => simp only [articleSolveDataC,hn] at h; contradiction
  | some t =>
    simp only [articleSolveDataC,hn] at h
    have ha := executeDataC_answer_sublist15 g (Exec.muC t).1 ((Exec.muC t).1+1) t answer h
    have ht : t=Exec.saturate g s := by
      simp only [Exec.normalizeC,Exec.saturateC_result] at hn
      split at hn
      · contradiction
      · exact (Option.some.inj hn).symm
    rw [ht] at ha
    exact ha.trans (Exec.saturate_sublist g s)

end SmallDiameterColoring.Sampling
