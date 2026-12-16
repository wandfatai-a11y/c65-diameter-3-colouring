import SmallDiameterColoring.C65SolverContracts18
import SmallDiameterColoring.C65SolverQuotient18

namespace SmallDiameterColoring.D3C65.Solver18
open Exec D3 Sampling Parameters18 Preliminary18 Controller18

-- The certificate is derived for the actual candidate list, preserving its order and multiplicities.
theorem preliminary_branches_certified18 (p : Problem18) (hp : Admissible18 p)
    (large : largeCheck18 p.measure=true) (r : Choice18 p.vertices)
    (eligible : Eligible18 p.graph p.state r) : GoodExpansion18 p (preliminaryBranches18 p r) := by
  have member_spec : ∀b∈preliminaryBranches18 p r, Admissible18 b.child ∧ b.child.measure<p.measure ∧
      ∀f,b.child.Valid f → p.Valid (b.lift f) := by
    intro b hb
    rcases List.mem_append.mp hb with ordinary | equality
    · obtain ⟨s,hs,rfl⟩ := List.mem_map.mp ordinary
      exact straight_branch_certified18 p hp large r eligible s hs
    · cases r with
      | b1 v => simp at equality
      | b2 v => simp at equality
      | b3 v => simp at equality
      | b4 v z =>
        obtain ⟨hm,hr⟩ := List.mem_filter.mp equality
        have trial : equalityTrial18 p v z=some b := by simpa only [Option.mem_toList,Option.mem_iff] using hm
        have survives : reject b.child.state=false := by simpa using hr
        refine ⟨equality_trial_admissible18 p v z b trial hp survives,?_,?_⟩
        · have loss := equality_trial_measure18 p v z b trial eligible.2.1
          omega
        · exact equality_trial_sound18 p v z b trial
  constructor
  · exact fun b hb => (member_spec b hb).1
  · exact fun b hb => (member_spec b hb).2.1
  · exact fun b hb => (member_spec b hb).2.2
  · intro f hf
    rcases (preliminary_cover18 p.graph p.state r eligible f).mp hf with ordinary | equality
    · obtain ⟨s,hs,valid⟩ := ordinary
      refine ⟨sameBranch18 p s,List.mem_append_left _ (List.mem_map.mpr ⟨s,hs,rfl⟩),f,valid,rfl⟩
    · cases r with
      | b1 v => exact False.elim equality
      | b2 v => exact False.elim equality
      | b3 v => exact False.elim equality
      | b4 v z =>
        obtain ⟨hne,_,g,valid,expansion⟩ := equality
        have same : f v=f z := by
          rw [←expansion v,←expansion z]
          exact reconstruct_equal v z hne g
        obtain ⟨b,trial,survives,h,valid,recovers⟩ := equality_trial_complete18 p v z hne f hf same
        refine ⟨b,List.mem_append_right _ ?_,h,valid,recovers⟩
        apply List.mem_filter.mpr
        exact ⟨by simp [trial],by simp [survives]⟩

theorem expansion_certified18 (p : Problem18) (hp : Admissible18 p) (bs : List (Branch18 p))
    (computed : expansion18 p=some bs) : GoodExpansion18 p bs := by
  unfold expansion18 at computed
  split at computed
  · rename_i large
    have hl : largeCheck18 p.measure=true := large
    cases selected : Preliminary18.select18 p.graph p.state with
    | some r =>
      simp only [selected,Option.some.injEq] at computed
      cases computed
      exact preliminary_branches_certified18 p hp hl r (select_some_eligible18 p.graph p.state r selected)
    | none =>
      simp only [selected] at computed
      cases forest : ordinaryForest18 p.graph p.state with
      | none => simp [forest] at computed
      | some trees =>
        simp only [forest,Option.map_some,Option.some.injEq] at computed
        cases computed
        exact macro_branches_certified18 p hp hl ((select_none_iff18 p.graph p.state).mp selected) trees forest
  · simp at computed

theorem large_expands18 (p : Problem18) (hp : Admissible18 p) (large : largeCheck18 p.measure=true) :
    ∃bs,expansion18 p=some bs := by
  cases selected : Preliminary18.select18 p.graph p.state with
  | some r => exact ⟨preliminaryBranches18 p r,by simp [expansion18,large,selected]⟩
  | none =>
    have quiet := (select_none_iff18 p.graph p.state).mp selected
    obtain ⟨seeds,paths,trees,_,_,computed,_⟩ := ordinary_phase_concrete18 p.graph p.state hp.2.1 hp.2.2 hp.1 large quiet
    exact ⟨(trees.flatMap PhaseTree18.exits).map (sameBranch18 p),by simp [expansion18,large,selected,computed]⟩

end SmallDiameterColoring.D3C65.Solver18
