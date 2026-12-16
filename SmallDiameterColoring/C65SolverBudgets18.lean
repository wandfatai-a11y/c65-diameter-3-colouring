import SmallDiameterColoring.C65SolverExpansion18
import SmallDiameterColoring.C65AsymmetricDispatch18

namespace SmallDiameterColoring.D3C65.Solver18
open Exec D3 Sampling Parameters18 Preliminary18 Controller18 Analysis18
open Analysis
noncomputable section

def branchWeight18 {p : Problem18} (b : Branch18 p) : ℝ := weight globalExponent18 b.child.measure

def branchMass18 {p : Problem18} (bs : List (Branch18 p)) : ℝ := (bs.map branchWeight18).sum

theorem equality_adjacent_none18 (p : Problem18) (v z : Fin p.vertices)
    (ha : p.graph.graph.Adj v z) : equalityTrial18 p v z=none := by
  cases p with
  | mk n G s =>
    cases n with
    | zero => exact v.elim0
    | succ k => simp [equalityTrial18,ha]

theorem preliminary_mass_bound18 (p : Problem18) (r : Choice18 p.vertices)
    (hm : 0<p.measure) (eligible : Eligible18 p.graph p.state r) :
    branchMass18 (preliminaryBranches18 p r)≤weight globalExponent18 p.measure := by
  cases r with
  | b1 v =>
    have paid := b1_children_budget18 p.graph p.state v hm eligible
    change 1+_≤weight globalExponent18 p.measure at paid
    have bound := le_trans (show ((straightChildren18 p.graph p.state (.b1 v)).map stateWeight18).sum≤1+((straightChildren18 p.graph p.state (.b1 v)).map stateWeight18).sum by linarith) paid
    simpa [branchMass18,preliminaryBranches18,branchWeight18,sameBranch18,stateWeight18,Problem18.measure,List.map_map] using bound
  | b2 v =>
    have paid := b2_children_budget18 p.graph p.state v hm eligible
    have bound := le_trans (show ((straightChildren18 p.graph p.state (.b2 v)).map stateWeight18).sum≤1+((straightChildren18 p.graph p.state (.b2 v)).map stateWeight18).sum by linarith) paid
    simpa [branchMass18,preliminaryBranches18,branchWeight18,sameBranch18,stateWeight18,Problem18.measure,List.map_map] using bound
  | b3 v =>
    have paid := b3_children_budget18 p.graph p.state v hm eligible
    have bound := le_trans (show ((straightChildren18 p.graph p.state (.b3 v)).map stateWeight18).sum≤1+((straightChildren18 p.graph p.state (.b3 v)).map stateWeight18).sum by linarith) paid
    simpa [branchMass18,preliminaryBranches18,branchWeight18,sameBranch18,stateWeight18,Problem18.measure,List.map_map] using bound
  | b4 v z =>
    by_cases ha : p.graph.graph.Adj v z
    · have noTrial := equality_adjacent_none18 p v z ha
      have paid := b4_adjacent_children_budget18 p.graph p.state v z hm ha eligible
      have bound := le_trans (show ((straightChildren18 p.graph p.state (.b4 v z)).map stateWeight18).sum≤1+((straightChildren18 p.graph p.state (.b4 v z)).map stateWeight18).sum by linarith) paid
      simpa [branchMass18,preliminaryBranches18,noTrial,branchWeight18,sameBranch18,stateWeight18,Problem18.measure,List.map_map] using bound
    · cases trial : equalityTrial18 p v z with
      | none =>
        have paid := b4_nonadjacent_children_budget18 p.graph p.state v z hm ha eligible 0 (by change 0+1≤p.measure; omega)
        norm_num only [Nat.cast_zero] at paid
        have positive := weight_pos globalExponent18 0
        have bound : ((straightChildren18 p.graph p.state (.b4 v z)).map stateWeight18).sum≤stateWeight18 p.state := by linarith
        simpa [branchMass18,preliminaryBranches18,trial,branchWeight18,sameBranch18,stateWeight18,Problem18.measure,List.map_map] using bound
      | some b =>
        have loss := equality_trial_measure18 p v z b trial eligible.2.1
        cases hr : reject b.child.state with
        | true =>
          have paid := b4_nonadjacent_children_budget18 p.graph p.state v z hm ha eligible 0 (by change 0+1≤p.measure; omega)
          norm_num only [Nat.cast_zero] at paid
          have positive := weight_pos globalExponent18 0
          have bound : ((straightChildren18 p.graph p.state (.b4 v z)).map stateWeight18).sum≤stateWeight18 p.state := by linarith
          simpa [branchMass18,preliminaryBranches18,trial,hr,branchWeight18,sameBranch18,stateWeight18,Problem18.measure,List.map_map] using bound
        | false =>
          have paid := b4_nonadjacent_children_budget18 p.graph p.state v z hm ha eligible b.child.measure loss
          have bound : ((straightChildren18 p.graph p.state (.b4 v z)).map stateWeight18).sum+weight globalExponent18 b.child.measure≤stateWeight18 p.state := by linarith
          simpa [branchMass18,preliminaryBranches18,trial,hr,branchWeight18,sameBranch18,stateWeight18,Problem18.measure,List.map_map] using bound

theorem expansion_mass_bound18 (p : Problem18) (hp : Admissible18 p) (bs : List (Branch18 p))
    (computed : expansion18 p=some bs) :
    branchMass18 bs≤weight globalExponent18 p.measure := by
  unfold expansion18 at computed
  split at computed
  · rename_i large
    have hl : largeCheck18 p.measure=true := large
    cases selected : Preliminary18.select18 p.graph p.state with
    | some r =>
      simp only [selected,Option.some.injEq] at computed
      cases computed
      exact preliminary_mass_bound18 p r (quantitative18 p.measure hl).positive
        (select_some_eligible18 p.graph p.state r selected)
    | none =>
      simp only [selected] at computed
      have quiet := (select_none_iff18 p.graph p.state).mp selected
      obtain ⟨trees,result,count,mass,_⟩ := ordinary_macro_budget18 p.graph p.state hp.2.1 hp.2.2 hp.1 hl quiet
      simp only [result,Option.map_some,Option.some.injEq] at computed
      cases computed
      simpa [branchMass18,branchWeight18,sameBranch18,Problem18.measure,exitMass18,forestExits18,List.map_map] using mass
  · simp at computed

end
end SmallDiameterColoring.D3C65.Solver18
