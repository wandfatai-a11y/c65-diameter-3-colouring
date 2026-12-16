import SmallDiameterColoring.C65GainBranchMass18

namespace SmallDiameterColoring.D3C65.Gain.Solver18
open Exec D3 Parameters18 Phase18 Analysis18
open SmallDiameterColoring.D3C65.Analysis
noncomputable section

def liveBranches18 {p : Problem18} (bs : List (Branch18 p)) : List (Branch18 p) :=
  bs.filter (fun b => !rejected b.child.data)

theorem live_branch_mass18 (p : Problem18) (bs : List (Branch18 p)) :
    ((liveBranches18 bs).map (fun b => gainWeight18 b.child.data)).sum=(bs.map branchWeight18).sum := by
  induction bs with
  | nil => rfl
  | cons b bs ih => cases hr : rejected b.child.data <;> simp [liveBranches18,branchWeight18,hr] at ih ⊢ <;> exact ih

theorem filter_weight_le18 {n : Nat} (xs : List (Instance n)) :
    ((xs.filter (fun I => !rejected I)).map gainWeight18).sum≤(xs.map gainWeight18).sum := by
  rw [filtered_weight_sum18]
  apply List.sum_le_sum
  intro I _
  cases hr : rejected I
  · exact le_refl _
  · exact (weight_pos globalExponent18 (ternarySet I).card).le

theorem expansion_mass_bound18 (p : Problem18) (hp : Admissible18 p)
    (bs : List (Branch18 p)) (computed : expansion18 p=some bs) :
    ((liveBranches18 bs).map (fun b => weight globalExponent18 b.child.measure)).sum≤
      weight globalExponent18 p.measure := by
  change ((liveBranches18 bs).map (fun b => gainWeight18 b.child.data)).sum≤gainWeight18 p.data
  rw [live_branch_mass18]
  unfold expansion18 at computed
  split at computed
  · rename_i large
    have quant := quantitative18 p.measure large
    cases sel : selectRule18 p.data with
    | some r =>
      simp only [sel,Option.some.injEq] at computed
      subst bs
      have paid := preliminary_mass_budget18 p r (selectRule_sound18 p.data r sel) quant.positive
      linarith
    | none =>
      obtain ⟨trees,chosen,count,mass,cover,drop⟩ := gain_macro_budget18 p.data hp.2.1 hp.2.2 hp.1
        (by simpa only [Problem18.measure,encodedState_measure] using large) (selectRule_quiet18 p.data sel)
      simp only [sel,chosen] at computed
      have equal : (trees.flatMap PhaseTree18.exits).map (sameBranch18 p)=bs := Option.some.inj computed
      subst bs
      rw [sameBranches_weight18]
      apply (filter_weight_le18 _).trans
      simpa only [exitMass18,forestExits18,gainWeight18,encodedState_measure] using mass
  · simp at computed

theorem preliminary_raw_length18 (p : Problem18) (r : Rule18 p.vertices) :
    (preliminaryBranches18 p r).length≤7 := by
  cases r with
  | b1 v => simp [preliminaryBranches18,b1ChildrenGain18]
  | path v => simp [preliminaryBranches18]
  | b4 x y h =>
    have merge : (mergeTrial18 p x y h).toList.length≤1 := by cases mergeTrial18 p x y h <;> simp
    simp only [preliminaryBranches18,List.length_append,List.length_map,unequal_pairs_length18]
    omega

end
end SmallDiameterColoring.D3C65.Gain.Solver18
