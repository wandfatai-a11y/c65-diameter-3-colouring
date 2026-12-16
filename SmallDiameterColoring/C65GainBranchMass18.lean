import SmallDiameterColoring.C65GainB4Budget18

namespace SmallDiameterColoring.D3C65.Gain.Solver18
open Exec D3 Parameters18 Phase18 Analysis18
open SmallDiameterColoring.D3C65.Analysis
noncomputable section

def branchWeight18 {p : Problem18} (b : Branch18 p) : ℝ :=
  if rejected b.child.data then 0 else gainWeight18 b.child.data

theorem filtered_weight_sum18 {n : Nat} (xs : List (Instance n)) :
    ((xs.filter (fun I => !rejected I)).map gainWeight18).sum=
      (xs.map (fun I => if rejected I then 0 else gainWeight18 I)).sum := by
  induction xs with
  | nil => rfl
  | cons I xs ih => cases hr : rejected I <;> simp [hr,ih]

theorem sameBranches_weight18 (p : Problem18) (xs : List (Instance p.vertices)) :
    ((xs.map (sameBranch18 p)).map branchWeight18).sum=
      ((xs.filter (fun I => !rejected I)).map gainWeight18).sum := by
  rw [filtered_weight_sum18,List.map_map]
  rfl

theorem preliminary_mass_budget18 (p : Problem18) (r : Rule18 p.vertices)
    (eligible : Eligible18 p.data r) (hm : 0<p.measure) :
    1+((preliminaryBranches18 p r).map branchWeight18).sum≤gainWeight18 p.data := by
  cases r with
  | b1 v =>
    rw [preliminaryBranches18,sameBranches_weight18]
    exact b1_gain_budget18 p.data v hm eligible
  | path v =>
    let c := chooseColor p.data v (pathTargets18 p.data v)
    have eq : preliminaryBranches18 p (.path v)=
        ([shortChild p.data v c,child p.data v c]).map (sameBranch18 p) := rfl
    rw [eq,sameBranches_weight18]
    exact path_gain_budget18 p.data v hm eligible
  | b4 x y h =>
    rcases p with ⟨n,I⟩
    cases n with
    | zero => exact Fin.elim0 x
    | succ k =>
      let ne := eligible.2.2.1
      let J := mergeGain18 I x y ne h
      have paid := b4_gain_budget18 I x y h eligible hm
      have bound : (if rejected J then 0 else gainWeight18 J)≤gainWeight18 J := by
        cases hr : rejected J
        · exact le_refl _
        · exact (weight_pos globalExponent18 (ternarySet J).card).le
      have mapped : ((unequalColorPairs18 h).map (fun st => sameBranch18 ⟨k+1,I⟩ (twoChild I x y st.1 st.2)))=
          (((unequalColorPairs18 h).map (fun st => twoChild I x y st.1 st.2)).map (sameBranch18 ⟨k+1,I⟩)) := by
        rw [List.map_map]; rfl
      change 1+((preliminaryBranches18 ⟨k+1,I⟩ (.b4 x y h)).map branchWeight18).sum≤gainWeight18 I
      rw [preliminaryBranches18,List.map_append,List.sum_append,mapped,sameBranches_weight18]
      simp only [mergeTrial18,dif_pos ne,Option.toList_some,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,branchWeight18]
      change 1+((if rejected J then 0 else gainWeight18 J)+0+
        ((b4LongChildren18 I x y h).map gainWeight18).sum)≤gainWeight18 I
      linarith

end
end SmallDiameterColoring.D3C65.Gain.Solver18
