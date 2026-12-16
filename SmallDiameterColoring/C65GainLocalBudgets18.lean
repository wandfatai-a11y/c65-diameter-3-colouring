import SmallDiameterColoring.C65GainSelection18
import SmallDiameterColoring.C65AsymmetricDispatch18

namespace SmallDiameterColoring.D3C65.Gain.Phase18
open Exec D3 Parameters18 Analysis18
open SmallDiameterColoring.D3C65.Analysis
noncomputable section

def gainWeight18 {n : Nat} (I : Instance n) : ℝ := weight globalExponent18 (ternarySet I).card

theorem b1_gain_budget18 {n : Nat} (I : Instance n) (v : Fin n)
    (hm : 0<(ternarySet I).card) (eligible : Eligible18 I (.b1 v)) :
    1+(((b1ChildrenGain18 I v).filter (fun J => !rejected J)).map gainWeight18).sum≤gainWeight18 I := by
  let children := ((b1ChildrenGain18 I v).filter (fun J => !rejected J)).map encodedState
  have count : children.length≤6 := by
    have h := List.length_filter_le (fun J => !rejected J) (b1ChildrenGain18 I v)
    simp only [b1ChildrenGain18,List.length_map,List.length_finRange] at h
    dsimp [children]
    rw [List.length_map]
    simp only [b1ChildrenGain18]
    omega
  have drop : ∀t∈children,mu t+delta18 (mu (encodedState I))≤mu (encodedState I) := by
    intro t ht
    obtain ⟨J,hj,eq⟩ := List.mem_map.mp ht
    subst t
    obtain ⟨hc,hr⟩ := List.mem_filter.mp hj
    obtain ⟨c,_,eq⟩ := List.mem_map.mp hc
    subst J
    have survives : rejected (child I v c)=false := by simpa using hr
    simpa only [encodedState_measure] using b1Gain_progress18 I v c _ eligible survives
  have paid := Preliminary18.all_delta_children_budget18 (encodedState I) children
    (by simpa only [encodedState_measure] using hm) count drop
  simpa only [children,List.map_map,Function.comp_def,Preliminary18.stateWeight18,
    encodedState_measure,gainWeight18] using paid

theorem path_gain_budget18 {n : Nat} (I : Instance n) (v : Fin n)
    (hm : 0<(ternarySet I).card) (eligible : Eligible18 I (.path v)) :
    let c := chooseColor I v (pathTargets18 I v)
    1+((([shortChild I v c,child I v c]).filter (fun J => !rejected J)).map gainWeight18).sum≤gainWeight18 I := by
  let c := chooseColor I v (pathTargets18 I v)
  change 1+((([shortChild I v c,child I v c]).filter (fun J => !rejected J)).map gainWeight18).sum≤gainWeight18 I
  obtain ⟨cover,short,long⟩ := path_branch_contract18 I v eligible.1
  have longDrop : reject (encodedState (child I v c))=false →
      mu (encodedState (child I v c))+ceilThird (longThreshold18 (mu (encodedState I)))≤mu (encodedState I) := by
    intro hr
    have survive : rejected (child I v c)=false := by simpa only [encoded_reject18] using hr
    have base := long survive
    have third : ceilThird (longThreshold18 (mu (encodedState I)))≤ceilThird (pathTargets18 I v).card :=
      (ceilThird_le_iff _ _).mpr (eligible.2.trans ((ceilThird_le_iff _ _).mp (le_refl _)))
    have base' : (ternarySet (child I v c)).card+ceilThird (pathTargets18 I v).card≤(ternarySet I).card := base
    have total := (Nat.add_le_add_left third (ternarySet (child I v c)).card).trans base'
    simpa only [encodedState_measure] using total
  have paid := Preliminary18.asymmetric_pair_budget18 (encodedState I)
    (encodedState (shortChild I v c)) (encodedState (child I v c))
    (by simpa only [encodedState_measure] using hm)
    (by simpa only [encodedState_measure] using short) longDrop
  cases hs : rejected (shortChild I v c) <;> cases hl : rejected (child I v c) <;>
    simpa only [List.filter_cons,encoded_reject18,hs,hl,Bool.not_false,Bool.not_true,
      Bool.false_eq_true,↓reduceIte,List.filter_nil,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
      Preliminary18.stateWeight18,encodedState_measure,gainWeight18] using paid

end
end SmallDiameterColoring.D3C65.Gain.Phase18
