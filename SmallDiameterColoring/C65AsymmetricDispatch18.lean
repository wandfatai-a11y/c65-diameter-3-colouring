import SmallDiameterColoring.C65PreliminaryBudgets18

namespace SmallDiameterColoring.D3C65.Preliminary18
open Exec D3 Parameters18 Analysis18
open SmallDiameterColoring.D3C65.Analysis SmallDiameterColoring.C65.BranchBudgets17
noncomputable section

theorem filtered_pair_weight18 {n : Nat} (a b : State n) :
    (([a,b].filter (fun t => !reject t)).map stateWeight18).sum≤
      stateWeight18 a + (if reject b then 0 else stateWeight18 b) := by
  have positive := (weight_pos globalExponent18 (mu a)).le
  cases ha : reject a <;> cases hb : reject b <;>
    simp [ha,hb,stateWeight18] at * <;> linarith

/-- The positions short/long are retained; an unlabelled disjunction of losses is insufficient. -/
theorem asymmetric_pair_budget18 {n : Nat} (s a b : State n) (hm : 0<mu s)
    (short : mu a+1≤mu s)
    (long : reject b=false → mu b+ceilThird (longThreshold18 (mu s))≤mu s) :
    1+(([a,b].filter (fun t => !reject t)).map stateWeight18).sum≤stateWeight18 s := by
  have sum := filtered_pair_weight18 a b
  by_cases rejected : reject b=true
  · rw [rejected] at sum
    have paid := short_only_budget18 hm short
    simp only [↓reduceIte,add_zero] at sum
    exact (add_le_add_left sum 1).trans paid
  · have survives : reject b=false := Bool.eq_false_iff.mpr rejected
    rw [survives] at sum
    have drop := long survives
    have third : longThreshold18 (mu s)≤3*ceilThird (longThreshold18 (mu s)) :=
      (ceilThird_le_iff _ _).mp (le_refl _)
    have rshort : (mu a:ℝ)+1≤mu s := by exact_mod_cast short
    have rlong : (mu b:ℝ)+(ceilThird (longThreshold18 (mu s)):ℝ)≤mu s := by exact_mod_cast drop
    have rthird : (longThreshold18 (mu s):ℝ)≤3*(ceilThird (longThreshold18 (mu s)):ℝ) := by exact_mod_cast third
    have paid := threshold_asymmetric_budget (C:=32) (m:=mu s) (A:=globalExponent18)
      (short:=(mu s:ℝ)-mu a) (long:=(mu s:ℝ)-mu b) (by decide) hm
      (by norm_num [globalExponent18]) (by linarith) (by have nn : (0:ℝ)≤mu a := Nat.cast_nonneg _; linarith)
      (by change (longThreshold18 (mu s):ℝ)/3≤_; linarith)
      (by have nn : (0:ℝ)≤mu b := Nat.cast_nonneg _; linarith)
    have ea : (mu s:ℝ)-((mu s:ℝ)-mu a)=mu a := by ring
    have eb : (mu s:ℝ)-((mu s:ℝ)-mu b)=mu b := by ring
    rw [ea,eb] at paid
    have positive := (weight_pos globalExponent18 (mu b)).le
    unfold stateWeight18 at sum ⊢
    simp only [Bool.false_eq_true,↓reduceIte] at sum
    linarith

theorem b2_children_budget18 {n : Nat} (G : EGraph n) (s : State n) (v : Fin n)
    (hm : 0<mu s) (eligible : Eligible18 G s (.b2 v)) :
    1+((straightChildren18 G s (.b2 v)).map stateWeight18).sum≤stateWeight18 s := by
  apply asymmetric_pair_budget18 s _ _ hm (b2_short_progress G s v _ eligible.1)
  exact b2_long_progress G s v _ eligible.2

theorem b3_children_budget18 {n : Nat} (G : EGraph n) (s : State n) (v : Fin n)
    (hm : 0<mu s) (eligible : Eligible18 G s (.b3 v)) :
    1+((straightChildren18 G s (.b3 v)).map stateWeight18).sum≤stateWeight18 s := by
  apply asymmetric_pair_budget18 s _ _ hm (b2_short_progress G s v _ eligible.1)
  exact b3_long_progress G G (fun _ _ h => h) s v _ eligible.2

theorem b4_nonadjacent_children_budget18 {n : Nat} (G : EGraph n) (s : State n) (v z : Fin n)
    (hm : 0<mu s) (nonadjacent : ¬G.graph.Adj v z) (eligible : Eligible18 G s (.b4 v z))
    (k : Nat) (short : k+1≤mu s) :
    1+((straightChildren18 G s (.b4 v z)).map stateWeight18).sum+
      weight globalExponent18 k≤stateWeight18 s := by
  by_cases empty : straightChildren18 G s (.b4 v z)=[]
  · simpa only [empty,List.map_nil,List.sum_nil,add_zero] using short_only_budget18 hm short
  · obtain ⟨t,ht⟩ := List.exists_mem_of_ne_nil _ empty
    have first := (preliminary_straight_progress18 G s _ eligible t ht).2
    have firstDrop : mu t+longThreshold18 (mu s)≤mu s := by
      simpa only [ChildProgress18,nonadjacent,ite_false] using first
    have threshold : longThreshold18 (mu s)≤mu s := by omega
    have rthreshold : (longThreshold18 (mu s):ℝ)≤mu s := by exact_mod_cast threshold
    have mone : (1:ℝ)≤mu s := by exact_mod_cast hm
    have bnonneg := (weight_pos globalExponent18 ((mu s:ℝ)-longThreshold18 (mu s))).le
    have sum := list_weight_bound18 (straightChildren18 G s (.b4 v z)) stateWeight18
      (weight globalExponent18 ((mu s:ℝ)-longThreshold18 (mu s))) (by
        intro u hu
        have drop : mu u+longThreshold18 (mu s)≤mu s := by
          simpa only [ChildProgress18,nonadjacent,ite_false] using
            (preliminary_straight_progress18 G s _ eligible u hu).2
        have realDrop : (mu u:ℝ)+(longThreshold18 (mu s):ℝ)≤mu s := by exact_mod_cast drop
        exact weight_monotone18 (Nat.cast_nonneg _) (by linarith))
    have card : ((straightChildren18 G s (.b4 v z)).length:ℝ)≤6 := by
      exact_mod_cast straight_children_length18 G s (.b4 v z)
    have total := sum.trans (mul_le_mul_of_nonneg_right card bnonneg)
    have rshort : (k:ℝ)+1≤mu s := by exact_mod_cast short
    have shortBound := weight_monotone18 (Nat.cast_nonneg k) (show (k:ℝ)≤(mu s:ℝ)-1 by linarith)
    have paid := threshold_asymmetric_budget (C:=32) (m:=mu s) (A:=globalExponent18)
      (short:=1) (long:=(longThreshold18 (mu s):ℝ)) (by decide) hm
      (by norm_num [globalExponent18]) (le_refl _) mone
      (by change (longThreshold18 (mu s):ℝ)/3≤_; have nn : (0:ℝ)≤longThreshold18 (mu s) := Nat.cast_nonneg _; linarith) rthreshold
    change 1+((straightChildren18 G s (.b4 v z)).map stateWeight18).sum+
      weight globalExponent18 k≤weight globalExponent18 (mu s)
    linarith

end
end SmallDiameterColoring.D3C65.Preliminary18
