import SmallDiameterColoring.C65GainLocalBudgets18
import SmallDiameterColoring.C65GainPreservation18

namespace SmallDiameterColoring.D3C65.Gain.Phase18
open Exec D3 Parameters18 Analysis18
open SmallDiameterColoring.D3C65.Analysis SmallDiameterColoring.C65.BranchBudgets17
open Preliminary18
noncomputable section

def b4LongChildren18 {n : Nat} (I : Instance n) (x y : Fin n) (h : Palette) : List (Instance n) :=
  ((Solver18.unequalColorPairs18 h).map (fun st => twoChild I x y st.1 st.2)).filter (fun J => !rejected J)

theorem unequal_pairs_length18 (h : Palette) : (Solver18.unequalColorPairs18 h).length=6 := by
  have finite : ∀h : Palette,(Solver18.unequalColorPairs18 h).length=6 := by decide
  exact finite h

theorem b4_long_drop18 {n : Nat} (I : Instance n) (x y : Fin n) (h : Palette)
    (eligible : Phase18.Eligible18 I (.b4 x y h)) (J : Instance n) (member : J∈b4LongChildren18 I x y h) :
    (ternarySet J).card+longThreshold18 (mu (encodedState I))≤(ternarySet I).card := by
  obtain ⟨hm,hr⟩ := List.mem_filter.mp member
  obtain ⟨st,hst,eq⟩ := List.mem_map.mp hm
  subst J
  have unequal := (Solver18.unequalColorPairs_exact18 h st.1 st.2).mp hst
  have ht := (unequalPairs_exact h st.1 st.2).mp unequal
  have survives : rejected (twoChild I x y st.1 st.2)=false := by simpa using hr
  have drop := twoChild_gain_b4_progress I (preferred18 I) (preferred_correct18 I) x y h st.1 st.2 ht survives
  have threshold := eligible.2.2.2
  omega

-- Same numerical asymmetric estimate as ordinary B4, but the gain guard
-- survives adjacency and is represented by the finite merge proved above.
theorem b4_gain_budget18 {k : Nat} (I : Instance (k+1)) (x y : Fin (k+1))
    (h : Palette) (eligible : Phase18.Eligible18 I (.b4 x y h))
    (hm : 0<(ternarySet I).card) :
    let ne := eligible.2.2.1
    1+((b4LongChildren18 I x y h).map gainWeight18).sum+
      gainWeight18 (mergeGain18 I x y ne h)≤gainWeight18 I := by
  let ne := eligible.2.2.1
  let m := (ternarySet I).card
  let k0 := (ternarySet (mergeGain18 I x y ne h)).card
  have short : k0+1≤m := mergeGain_measure18 I x y ne h
    (Finset.mem_filter.mpr ⟨Finset.mem_univ _,eligible.1⟩)
    (Finset.mem_filter.mpr ⟨Finset.mem_univ _,eligible.2.1⟩)
  change 1+((b4LongChildren18 I x y h).map gainWeight18).sum+weight globalExponent18 k0≤weight globalExponent18 m
  by_cases empty : b4LongChildren18 I x y h=[]
  · simpa only [empty,List.map_nil,List.sum_nil,add_zero] using short_only_budget18 hm short
  · obtain ⟨J,hj⟩ := List.exists_mem_of_ne_nil _ empty
    have first := b4_long_drop18 I x y h eligible J hj
    have threshold : longThreshold18 m≤m := by
      simpa only [encodedState_measure] using (show longThreshold18 (mu (encodedState I))≤m by omega)
    have rthreshold : (longThreshold18 m:ℝ)≤m := by exact_mod_cast threshold
    have mone : (1:ℝ)≤m := by exact_mod_cast hm
    have bnonneg := (weight_pos globalExponent18 ((m:ℝ)-longThreshold18 m)).le
    have sum := list_weight_bound18 (b4LongChildren18 I x y h) gainWeight18
      (weight globalExponent18 ((m:ℝ)-longThreshold18 m)) (by
        intro J hj
        have drop := b4_long_drop18 I x y h eligible J hj
        rw [encodedState_measure] at drop
        have realDrop : ((ternarySet J).card:ℝ)+(longThreshold18 m:ℝ)≤m := by exact_mod_cast drop
        exact weight_monotone18 (Nat.cast_nonneg _) (by linarith))
    have length : (b4LongChildren18 I x y h).length≤6 := by
      exact (List.length_filter_le _ _).trans (by simp only [List.length_map,unequal_pairs_length18]; exact le_refl _)
    have card : ((b4LongChildren18 I x y h).length:ℝ)≤6 := by exact_mod_cast length
    have total := sum.trans (mul_le_mul_of_nonneg_right card bnonneg)
    have rshort : (k0:ℝ)+1≤m := by exact_mod_cast short
    have shortBound := weight_monotone18 (Nat.cast_nonneg k0) (show (k0:ℝ)≤(m:ℝ)-1 by linarith)
    have paid := threshold_asymmetric_budget (C:=32) (m:=m) (A:=globalExponent18)
      (short:=1) (long:=(longThreshold18 m:ℝ)) (by decide) hm
      (by norm_num [globalExponent18]) (le_refl _) mone
      (by change (longThreshold18 m:ℝ)/3≤_; have nn : (0:ℝ)≤longThreshold18 m := Nat.cast_nonneg _; linarith) rthreshold
    linarith

end
end SmallDiameterColoring.D3C65.Gain.Phase18
