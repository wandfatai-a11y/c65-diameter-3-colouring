import SmallDiameterColoring.ConcreteNode09
import SmallDiameterColoring.DirectCandidateCost09

set_option maxRecDepth 4096
set_option maxHeartbeats 4000000

namespace SmallDiameterColoring
namespace Sampling

attribute [local irreducible] compositionM0

def muBudget09 (n : Nat) := n*(9*n+12)+n+4
def rejectBudget09 (n : Nat) := n*(9*n+14)+n+3
def firstBudget09 (n : Nat) := n*(Exec.degreeBudget n (3*n) (n*n)+4)+n+3
def branchPolynomial09 (n : Nat) := muBudget09 n+parameterBudget09 n+firstBudget09 n+
  Exec.findB2Budget n (3*n) (n*n)+Exec.b1Budget n+Exec.b2Budget n+50
def finalPolynomial09 (n : Nat) := fullFamilyBudget n (3*n) (n*n) (2*n)+2*candidateDirectBudget n+4
def nodePolynomial09 (n : Nat) := Exec.polynomial n+rejectBudget09 n+muBudget09 n+parameterBudget09 n+
  branchPolynomial09 n+finalPolynomial09 n+TwoSAT.terminalBudget n+leafBudget n+100

theorem muC_uniform09 {n : Nat} (s : Exec.State n) (hs : s.length≤3*n) :
    (Exec.muC s).2≤muBudget09 n := by
  have h := Nat.mul_le_mul_left n (show 3*s.length+12≤9*n+12 by omega)
  apply (Exec.muC_spec s).2.trans
  unfold muBudget09
  omega

theorem rejectC_uniform09 {n : Nat} (s : Exec.State n) (hs : s.length≤3*n) :
    (Exec.rejectC s).2≤rejectBudget09 n := by
  have h := Nat.mul_le_mul_left n (show 3*s.length+14≤9*n+14 by omega)
  apply (Exec.rejectC_spec s).2.trans
  unfold rejectBudget09
  omega

theorem branchesC_b1_bound09 {n : Nat} (g : Exec.EGraph n) (s : Exec.State n)
    (initial p : Nat) (hp : 0<p) (v : Fin n) (hi : initial≤n)
    (hs : s.length≤3*n) (he : g.edges.length≤n*n)
    (hfirst : findB1 g s (D2.D (Exec.mu s))=some v) :
    (branchesC g s initial p hp).2+2*(branchesC g s initial p hp).1.length+2≤branchPolynomial09 n := by
  have hm := muC_uniform09 s hs
  have hparam := parameters_uniform09 n initial (Exec.mu s) compositionM0 hi (D2.mu_le_vertices s)
  have hfind := Exec.findB1C_polynomial g s (D2.D (Exec.mu s)) hs he
  have hchildren := Exec.b1ChildrenC_bound g s v hs he
  have hlen : (Exec.b1ChildrenC g s v).1.length≤3 := by
    rw [Exec.b1ChildrenC_value]
    unfold Exec.b1Children
    exact Nat.le_trans (List.length_filterMap_le _ _) (by simp)
  have hmap := Costed.mapM_bound (fun pair : Color×Exec.State n => Costed.ret pair.2)
    (Exec.b1ChildrenC g s v).1 1 (by intro pair hpair; rfl)
  have hlenmap : (Costed.mapM (fun pair : Color×Exec.State n => Costed.ret pair.2)
      (Exec.b1ChildrenC g s v).1).1.length≤3 := by
    rw [Costed.mapM_value,List.length_map]
    exact hlen
  simp only [branchesC,(Exec.muC_spec _).1,D2.DC_value,Exec.findB1C_value,hfirst]
  unfold branchPolynomial09 firstBudget09
  try dsimp only at *
  nlinarith

theorem branchesC_b2_bound09 {n : Nat} (g : Exec.EGraph n) (s : Exec.State n)
    (initial p : Nat) (hp : 0<p) (v : Fin n) (hi : initial≤n)
    (hs : s.length≤3*n) (he : g.edges.length≤n*n)
    (hfirst : findB1 g s (D2.D (Exec.mu s))=none)
    (hsecond : Exec.findB2 g s (D2.E initial (Exec.mu s))=some v) :
    (branchesC g s initial p hp).2+2*(branchesC g s initial p hp).1.length+2≤branchPolynomial09 n := by
  have hm := muC_uniform09 s hs
  have hparam := parameters_uniform09 n initial (Exec.mu s) compositionM0 hi (D2.mu_le_vertices s)
  have hfind := Exec.findB1C_polynomial g s (D2.D (Exec.mu s)) hs he
  have hsecondCost := Exec.findB2C_polynomial g s (D2.E initial (Exec.mu s)) hs he
  have hchildren := Exec.b2ChildrenC_bound g s v hs he
  have hlen : (Exec.b2ChildrenC g s v).1.length≤2 := by
    rw [Exec.b2ChildrenC_value]
    unfold Exec.b2Children
    exact Nat.le_trans (List.length_filter_le _ _) (by simp)
  simp only [branchesC,(Exec.muC_spec _).1,D2.DC_value,Exec.findB1C_value,hfirst,
    D2.EC_value,Exec.findB2C_value,hsecond]
  unfold branchPolynomial09 firstBudget09
  try dsimp only at *
  omega

theorem final_family_and_candidates09 {n : Nat} (g : Exec.EGraph n) (s : Exec.State n)
    (p : Nat) (hp0 : 0<p) (hm : 0<Exec.mu s) (hp : p≤2*Exec.mu s)
    (hs : s.length≤3*n) (he : g.edges.length≤n*n) :
    (((fullFamilyC g s p hp0).2+(candidatesC g s (fullFamilyC g s p hp0).1).2+
      2*(candidatesC g s (fullFamilyC g s p hp0).1).1.length+2 : Nat) : ℝ)≤
      (finalPolynomial09 n : ℝ)*(2 : ℝ)^((((4*K+20 : Nat) : ℝ))*Recurrence.cubeRoot (Exec.mu s)) := by
  let Z := (2 : ℝ)^((((4*K+20 : Nat) : ℝ))*Recurrence.cubeRoot (Exec.mu s))
  have hq := Recurrence.cubeRoot_nonneg (Exec.mu s) (by positivity)
  have hZ : 1≤Z := by
    have hz := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ)≤2)
      (show (0 : ℝ)≤(((4*K+20 : Nat) : ℝ))*Recurrence.cubeRoot (Exec.mu s) by exact mul_nonneg (Nat.cast_nonneg _) hq)
    simpa only [Real.rpow_zero] using hz
  have hfamily := fullFamilyC_polynomial g s p hp0 hs he (by have hh := D2.mu_le_vertices s; omega)
  have hc := fullFamily_candidatesC_actual_bound g s p hp0 hm hs he
  have hraw := final_all_guesses_exponential g s p hp0 hm hp
  have hlen : (candidatesC g s (fullFamily g s p hp0)).1.length≤
      (rawCandidates g s (fullFamily g s p hp0)).length := by
    rw [candidatesC_value]
    exact List.length_filter_le _ _
  rw [fullFamilyC_value]
  have hfamily' := Nat.cast_le (α := ℝ).mpr hfamily
  have hc' := Nat.cast_le (α := ℝ).mpr hc
  have hlen' := Nat.cast_le (α := ℝ).mpr hlen
  have hf : (fullFamilyBudget n (3*n) (n*n) (2*n) : ℝ)≤
      (fullFamilyBudget n (3*n) (n*n) (2*n) : ℝ)*Z := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hZ (Nat.cast_nonneg _)
  have hmul := mul_le_mul_of_nonneg_right hraw (show (0 : ℝ)≤(candidateDirectBudget n : ℝ)+2 by positivity)
  dsimp only [Z] at *
  unfold finalPolynomial09
  push_cast at *
  nlinarith

theorem branchesC_final_bound09 {n : Nat} (g : Exec.EGraph n) (s : Exec.State n)
    (initial p : Nat) (hp0 : 0<p) (hi : initial≤n) (hm : 0<Exec.mu s) (hp : p≤2*Exec.mu s)
    (hs : s.length≤3*n) (he : g.edges.length≤n*n)
    (hfirst : findB1 g s (D2.D (Exec.mu s))=none)
    (hsecond : Exec.findB2 g s (D2.E initial (Exec.mu s))=none) :
    (((branchesC g s initial p hp0).2+2*(branchesC g s initial p hp0).1.length+2 : Nat) : ℝ)≤
      ((branchPolynomial09 n+finalPolynomial09 n : Nat) : ℝ)*
        (2 : ℝ)^((((4*K+20 : Nat) : ℝ))*Recurrence.cubeRoot (Exec.mu s)) := by
  have hmu := muC_uniform09 s hs
  have hparam := parameters_uniform09 n initial (Exec.mu s) compositionM0 hi (D2.mu_le_vertices s)
  have hfind := Exec.findB1C_polynomial g s (D2.D (Exec.mu s)) hs he
  have hsecondCost := Exec.findB2C_polynomial g s (D2.E initial (Exec.mu s)) hs he
  have hfinal := final_family_and_candidates09 g s p hp0 hm hp hs he
  have hpre : (Exec.muC s).2+(D2.DC (Exec.mu s)).2+
      (Exec.findB1C g s (D2.D (Exec.mu s))).2+(D2.EC initial (Exec.mu s)).2+
      (Exec.findB2C g s (D2.E initial (Exec.mu s))).2+6≤branchPolynomial09 n := by
    unfold branchPolynomial09 firstBudget09
    omega
  have hq := Recurrence.cubeRoot_nonneg (Exec.mu s) (by positivity)
  have hZ : 1≤(2 : ℝ)^((((4*K+20 : Nat) : ℝ))*Recurrence.cubeRoot (Exec.mu s)) := by
    have hz := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ)≤2)
      (show (0 : ℝ)≤(((4*K+20 : Nat) : ℝ))*Recurrence.cubeRoot (Exec.mu s) by exact mul_nonneg (Nat.cast_nonneg _) hq)
    simpa only [Real.rpow_zero] using hz
  have hpre' := Nat.cast_le (α := ℝ).mpr hpre
  have hmul : (branchPolynomial09 n : ℝ)≤(branchPolynomial09 n : ℝ)*
      (2 : ℝ)^((((4*K+20 : Nat) : ℝ))*Recurrence.cubeRoot (Exec.mu s)) := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hZ (Nat.cast_nonneg _)
  simp only [branchesC,(Exec.muC_spec _).1,D2.DC_value,Exec.findB1C_value,hfirst,
    D2.EC_value,Exec.findB2C_value,hsecond]
  try dsimp only at *
  push_cast at *
  nlinarith only [hpre',hfinal,hmul]

def prefixBudget09 (n : Nat) := Exec.polynomial n+rejectBudget09 n+muBudget09 n+parameterBudget09 n+10

theorem nodeC_active09 {n : Nat} (g : Exec.EGraph n) (s : Exec.State n) (initial : Nat)
    (hI : Exec.Admissible g initial s) (ha : D2.smallCutoff initial compositionM0<Exec.mu s) :
    nodeC g initial s =
      let branches := branchesC g s initial (1+(certifiedModuliC (Exec.mu s)).1) (by omega)
      (.split branches.1,(Exec.saturateC g s).2+(Exec.rejectC s).2+(Exec.muC s).2+
        (D2.smallCutoffC initial compositionM0).2+(certifiedModuliC (Exec.mu s)).2+branches.2+7) := by
  have hs := Exec.saturate_of_saturated g s hI.saturated
  have hm : ¬Exec.mu s=0 := by omega
  have hn : ¬Exec.mu s≤D2.smallCutoff initial compositionM0 := by omega
  simp only [nodeC,Exec.saturateC_result,hs,(Exec.rejectC_spec _).1,hI.nonempty,
    Bool.false_eq_true,ite_false,(Exec.muC_spec _).1,hm,D2.smallCutoffC_value,hn]

theorem nodeC_prefix_bound09 {n : Nat} (g : Exec.EGraph n) (s : Exec.State n) (initial : Nat)
    (hi : initial≤n) (hs : s.length≤3*n) (he : g.edges.length≤n*n) :
    (Exec.saturateC g s).2+(Exec.rejectC s).2+(Exec.muC s).2+
      (D2.smallCutoffC initial compositionM0).2+(certifiedModuliC (Exec.mu s)).2+7≤prefixBudget09 n := by
  have hsat := Exec.polynomial_bound g s hs he
  have hr := rejectC_uniform09 s hs
  have hmu := muC_uniform09 s hs
  have hp := parameters_uniform09 n initial (Exec.mu s) compositionM0 hi (D2.mu_le_vertices s)
  unfold prefixBudget09
  omega

theorem nodeC_b1_bound09 {n : Nat} (g : Exec.EGraph n) (s : Exec.State n) (initial : Nat)
    (children : List (Exec.State n)) (v : Fin n) (hi : initial≤n) (he : g.edges.length≤n*n)
    (hI : Exec.Admissible g initial s) (ha : D2.smallCutoff initial compositionM0<Exec.mu s)
    (hfirst : findB1 g s (D2.D (Exec.mu s))=some v)
    (hnode : (nodeC g initial s).1=.split children) :
    (nodeC g initial s).2+2*children.length+2≤nodePolynomial09 n := by
  have hp := nodeC_prefix_bound09 g s initial hi hI.size he
  have hb := branchesC_b1_bound09 g s initial (1+(certifiedModuliC (Exec.mu s)).1) (by omega) v hi hI.size he hfirst
  have hv := nodeC_active09 g s initial hI ha
  rw [hv] at hnode ⊢
  have hchildren := Costed.Decision.split.inj hnode
  rw [← hchildren]
  unfold nodePolynomial09 prefixBudget09 at *
  try dsimp only at *
  omega

theorem nodeC_b2_bound09 {n : Nat} (g : Exec.EGraph n) (s : Exec.State n) (initial : Nat)
    (children : List (Exec.State n)) (v : Fin n) (hi : initial≤n) (he : g.edges.length≤n*n)
    (hI : Exec.Admissible g initial s) (ha : D2.smallCutoff initial compositionM0<Exec.mu s)
    (hfirst : findB1 g s (D2.D (Exec.mu s))=none)
    (hsecond : Exec.findB2 g s (D2.E initial (Exec.mu s))=some v)
    (hnode : (nodeC g initial s).1=.split children) :
    (nodeC g initial s).2+2*children.length+2≤nodePolynomial09 n := by
  have hp := nodeC_prefix_bound09 g s initial hi hI.size he
  have hb := branchesC_b2_bound09 g s initial (1+(certifiedModuliC (Exec.mu s)).1) (by omega) v hi hI.size he hfirst hsecond
  have hv := nodeC_active09 g s initial hI ha
  rw [hv] at hnode ⊢
  have hchildren := Costed.Decision.split.inj hnode
  rw [← hchildren]
  unfold nodePolynomial09 prefixBudget09 at *
  try dsimp only at *
  omega

theorem certified_modulus_upper09 (measure : Nat) (hm : 0<measure) :
    1+certifiedModuli measure≤2*measure := by
  have hp := primeSearch_spec measure hm
  unfold certifiedModuli
  rw [max_eq_left (by omega : 1≤measure)]
  have hh := hp.1.two_le
  omega

theorem nodeC_final_bound09 {n : Nat} (g : Exec.EGraph n) (s : Exec.State n) (initial : Nat)
    (children : List (Exec.State n)) (hi : initial≤n) (he : g.edges.length≤n*n)
    (hI : Exec.Admissible g initial s) (ha : D2.smallCutoff initial compositionM0<Exec.mu s)
    (hfirst : findB1 g s (D2.D (Exec.mu s))=none)
    (hsecond : Exec.findB2 g s (D2.E initial (Exec.mu s))=none)
    (hnode : (nodeC g initial s).1=.split children) :
    (((nodeC g initial s).2+2*children.length+2 : Nat) : ℝ)≤(nodePolynomial09 n : ℝ)*
      (2 : ℝ)^((((4*K+20 : Nat) : ℝ))*Recurrence.cubeRoot (Exec.mu s)) := by
  have hm : 0<Exec.mu s := by omega
  have hp := nodeC_prefix_bound09 g s initial hi hI.size he
  have hprime : 1+(certifiedModuliC (Exec.mu s)).1≤2*Exec.mu s := by
    rw [certifiedModuliC_value]
    exact certified_modulus_upper09 _ hm
  have hb := branchesC_final_bound09 g s initial (1+(certifiedModuliC (Exec.mu s)).1) (by omega)
    hi hm hprime hI.size he hfirst hsecond
  have hv := nodeC_active09 g s initial hI ha
  rw [hv] at hnode ⊢
  have hchildren := Costed.Decision.split.inj hnode
  rw [← hchildren]
  have hq := Recurrence.cubeRoot_nonneg (Exec.mu s) (by positivity)
  have hZ : 1≤(2 : ℝ)^((((4*K+20 : Nat) : ℝ))*Recurrence.cubeRoot (Exec.mu s)) := by
    have hz := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ)≤2)
      (show (0 : ℝ)≤(((4*K+20 : Nat) : ℝ))*Recurrence.cubeRoot (Exec.mu s) by exact mul_nonneg (Nat.cast_nonneg _) hq)
    simpa only [Real.rpow_zero] using hz
  have hp' := Nat.cast_le (α := ℝ).mpr hp
  have hscale : (prefixBudget09 n : ℝ)≤(prefixBudget09 n : ℝ)*
      (2 : ℝ)^((((4*K+20 : Nat) : ℝ))*Recurrence.cubeRoot (Exec.mu s)) := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hZ (Nat.cast_nonneg _)
  have hP : prefixBudget09 n+branchPolynomial09 n+finalPolynomial09 n≤nodePolynomial09 n := by
    unfold prefixBudget09 nodePolynomial09
    omega
  have hP' := Nat.cast_le (α := ℝ).mpr hP
  have hmul := mul_le_mul_of_nonneg_right hP' (show (0 : ℝ)≤
    (2 : ℝ)^((((4*K+20 : Nat) : ℝ))*Recurrence.cubeRoot (Exec.mu s)) by positivity)
  try dsimp only at *
  push_cast at *
  nlinarith only [hp',hb,hscale,hmul]

theorem nodeC_done_bound09 {n : Nat} (g : Exec.EGraph n) (s : Exec.State n) (initial : Nat)
    (answer : Option (TwoSAT.ColoringC n)) (hi : initial≤n) (he : g.edges.length≤n*n)
    (hI : Exec.Admissible g initial s) (hnode : (nodeC g initial s).1=.done answer) :
    (nodeC g initial s).2+1≤nodePolynomial09 n*3^(D2.smallCutoff initial compositionM0) := by
  have hs := Exec.saturate_of_saturated g s hI.saturated
  have hsat := Exec.polynomial_bound g s hI.size he
  have hr := rejectC_uniform09 s hI.size
  have hmu := muC_uniform09 s hI.size
  have hp := parameters_uniform09 n initial (Exec.mu s) compositionM0 hi (D2.mu_le_vertices s)
  have hpow : 1≤3^(D2.smallCutoff initial compositionM0) := Nat.one_le_pow _ _ (by decide)
  have hbase : Exec.polynomial n+rejectBudget09 n+muBudget09 n+parameterBudget09 n+
      TwoSAT.terminalBudget n+leafBudget n+10≤nodePolynomial09 n := by
    unfold nodePolynomial09
    omega
  have hscale := Nat.mul_le_mul_right (3^(D2.smallCutoff initial compositionM0)) hbase
  have hcommon := Nat.mul_le_mul_left
    (Exec.polynomial n+rejectBudget09 n+muBudget09 n+parameterBudget09 n+TwoSAT.terminalBudget n+10) hpow
  simp only [nodeC,Exec.saturateC_result,hs,(Exec.rejectC_spec _).1,hI.nonempty,
    Bool.false_eq_true,ite_false,(Exec.muC_spec _).1] at hnode ⊢
  by_cases hz : Exec.mu s=0
  · simp only [hz,ite_true]
    have ht := TwoSAT.terminalFullC_polynomial g s hI.size he
    nlinarith
  · simp only [hz,ite_false,D2.smallCutoffC_value] at hnode ⊢
    by_cases hsmall : Exec.mu s≤D2.smallCutoff initial compositionM0
    · simp only [hsmall,ite_true]
      have hl := leafSolveC_bound g s hI.size he
      have hmon : leafBudget n*3^(Exec.mu s)≤leafBudget n*3^(D2.smallCutoff initial compositionM0) :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hsmall)
      nlinarith
    · simp only [hsmall,ite_false] at hnode
      exact Costed.Decision.noConfusion hnode

theorem nodePolynomial09_positive (n : Nat) : 1≤nodePolynomial09 n := by
  unfold nodePolynomial09
  omega


end Sampling
end SmallDiameterColoring
