import SmallDiameterColoring.ConcreteNodeBudget09
import SmallDiameterColoring.RulePotential09
import SmallDiameterColoring.NodeAnswerCost09

namespace SmallDiameterColoring
namespace Sampling

noncomputable section
attribute [local irreducible] compositionM0 certifiedModuli

def exponent09 : ℝ := ((4*K+20 : Nat) : ℝ)
def constantC09 : ℝ := Recurrence.chosenC exponent09
def leafFactor09 (initial : Nat) : ℝ := (3 : ℝ)^(D2.smallCutoff initial compositionM0)
def statePotential09 {n : Nat} (initial : Nat) (s : Exec.State n) : ℝ :=
  leafFactor09 initial*Recurrence.weight constantC09 (Exec.mu s)

theorem constantC09_bounds : 27≤constantC09 ∧ 96*(exponent09+1)≤constantC09 := by
  exact ⟨le_max_left _ _,le_max_right _ _⟩

theorem leafFactor09_one (initial : Nat) : 1≤leafFactor09 initial :=
  one_le_pow₀ (by norm_num : (1 : ℝ)≤3)

theorem weight_one09 (m : Nat) : 1≤Recurrence.weight constantC09 m := by
  apply Real.one_le_rpow (by norm_num : (1 : ℝ)≤2)
  exact mul_nonneg (by linarith [constantC09_bounds.1]) (Recurrence.cubeRoot_nonneg _ (by positivity))

theorem statePotential09_one {n : Nat} (initial : Nat) (s : Exec.State n) :
    1≤statePotential09 initial s := by
  have hw : 1≤Recurrence.weight constantC09 (Exec.mu s) := by
    apply Real.one_le_rpow (by norm_num : (1 : ℝ)≤2)
    exact mul_nonneg (by linarith [constantC09_bounds.1]) (Recurrence.cubeRoot_nonneg _ (by positivity))
  exact one_le_mul_of_one_le_of_one_le (leafFactor09_one initial) hw

theorem nodeC_split_active09 {n : Nat} (g : Exec.EGraph n) (initial : Nat) (s : Exec.State n)
    (hs : Exec.Admissible g initial s) (children : List (Exec.State n))
    (he : (nodeC g initial s).1=.split children) :
    D2.smallCutoff initial compositionM0<Exec.mu s ∧
      children=branches g s initial (1+certifiedModuli (Exec.mu s)) (by omega) := by
  have hv := nodeC_value g initial s
  rw [he] at hv
  simp only [Costed.eraseDecision,integratedDecision,Exec.saturate_of_saturated g s hs.saturated,
    hs.nonempty,Bool.false_eq_true,ite_false] at hv
  by_cases hz : Exec.mu s=0
  · simp only [hz,ite_true] at hv
    cases hv
  · simp only [hz,ite_false] at hv
    by_cases hsmall : Exec.mu s≤D2.smallCutoff initial compositionM0
    · simp only [hsmall,ite_true] at hv
      cases hv
    · simp only [hsmall,ite_false] at hv
      exact ⟨Nat.lt_of_not_ge hsmall,Costed.Decision.split.inj hv⟩

theorem statePotential_charge09 {n : Nat} (initial : Nat) (s : Exec.State n)
    (children : List (Exec.State n)) (P z d : ℝ) (hP : 0≤P) (hz : 0≤z)
    (hd : d≤P*z)
    (hw : z+(children.map (fun t => Recurrence.weight constantC09 (Exec.mu t))).sum≤
      Recurrence.weight constantC09 (Exec.mu s)) :
    d+P*(children.map (statePotential09 initial)).sum≤P*statePotential09 initial s := by
  have ha := Recurrence.scaled_charge children (fun t => Recurrence.weight constantC09 (Exec.mu t))
    (leafFactor09 initial) z z (Recurrence.weight constantC09 (Exec.mu s))
    (leafFactor09_one initial) hz (le_refl z) hw
  have hh := mul_le_mul_of_nonneg_left ha hP
  change d+P*(children.map (fun t => leafFactor09 initial*Recurrence.weight constantC09 (Exec.mu t))).sum≤
    P*(leafFactor09 initial*Recurrence.weight constantC09 (Exec.mu s))
  linarith

theorem nodeC_concrete_budget09 {n : Nat} (g : Exec.EGraph n) (initial : Nat)
    (hi : initial≤n) (he : g.edges.length≤n*n) (s : Exec.State n)
    (hI : Exec.Admissible g initial s) :
    match (nodeC g initial s).1 with
    | .done _ => (((nodeC g initial s).2+1 : Nat) : ℝ)≤
        (nodePolynomial09 n : ℝ)*statePotential09 initial s
    | .split children => (((nodeC g initial s).2+2*children.length+2 : Nat) : ℝ)+
        (nodePolynomial09 n : ℝ)*(children.map (statePotential09 initial)).sum≤
          (nodePolynomial09 n : ℝ)*statePotential09 initial s := by
  cases hnode : (nodeC g initial s).1 with
  | done answer =>
    have hb := nodeC_done_bound09 g s initial answer hi he hI hnode
    have hd : (((nodeC g initial s).2+1 : Nat) : ℝ)≤(nodePolynomial09 n : ℝ)*leafFactor09 initial := by
      unfold leafFactor09
      exact_mod_cast hb
    have hw : 1≤Recurrence.weight constantC09 (Exec.mu s) := by
      apply Real.one_le_rpow (by norm_num : (1 : ℝ)≤2)
      exact mul_nonneg (by linarith [constantC09_bounds.1]) (Recurrence.cubeRoot_nonneg _ (by positivity))
    have hnonneg : (0 : ℝ)≤(nodePolynomial09 n : ℝ)*leafFactor09 initial :=
      mul_nonneg (Nat.cast_nonneg (nodePolynomial09 n)) (by linarith [leafFactor09_one initial])
    have hmul := mul_le_mul_of_nonneg_left hw hnonneg
    simp only [mul_one] at hmul
    exact hd.trans (by simpa only [statePotential09,mul_assoc] using hmul)
  | split children =>
    obtain ⟨ha,hchildren⟩ := nodeC_split_active09 g initial s hI children hnode
    have hm : 0<Exec.mu s := Nat.lt_of_le_of_lt (Nat.zero_le _) ha
    cases hfirst : findB1 g s (D2.D (Exec.mu s)) with
    | some v =>
      have hd := nodeC_b1_bound09 g s initial children v hi he hI ha hfirst hnode
      have hc : children=(Exec.b1Children g s v).map Prod.snd := by
        simpa only [branches,hfirst] using hchildren
      have hw := Recurrence.b1_concrete_survivor_budget g s v constantC09
        (by linarith [constantC09_bounds.1]) hm (findB1_some g s _ v hfirst)
      have hw' : 1+(children.map (fun t => Recurrence.weight constantC09 (Exec.mu t))).sum≤
          Recurrence.weight constantC09 (Exec.mu s) := by
        simpa only [hc,List.map_map,Function.comp_def] using hw
      exact statePotential_charge09 initial s children (nodePolynomial09 n) 1 _
        (by positivity) (by norm_num) (by simpa only [mul_one] using Nat.cast_le (α := ℝ).mpr hd) hw'
    | none =>
      cases hsecond : Exec.findB2 g s (D2.E initial (Exec.mu s)) with
      | some v =>
        have hd := nodeC_b2_bound09 g s initial children v hi he hI ha hfirst hsecond hnode
        have hc : children=Exec.b2Children g s v := by
          simpa only [branches,hfirst,hsecond] using hchildren
        have hv := Exec.findB2_some g s _ v hsecond
        have hw := Recurrence.b2_concrete_survivor_budget g s initial v constantC09
          constantC09_bounds.1 hm hI.measure hv.1 hv.2
        have hw' : 1+(children.map (fun t => Recurrence.weight constantC09 (Exec.mu t))).sum≤
            Recurrence.weight constantC09 (Exec.mu s) := by simpa only [hc] using hw
        exact statePotential_charge09 initial s children (nodePolynomial09 n) 1 _
          (by positivity) (by norm_num) (by simpa only [mul_one] using Nat.cast_le (α := ℝ).mpr hd) hw'
      | none =>
        have hd := nodeC_final_bound09 g s initial children hi he hI ha hfirst hsecond hnode
        have hc : children=candidates g s (fullFamily g s (1+certifiedModuli (Exec.mu s)) (by omega)) := by
          simpa only [branches,hfirst,hsecond] using hchildren
        have hw := Recurrence.final_concrete_survivor_budget g s (1+certifiedModuli (Exec.mu s))
          (by omega) hm (certified_modulus_upper09 _ hm) constantC09 constantC09_bounds.2
        have hw' : (2 : ℝ)^(exponent09*Recurrence.cubeRoot (Exec.mu s))+
            (children.map (fun t => Recurrence.weight constantC09 (Exec.mu t))).sum≤
              Recurrence.weight constantC09 (Exec.mu s) := by simpa only [hc,exponent09] using hw
        exact statePotential_charge09 initial s children (nodePolynomial09 n)
          ((2 : ℝ)^(exponent09*Recurrence.cubeRoot (Exec.mu s))) _
          (by positivity) (by positivity) hd hw'

theorem executeC_concrete_bound09 {n : Nat} (g : Exec.EGraph n) (initial fuel : Nat)
    (hi : initial≤n) (he : g.edges.length≤n*n) (s : Exec.State n)
    (hI : Exec.Admissible g initial s) :
    ((Costed.executeC (nodeC g initial) fuel s).2 : ℝ)≤
      (nodePolynomial09 n : ℝ)*statePotential09 initial s := by
  apply Costed.executeC_invariant_potential (nodeC g initial) (Exec.Admissible g initial)
    (statePotential09 initial) (nodePolynomial09 n) _ _ _ _ fuel s hI
  · exact_mod_cast nodePolynomial09_positive n
  · intro t ht
    exact statePotential09_one initial t
  · exact fun t ht children hc => nodeC_children_closed g initial t ht children hc
  · intro t ht
    have hb := nodeC_concrete_budget09 g initial hi he t ht
    cases hcase : (nodeC g initial t).1 with
    | done answer => simpa only [hcase,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one] using hb
    | split children => simpa only [hcase,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one] using hb

def outerPolynomial09 (n : Nat) : Nat :=
  Exec.totalPolynomial n+muBudget09 n+nodePolynomial09 n+n*(10*n+17)+20

theorem articleSolveC_counter_bound09 {n : Nat} (g : Exec.EGraph n) (s : Exec.State n)
    (hs : s.length≤3*n) (hn : s.Nodup) (he : g.edges.length≤n*n) :
    ((articleSolveC g s).2 : ℝ)≤(outerPolynomial09 n : ℝ)*
      leafFactor09 (articleInitialMeasure g s)*Recurrence.weight constantC09 (articleInitialMeasure g s) := by
  have hnorm := Exec.normalizeC_bound g s hs he
  simp only [articleSolveC]
  cases hnormal : (Exec.normalizeC g s).1 with
  | none =>
    simp only [articleInitialMeasure,hnormal]
    have hfactor : 1≤leafFactor09 0*Recurrence.weight constantC09 0 :=
      one_le_mul_of_one_le_of_one_le (leafFactor09_one 0) (by simpa only [Nat.cast_zero] using weight_one09 0)
    have hpoly : (Exec.totalPolynomial n : ℝ)+1≤(outerPolynomial09 n : ℝ) := by
      exact_mod_cast (show Exec.totalPolynomial n+1≤outerPolynomial09 n by unfold outerPolynomial09; omega)
    have hnorm' := Nat.cast_le (α := ℝ).mpr hnorm
    push_cast
    have hp : 0≤(outerPolynomial09 n : ℝ) := by positivity
    nlinarith
  | some t =>
    have ht := Exec.normalization_admissible g s t hs hn hnormal
    have hi := D2.mu_le_vertices t
    have hexec := executeC_concrete_bound09 g (Exec.mu t) (Exec.mu t+1) hi he t ht
    have hmu := muC_uniform09 t ht.size
    have hfactor := statePotential09_one (Exec.mu t) t
    simp only [(Exec.muC_spec _).1]
    simp only [articleInitialMeasure,hnormal]
    simp only [statePotential09] at *
    let F := leafFactor09 (Exec.mu t)*Recurrence.weight constantC09 (Exec.mu t)
    rw [mul_assoc]
    change ((Exec.normalizeC g s).2+(Exec.muC t).2+(Costed.executeC (nodeC g (Exec.mu t)) (Exec.mu t+1) t).2+3 : Nat)≤
      (outerPolynomial09 n : ℝ)*F
    have hpre : (Exec.normalizeC g s).2+(Exec.muC t).2+3≤Exec.totalPolynomial n+muBudget09 n+3 := by omega
    have hpre' := Nat.cast_le (α := ℝ).mpr hpre
    have hscale := mul_le_mul_of_nonneg_left hfactor (show (0 : ℝ)≤((Exec.totalPolynomial n+muBudget09 n+3 : Nat) : ℝ) by positivity)
    have houter : Exec.totalPolynomial n+muBudget09 n+3+nodePolynomial09 n≤outerPolynomial09 n := by unfold outerPolynomial09; omega
    have hmul := mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ).mpr houter) (show (0 : ℝ)≤F by dsimp [F]; linarith)
    change ((Costed.executeC (nodeC g (Exec.mu t)) (Exec.mu t+1) t).2 : ℝ)≤(nodePolynomial09 n : ℝ)*F at hexec
    change (((Exec.totalPolynomial n+muBudget09 n+3 : Nat) : ℝ))*1≤
      (((Exec.totalPolynomial n+muBudget09 n+3 : Nat) : ℝ))*F at hscale
    push_cast at hpre' hmul hscale ⊢
    linarith

theorem articleMaterializedC_counter_bound09 {n : Nat} (g : Exec.EGraph n) (s : Exec.State n)
    (hs : s.length≤3*n) (hn : s.Nodup) (he : g.edges.length≤n*n) :
    ((articleMaterializedC g s).2 : ℝ)≤(2*outerPolynomial09 n : ℝ)*
      leafFactor09 (articleInitialMeasure g s)*Recurrence.weight constantC09 (articleInitialMeasure g s) := by
  have hb := articleSolveC_counter_bound09 g s hs hn he
  have hm := articleMaterializedC_bound g s hs hn
  have hfactor : 1≤leafFactor09 (articleInitialMeasure g s)*Recurrence.weight constantC09 (articleInitialMeasure g s) := by
    have hw : 1≤Recurrence.weight constantC09 (articleInitialMeasure g s) := by
      apply Real.one_le_rpow (by norm_num : (1 : ℝ)≤2)
      exact mul_nonneg (by linarith [constantC09_bounds.1]) (Recurrence.cubeRoot_nonneg _ (by positivity))
    exact one_le_mul_of_one_le_of_one_le (leafFactor09_one _) hw
  have hpoly : (n*(10*n+17)+5 : Nat)≤outerPolynomial09 n := by unfold outerPolynomial09; omega
  have hm' := Nat.cast_le (α := ℝ).mpr hm
  have hp' := Nat.cast_le (α := ℝ).mpr hpoly
  push_cast at *
  nlinarith

theorem articleMaterializedC_subexponential09 :
    ∃ B : ℝ, 0<B ∧ ∀ {n : Nat} (g : Exec.EGraph n) (s : Exec.State n),
      s.length≤3*n → s.Nodup → g.edges.length≤n*n →
      ((articleMaterializedC g s).2 : ℝ)≤(2*outerPolynomial09 n : ℝ)*B*
        Recurrence.weight (constantC09+2) (articleInitialMeasure g s) := by
  obtain ⟨B,hB,habsorb⟩ := Recurrence.small_cases_absorbed compositionM0 constantC09
  refine ⟨B,hB,?_⟩
  intro n g s hs hn he
  have hb := articleMaterializedC_counter_bound09 g s hs hn he
  have ha := habsorb (articleInitialMeasure g s)
  have hm := mul_le_mul_of_nonneg_left ha (show (0 : ℝ)≤(2*outerPolynomial09 n : ℝ) by positivity)
  exact hb.trans (by simpa only [leafFactor09,mul_assoc] using hm)

end
end Sampling
end SmallDiameterColoring
