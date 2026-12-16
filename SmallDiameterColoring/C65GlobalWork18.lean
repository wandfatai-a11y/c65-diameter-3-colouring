import SmallDiameterColoring.C65SolverCorrectness18
import SmallDiameterColoring.C65ConcreteBudget18
import SmallDiameterColoring.C65StateAccounting18

namespace SmallDiameterColoring.D3C65.Solver18
open Exec D3 Parameters18 Preliminary18 Controller18 Analysis18
open SmallDiameterColoring.D3C65.Analysis
noncomputable section

-- This counter counts explicit search events. It does not charge an arbitrary
-- source routine as a justified unit-time machine instruction.
def directEvents18 (p : Problem18) : Nat :=
  if largeCheck18 p.measure then
    match Preliminary18.select18 p.graph p.state with
    | some _ => 32
    | none => match ordinaryForest18 p.graph p.state with
      | none => 1
      | some trees => 1+3*forestVisits18 trees
  else 1+3^p.measure

-- The complete recursive expansion is a conservative envelope of the
-- short-circuiting search. Rejected macro attempts are inside directEvents18.
def eventWork18 : Nat → Problem18 → Nat
  | 0,p => 1+3^p.measure
  | k+1,p => if reject p.state then 1 else
      match expansion18 p with
      | none => 1+3^p.measure
      | some bs => directEvents18 p+((bs.map fun b => eventWork18 k b.child)).sum

theorem potential_one18 (m : Nat) : 1≤weight globalExponent18 m := by
  unfold weight
  exact Real.one_le_rpow (by norm_num) (mul_nonneg (by norm_num [globalExponent18]) (psi_nonneg _))

theorem phase_to_global_weight18 (m : Nat) :
    (2:ℝ)^(phaseExponent18*psi m)≤weight globalExponent18 m := by
  unfold weight
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ)≤2)
  exact mul_le_mul_of_nonneg_right (by norm_num [phaseExponent18,globalExponent18]) (psi_nonneg _)

theorem base_event_bound18 (M m : Nat) (base : ∀t,M≤t → largeCheck18 t=true)
    (small : largeCheck18 m=false) : 1+3^m≤64+3^M := by
  have bound : m≤M := by
    by_contra h
    have large := base m (by omega)
    simp [small] at large
  have powered := Nat.pow_le_pow_right (show 0<3 by decide) bound
  omega

theorem direct_events_weight18 (M : Nat) (base : ∀t,M≤t → largeCheck18 t=true)
    (p : Problem18) (hp : Admissible18 p) :
    (directEvents18 p:ℝ)≤((64+3^M:Nat):ℝ)*weight globalExponent18 p.measure := by
  have parent := potential_one18 p.measure
  have coefficient : (64:ℝ)≤((64+3^M:Nat):ℝ) := by norm_num
  unfold directEvents18
  split
  · rename_i large
    cases choice : Preliminary18.select18 p.graph p.state with
    | some r =>
      simp only [Nat.cast_ofNat]
      nlinarith
    | none =>
      cases forest : ordinaryForest18 p.graph p.state with
      | none => simp only [Nat.cast_one]; nlinarith
      | some trees =>
        have quiet := (select_none_iff18 p.graph p.state).mp choice
        obtain ⟨actual,computed,count,mass,cover,drop⟩ := ordinary_macro_budget18
          p.graph p.state hp.2.1 hp.2.2 hp.1 large quiet
        have eq : actual=trees := Option.some.inj (computed.symm.trans forest)
        rw [eq] at count
        have bound := count.trans (phase_to_global_weight18 p.measure)
        simp only [Nat.cast_add,Nat.cast_one,Nat.cast_mul,Nat.cast_ofNat]
        nlinarith
  · rename_i notLarge
    have small : largeCheck18 p.measure=false := Bool.eq_false_iff.mpr notLarge
    have bound := base_event_bound18 M p.measure base small
    have cast : ((1+3^p.measure:Nat):ℝ)≤((64+3^M:Nat):ℝ) := by exact_mod_cast bound
    have coeffNonneg : (0:ℝ)≤((64+3^M:Nat):ℝ) := Nat.cast_nonneg _
    exact cast.trans (by nlinarith)

theorem event_bound_of_conservation18
    (conserve : ∀p,Admissible18 p → ∀bs, expansion18 p=some bs →
      (bs.map fun b => weight globalExponent18 b.child.measure).sum≤weight globalExponent18 p.measure) :
    ∃K : ℝ, 0<K ∧ ∀fuel p, Admissible18 p → p.measure<fuel →
      (eventWork18 fuel p:ℝ)≤K*((p.measure:ℝ)+1)*weight globalExponent18 p.measure := by
  obtain ⟨M,base⟩ := absolute_base18
  let K : ℝ := (64+3^M:Nat)
  have kp : 0<K := by dsimp [K]; positivity
  refine ⟨K,kp,?_⟩
  intro fuel
  induction fuel with
  | zero => intro p hp enough; omega
  | succ k ih =>
    intro p hp enough
    have notReject := hp.2.2
    simp only [eventWork18,notReject,Bool.false_eq_true,↓reduceIte]
    cases computed : expansion18 p with
    | none =>
      have small : largeCheck18 p.measure=false := by
        by_contra h
        have large : largeCheck18 p.measure=true := by cases e : largeCheck18 p.measure <;> simp_all
        obtain ⟨bs,contradiction⟩ := large_expands18 p hp large
        simp [computed] at contradiction
      have baseBound := base_event_bound18 M p.measure base small
      have cast : ((1+3^p.measure:Nat):ℝ)≤K := by dsimp [K]; exact_mod_cast baseBound
      have factor : 1≤((p.measure:ℝ)+1)*weight globalExponent18 p.measure :=
        one_le_mul_of_one_le_of_one_le
          (by have nm : (0:ℝ)≤p.measure := Nat.cast_nonneg _; linarith) (potential_one18 p.measure)
      simp only [computed]
      exact cast.trans (by nlinarith [kp])
    | some bs =>
      have cert := expansion_certified18 p hp bs computed
      have direct := direct_events_weight18 M base p hp
      change (directEvents18 p:ℝ)≤K*weight globalExponent18 p.measure at direct
      have point : ∀b∈bs,(eventWork18 k b.child:ℝ)≤K*(p.measure:ℝ)*weight globalExponent18 b.child.measure := by
        intro b hb
        have smaller := cert.descent b hb
        have enoughChild : b.child.measure<k := by omega
        have bound := ih b.child (cert.admissible b hb) enoughChild
        have cast : (b.child.measure:ℝ)+1≤p.measure := by exact_mod_cast smaller
        exact bound.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left cast kp.le)
          (weight_pos globalExponent18 _).le)
      have summed := List.sum_le_sum (l:=bs) point
      have scale : (bs.map fun b => K*(p.measure:ℝ)*weight globalExponent18 b.child.measure).sum=
          K*(p.measure:ℝ)*(bs.map fun b => weight globalExponent18 b.child.measure).sum := by
        clear computed cert point summed
        induction bs with
        | nil => simp
        | cons b bs ih => simp only [List.map_cons,List.sum_cons,ih,mul_add]
      rw [scale] at summed
      have paid := mul_le_mul_of_nonneg_left (conserve p hp bs computed)
        (mul_nonneg kp.le (Nat.cast_nonneg p.measure))
      simp only [computed,Nat.cast_add,Nat.cast_list_sum,List.map_map,Function.comp_def]
      nlinarith

end
end SmallDiameterColoring.D3C65.Solver18
