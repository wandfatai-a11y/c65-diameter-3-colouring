import SmallDiameterColoring.C65Geometry17
import SmallDiameterColoring.D3B4Deduction12
import Mathlib.Algebra.Order.BigOperators.Group.Finset

namespace SmallDiameterColoring.C65.Geometry17
open Exec D3
open scoped BigOperators

def routeWeight {n : Nat} (J : EGraph n) (s : State n) (r : Route n) : ℚ :=
  (degreeU J s r.a : ℚ)⁻¹

def EligibleLabel {n : Nat} (J : EGraph n) (s : State n) (r : Route n) (z : Fin n) : Prop :=
  z≠r.v ∧ Ternary s z ∧ J.graph.Adj r.a z

instance {n : Nat} (J : EGraph n) (s : State n) (r : Route n) (z : Fin n) :
    Decidable (EligibleLabel J s r z) := by unfold EligibleLabel; infer_instance

def sourcePaths {n : Nat} (J : EGraph n) (s : State n) (v z : Fin n) : Finset (Route n) :=
  (selectedPaths J s).toFinset.filter fun r => r.v=v ∧ EligibleLabel J s r z

def destinationPaths {n : Nat} (J : EGraph n) (s : State n) (w z : Fin n) : Finset (Route n) :=
  (selectedPaths J s).toFinset.filter fun r => r.w=w ∧ EligibleLabel J s r z

theorem selected_weight_nonneg {n : Nat} (J : EGraph n) (s : State n) (r : Route n) :
    0≤routeWeight J s r := by unfold routeWeight; positivity

theorem source_fixed_b_card {n : Nat} (J : EGraph n) (s : State n)
    (paths : Finset (Route n)) (subset : ∀r∈paths,r∈selectedPaths J s)
    (v b : Fin n) (source : ∀r∈paths,r.v=v) (middle : ∀r∈paths,r.b=b) :
    paths.card≤degreeU J s b := by
  have cap := Finset.card_le_card_of_injOn (fun r : Route n => r.w)
    (t := (neighborsU J s b).toFinset) (s := paths) (by
      intro r hr
      have valid := selected_valid J s r (subset r hr)
      have hbw := valid.2.2.2.2.2.2.1
      rw [middle r hr] at hbw
      exact List.mem_toFinset.mpr ((mem_neighborsU J s b r.w).mpr ⟨hbw,valid.2.2.2.1⟩)) (by
      intro r hr q hq hw
      exact selected_endpoint_injective J s r q (subset r hr) (subset q hq)
        ((source r hr).trans (source q hq).symm) hw)
  exact cap.trans (by simpa only [neighborsU_length] using List.toFinset_card_le (neighborsU J s b))

theorem destination_fixed_a_card {n : Nat} (J : EGraph n) (s : State n)
    (paths : Finset (Route n)) (subset : ∀r∈paths,r∈selectedPaths J s)
    (w a : Fin n) (target : ∀r∈paths,r.w=w) (middle : ∀r∈paths,r.a=a) :
    paths.card≤degreeU J s a := by
  have cap := Finset.card_le_card_of_injOn (fun r : Route n => r.v)
    (t := (neighborsU J s a).toFinset) (s := paths) (by
      intro r hr
      have valid := selected_valid J s r (subset r hr)
      have hva := J.symm valid.2.2.2.2.1
      rw [middle r hr] at hva
      exact List.mem_toFinset.mpr ((mem_neighborsU J s a r.v).mpr ⟨hva,valid.1⟩)) (by
      intro r hr q hq hv
      exact selected_endpoint_injective J s r q (subset r hr) (subset q hq)
        hv ((target r hr).trans (target q hq).symm))
  exact cap.trans (by simpa only [neighborsU_length] using List.toFinset_card_le (neighborsU J s a))

theorem finite_inverse_mass_bound {I : Type} (paths : Finset I) (weight : I → ℚ)
    (d : Nat) (hd : 0<d) (cap : paths.card≤d)
    (weights : ∀r∈paths,weight r≤(d:ℚ)⁻¹) : ∑r∈paths,weight r≤1 := by
  have first := Finset.sum_le_sum weights
  have card : (paths.card:ℚ)≤(d:ℚ) := by exact_mod_cast cap
  have pos : (0:ℚ)<d := by exact_mod_cast hd
  calc
    ∑r∈paths,weight r≤(paths.card:ℚ)*(d:ℚ)⁻¹ := by simpa using first
    _≤(d:ℚ)*(d:ℚ)⁻¹ := mul_le_mul_of_nonneg_right card (by positivity)
    _=1 := mul_inv_cancel₀ (ne_of_gt pos)

theorem source_fiber_mass_le_one {n : Nat} (J : EGraph n) (s : State n)
    (paths : Finset (Route n)) (subset : ∀r∈paths,r∈selectedPaths J s)
    (v b : Fin n) (source : ∀r∈paths,r.v=v) (middle : ∀r∈paths,r.b=b) :
    ∑r∈paths,routeWeight J s r≤1 := by
  by_cases empty : paths=∅
  · simp [empty]
  obtain ⟨r,hr⟩ := Finset.nonempty_iff_ne_empty.mpr empty
  have valid := selected_valid J s r (subset r hr)
  have pos : 0<degreeU J s b := by
    have degree := valid_second_degree_two J s r valid
    rw [middle r hr] at degree
    omega
  apply finite_inverse_mass_bound paths (routeWeight J s) (degreeU J s b) pos
    (source_fixed_b_card J s paths subset v b source middle)
  intro r hr
  have oriented := selected_orientation J s r (subset r hr)
  rw [middle r hr] at oriented
  have rational : (degreeU J s b:ℚ)≤degreeU J s r.a := by exact_mod_cast oriented
  have bpos : (0:ℚ)<degreeU J s b := by exact_mod_cast pos
  simpa only [routeWeight,one_div] using one_div_le_one_div_of_le bpos rational

theorem destination_fiber_mass_le_one {n : Nat} (J : EGraph n) (s : State n)
    (paths : Finset (Route n)) (subset : ∀r∈paths,r∈selectedPaths J s)
    (w a : Fin n) (target : ∀r∈paths,r.w=w) (middle : ∀r∈paths,r.a=a) :
    ∑r∈paths,routeWeight J s r≤1 := by
  by_cases empty : paths=∅
  · simp [empty]
  obtain ⟨r,hr⟩ := Finset.nonempty_iff_ne_empty.mpr empty
  have valid := selected_valid J s r (subset r hr)
  have pos : 0<degreeU J s a := by
    have degree := valid_first_degree_two J s r valid
    rw [middle r hr] at degree
    omega
  apply finite_inverse_mass_bound paths (routeWeight J s) (degreeU J s a) pos
    (destination_fixed_a_card J s paths subset w a target middle)
  intro r hr
  simp only [routeWeight,middle r hr,le_refl]

theorem fixed_endpoints_card_le_one {n : Nat} (J : EGraph n) (s : State n)
    (paths : Finset (Route n)) (subset : ∀r∈paths,r∈selectedPaths J s)
    (v w : Fin n) (source : ∀r∈paths,r.v=v) (target : ∀r∈paths,r.w=w) :
    paths.card≤1 := by
  apply Finset.card_le_one.mpr
  intro r hr q hq
  exact selected_endpoint_injective J s r q (subset r hr) (subset q hq)
    ((source r hr).trans (source q hq).symm) ((target r hr).trans (target q hq).symm)

theorem selected_weight_le_one {n : Nat} (J : EGraph n) (s : State n) (r : Route n)
    (hr : r∈selectedPaths J s) : routeWeight J s r≤1 := by
  have degree := valid_first_degree_two J s r (selected_valid J s r hr)
  have bound : (1:ℚ)≤degreeU J s r.a := by exact_mod_cast (by omega : 1≤degreeU J s r.a)
  simpa only [routeWeight,one_div,inv_one] using
    one_div_le_one_div_of_le (by norm_num : (0:ℚ)<1) bound

theorem fixed_endpoints_mass_le_one {n : Nat} (J : EGraph n) (s : State n)
    (paths : Finset (Route n)) (subset : ∀r∈paths,r∈selectedPaths J s)
    (v w : Fin n) (source : ∀r∈paths,r.v=v) (target : ∀r∈paths,r.w=w) :
    ∑r∈paths,routeWeight J s r≤1 := by
  apply finite_inverse_mass_bound paths (routeWeight J s) 1 (by decide)
    (fixed_endpoints_card_le_one J s paths subset v w source target)
  intro r hr
  simpa only [Nat.cast_one,inv_one] using selected_weight_le_one J s r (subset r hr)

def b4Vertices {n : Nat} (J : EGraph n) (s : State n) (v z : Fin n) : List (Fin n) :=
  (List.finRange n).filter fun b => decide (B4Destination J s v z b)

theorem b4Vertices_mem {n : Nat} (J : EGraph n) (s : State n) (v z b : Fin n) :
    b∈b4Vertices J s v z ↔ B4Destination J s v z b := by
  simp [b4Vertices,List.mem_ofFn]

theorem b4Vertices_length {n : Nat} (J : EGraph n) (s : State n) (v z : Fin n) :
    (b4Vertices J s v z).length=b4Count J s v z := List.countP_eq_length_filter.symm

theorem source_eligible_mass_bound {n : Nat} (J : EGraph n) (s : State n) (v z : Fin n) :
    ∑r∈sourcePaths J s v z,routeWeight J s r≤(b4Count J s v z:ℚ) := by
  let paths := sourcePaths J s v z
  let targets := (b4Vertices J s v z).toFinset
  have subset : ∀r∈paths,r∈selectedPaths J s := by
    intro r hr; exact List.mem_toFinset.mp (Finset.mem_filter.mp hr).1
  have source : ∀r∈paths,r.v=v := by
    intro r hr; exact (Finset.mem_filter.mp hr).2.1
  have maps : ∀r∈paths,r.b∈targets := by
    intro r hr
    have selected := selected_valid J s r (subset r hr)
    have eligible := (Finset.mem_filter.mp hr).2.2
    apply List.mem_toFinset.mpr
    apply (b4Vertices_mem J s v z r.b).mpr
    refine ⟨selected.2.2.1,r.a,?_,J.symm eligible.2.2,selected.2.2.2.2.2.1⟩
    simpa only [source r hr] using selected.2.2.2.2.1
  have fibers : ∀b∈targets,∑r∈paths.filter (fun r => r.b=b),routeWeight J s r≤1 := by
    intro b hb
    apply source_fiber_mass_le_one J s _
      (by intro r hr; exact subset r (Finset.mem_filter.mp hr).1) v b
      (by intro r hr; exact source r (Finset.mem_filter.mp hr).1)
      (by intro r hr; exact (Finset.mem_filter.mp hr).2)
  have outer := Finset.sum_le_sum fibers
  rw [Finset.sum_fiberwise_of_maps_to maps] at outer
  have card : targets.card≤b4Count J s v z :=
    (List.toFinset_card_le _).trans (b4Vertices_length J s v z).le
  exact outer.trans (by simpa only [Finset.sum_const,nsmul_eq_mul,mul_one] using
    (show (targets.card:ℚ)≤(b4Count J s v z:ℚ) by exact_mod_cast card))

theorem destination_eligible_mass_bound {n : Nat} (J : EGraph n) (s : State n) (w z : Fin n) :
    ∑r∈destinationPaths J s w z,routeWeight J s r≤(degreeU J s z:ℚ) := by
  let paths := destinationPaths J s w z
  let centers := (neighborsU J s z).toFinset
  have subset : ∀r∈paths,r∈selectedPaths J s := by
    intro r hr; exact List.mem_toFinset.mp (Finset.mem_filter.mp hr).1
  have target : ∀r∈paths,r.w=w := by
    intro r hr; exact (Finset.mem_filter.mp hr).2.1
  have maps : ∀r∈paths,r.a∈centers := by
    intro r hr
    have selected := selected_valid J s r (subset r hr)
    have eligible := (Finset.mem_filter.mp hr).2.2
    exact List.mem_toFinset.mpr ((mem_neighborsU J s z r.a).mpr ⟨J.symm eligible.2.2,selected.2.1⟩)
  have fibers : ∀a∈centers,∑r∈paths.filter (fun r => r.a=a),routeWeight J s r≤1 := by
    intro a ha
    apply destination_fiber_mass_le_one J s _
      (by intro r hr; exact subset r (Finset.mem_filter.mp hr).1) w a
      (by intro r hr; exact target r (Finset.mem_filter.mp hr).1)
      (by intro r hr; exact (Finset.mem_filter.mp hr).2)
  have outer := Finset.sum_le_sum fibers
  rw [Finset.sum_fiberwise_of_maps_to maps] at outer
  have card : centers.card≤degreeU J s z :=
    (List.toFinset_card_le _).trans (neighborsU_length J s z).le
  exact outer.trans (by simpa only [Finset.sum_const,nsmul_eq_mul,mul_one] using
    (show (centers.card:ℚ)≤(degreeU J s z:ℚ) by exact_mod_cast card))

theorem source_quiet_mass_bound {n : Nat} (J : EGraph n) (s : State n) (E : Nat)
    (quiet : ∀v z,Ternary s v → Ternary s z → v≠z → b4Count J s v z<E)
    (v z : Fin n) : ∑r∈sourcePaths J s v z,routeWeight J s r≤(E:ℚ) := by
  by_cases hv : Ternary s v
  · by_cases hz : Ternary s z
    · by_cases hsame : v=z
      · have empty : sourcePaths J s v z=∅ := by
          apply Finset.eq_empty_iff_forall_not_mem.mpr
          intro r hr
          obtain ⟨_,source,eligible⟩ := Finset.mem_filter.mp hr
          exact eligible.1 (hsame.symm.trans source.symm)
        simp only [empty,Finset.sum_empty]; positivity
      · exact (source_eligible_mass_bound J s v z).trans (by exact_mod_cast (quiet v z hv hz hsame).le)
    · have empty : sourcePaths J s v z=∅ := by
        apply Finset.eq_empty_iff_forall_not_mem.mpr
        intro r hr
        exact hz (Finset.mem_filter.mp hr).2.2.2.1
      simp only [empty,Finset.sum_empty]; positivity
  · have empty : sourcePaths J s v z=∅ := by
      apply Finset.eq_empty_iff_forall_not_mem.mpr
      intro r hr
      obtain ⟨mem,source,_⟩ := Finset.mem_filter.mp hr
      have valid := selected_valid J s r (List.mem_toFinset.mp mem)
      exact hv (source ▸ valid.1)
    simp only [empty,Finset.sum_empty]; positivity

theorem destination_quiet_mass_bound {n : Nat} (J : EGraph n) (s : State n) (D : Nat)
    (quiet : ∀z,Ternary s z → degreeU J s z≤D) (w z : Fin n) :
    ∑r∈destinationPaths J s w z,routeWeight J s r≤(D:ℚ) := by
  by_cases hz : Ternary s z
  · exact (destination_eligible_mass_bound J s w z).trans (by exact_mod_cast quiet z hz)
  · have empty : destinationPaths J s w z=∅ := by
      apply Finset.eq_empty_iff_forall_not_mem.mpr
      intro r hr
      exact hz (Finset.mem_filter.mp hr).2.2.2.1
    simp only [empty,Finset.sum_empty]; positivity

def markerCoefficient {n : Nat} (J : EGraph n) (s : State n)
    (paths : Finset (Route n)) (z : Fin n) : ℚ :=
  ∑r∈paths,if EligibleLabel J s r z then routeWeight J s r else 0

theorem marker_coefficient_sum_bound {n : Nat} (J : EGraph n) (s : State n)
    (paths : Finset (Route n)) (subset : ∀r∈paths,r∈selectedPaths J s) :
    ∑z:Fin n,markerCoefficient J s paths z≤(paths.card:ℚ) := by
  have each : ∀r∈paths,(∑z:Fin n,if EligibleLabel J s r z then routeWeight J s r else 0)≤1 := by
    intro r hr
    let labels := (Finset.univ : Finset (Fin n)).filter (EligibleLabel J s r)
    have valid := selected_valid J s r (subset r hr)
    have labelSubset : labels⊆(neighborsU J s r.a).toFinset := by
      intro z hz
      have eligible := (Finset.mem_filter.mp hz).2
      exact List.mem_toFinset.mpr ((mem_neighborsU J s r.a z).mpr ⟨eligible.2.2,eligible.2.1⟩)
    have cap : labels.card≤degreeU J s r.a :=
      (Finset.card_le_card labelSubset).trans (by
        simpa only [neighborsU_length] using List.toFinset_card_le (neighborsU J s r.a))
    have pos : 0<degreeU J s r.a := lt_of_lt_of_le (by decide : 0<2)
      (valid_first_degree_two J s r valid)
    have mass := finite_inverse_mass_bound labels (fun _ => routeWeight J s r) _ pos cap
      (by intro z hz; exact le_rfl)
    simpa only [labels,Finset.sum_filter] using mass
  have bound := Finset.sum_le_sum each
  unfold markerCoefficient
  rw [Finset.sum_comm]
  simpa only [Finset.sum_const,nsmul_eq_mul,mul_one] using bound

theorem source_marker_coefficient {n : Nat} (J : EGraph n) (s : State n) (v z : Fin n) :
    markerCoefficient J s ((selectedPaths J s).toFinset.filter fun r => r.v=v) z=
      ∑r∈sourcePaths J s v z,routeWeight J s r := by
  simp only [markerCoefficient,sourcePaths,Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro r hr
  by_cases hs : r.v=v <;> by_cases he : EligibleLabel J s r z <;> simp [hs,he]

theorem destination_marker_coefficient {n : Nat} (J : EGraph n) (s : State n) (w z : Fin n) :
    markerCoefficient J s ((selectedPaths J s).toFinset.filter fun r => r.w=w) z=
      ∑r∈destinationPaths J s w z,routeWeight J s r := by
  simp only [markerCoefficient,destinationPaths,Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro r hr
  by_cases hs : r.w=w <;> by_cases he : EligibleLabel J s r z <;> simp [hs,he]

theorem source_coefficients_total {n : Nat} (J : EGraph n) (s : State n) (v : Fin n) :
    ∑z:Fin n,∑r∈sourcePaths J s v z,routeWeight J s r≤
      (((selectedPaths J s).toFinset.filter fun r => r.v=v).card:ℚ) := by
  simp_rw [←source_marker_coefficient]
  exact marker_coefficient_sum_bound J s _
    (by intro r hr; exact List.mem_toFinset.mp (Finset.mem_filter.mp hr).1)

theorem destination_coefficients_total {n : Nat} (J : EGraph n) (s : State n) (w : Fin n) :
    ∑z:Fin n,∑r∈destinationPaths J s w z,routeWeight J s r≤
      (((selectedPaths J s).toFinset.filter fun r => r.w=w).card:ℚ) := by
  simp_rw [←destination_marker_coefficient]
  exact marker_coefficient_sum_bound J s _
    (by intro r hr; exact List.mem_toFinset.mp (Finset.mem_filter.mp hr).1)

end SmallDiameterColoring.C65.Geometry17
