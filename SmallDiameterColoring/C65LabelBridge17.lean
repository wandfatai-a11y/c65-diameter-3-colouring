import SmallDiameterColoring.C65EndpointLoads17
import SmallDiameterColoring.C65Weighted17
import SmallDiameterColoring.SamplingLabels

namespace SmallDiameterColoring.D3C65
open Sampling Exec D3 C65.Geometry17

def eligibleVertices17 {n : Nat} (J : EGraph n) (s : State n) (r : Route n) : List (Fin n) :=
  (neighborsU J s r.a).erase r.v

def eligibleResidues17 {n : Nat} (J : EGraph n) (s : State n) (r : Route n)
    (p : Nat) (hp : 0<p) : List (Fin p) :=
  (eligibleVertices17 J s r).map (rawLabel s p hp)

theorem eligible_vertices_nodup17 {n : Nat} (J : EGraph n) (s : State n) (r : Route n) :
    (eligibleVertices17 J s r).Nodup :=
  ((finRange_nodup n).filter _).erase r.v

theorem eligible_vertices_member17 {n : Nat} (J : EGraph n) (s : State n) (r : Route n) (z : Fin n) :
    z∈eligibleVertices17 J s r ↔ EligibleLabel J s r z := by
  have nd : (neighborsU J s r.a).Nodup := (finRange_nodup n).filter _
  simp only [eligibleVertices17,nd.mem_erase_iff,mem_neighborsU,EligibleLabel]
  tauto

theorem eligible_residues_length17 {n : Nat} (J : EGraph n) (s : State n) (r : Route n)
    (valid : C65.Geometry17.Valid J s r) (p : Nat) (hp : 0<p) :
    (eligibleResidues17 J s r p hp).length=degreeU J s r.a-1 := by
  have member : r.v∈neighborsU J s r.a :=
    (mem_neighborsU J s r.a r.v).mpr ⟨J.symm valid.2.2.2.2.1,valid.1⟩
  simp only [eligibleResidues17,List.length_map,eligibleVertices17,
    List.length_erase_of_mem member,neighborsU_length]

theorem eligible_residues_nodup17 {n : Nat} (J : EGraph n) (s : State n) (r : Route n)
    (p : Nat) (hp : 0<p) (bound : mu s≤p) :
    (eligibleResidues17 J s r p hp).Nodup := by
  apply List.Nodup.map_on _ (eligible_vertices_nodup17 J s r)
  intro x hx y hy same
  exact rawLabel_injective_ternary s p hp bound x y
    ((eligible_vertices_member17 J s r x).mp hx).2.1
    ((eligible_vertices_member17 J s r y).mp hy).2.1 same

theorem ternary_residue_nodup17 {n : Nat} (s : State n) (p : Nat) (hp : 0<p) (bound : mu s≤p) :
    ((ternaryVertices s).map (rawLabel s p hp)).Nodup := by
  apply List.Nodup.map_on _ (show (ternaryVertices s).Nodup from (finRange_nodup n).filter _)
  intro x hx y hy same
  have tx : Ternary s x := of_decide_eq_true (List.mem_filter.mp hx).2
  have ty : Ternary s y := of_decide_eq_true (List.mem_filter.mp hy).2
  exact rawLabel_injective_ternary s p hp bound x y tx ty same

theorem bijective_physical_sample_size17 {n p : Nat} (s : State n) (hp : PrimeModulus p)
    (bound : mu s≤p) (seed : Seed p) (hseed : seed∈bijectiveSeeds p) (j : Nat) (hj : j≤p) :
    (sample s p (by have:=hp.1; omega) (ternaryVertices s) seed j).length≤j := by
  have h := bijective_sample_size17 hp ((ternaryVertices s).map (rawLabel s p (by have:=hp.1; omega)))
    (ternary_residue_nodup17 s p (by have:=hp.1; omega) bound) seed hseed j hj
  simpa only [sampleLabels17,sample,←List.countP_eq_length_filter,List.countP_map,Function.comp_def] using h

theorem selected_paths_marked_mass_bounds17 {n p : Nat} (J : EGraph n) (s : State n)
    (hp : PrimeModulus p) (bound : mu s≤p) (j : Nat) (hj : j≤p)
    (sparse : ∀r∈selectedPaths J s,j*(degreeU J s r.a-1)≤p) :
    let paths := (selectedPaths J s).toFinset
    (paths.card:ℚ)*((j:ℚ)/(4*(p:ℚ)))≤
      ((bijectiveSeeds p).map (markedInverseMass17 p (by have:=hp.1; omega) paths
        (fun r => degreeU J s r.a) (fun r => eligibleResidues17 J s r p (by have:=hp.1; omega)) j)).sum/
        (p*(p-1):Nat) ∧
    ((bijectiveSeeds p).map (markedInverseMass17 p (by have:=hp.1; omega) paths
        (fun r => degreeU J s r.a) (fun r => eligibleResidues17 J s r p (by have:=hp.1; omega)) j)).sum/
        (p*(p-1):Nat)≤(paths.card:ℚ)*((j:ℚ)/p) := by
  apply marked_inverse_mass_bounds17 hp _ _ _ j hj
  · intro r hr
    exact valid_first_degree_two J s r (selected_valid J s r (List.mem_toFinset.mp hr))
  · intro r hr
    exact eligible_residues_nodup17 J s r p (by have:=hp.1; omega) bound
  · intro r hr
    exact eligible_residues_length17 J s r (selected_valid J s r (List.mem_toFinset.mp hr)) p (by have:=hp.1; omega)
  · intro r hr
    rw [eligible_residues_length17 J s r (selected_valid J s r (List.mem_toFinset.mp hr)) p (by have:=hp.1; omega)]
    exact sparse r (List.mem_toFinset.mp hr)

end SmallDiameterColoring.D3C65
