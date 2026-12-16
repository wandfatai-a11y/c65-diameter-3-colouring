import SmallDiameterColoring.C65EndpointLoads17
import SmallDiameterColoring.C65Persistence17

namespace SmallDiameterColoring.D3C65.Persistence
open Exec
open SmallDiameterColoring.C65.Geometry17
open scoped BigOperators

-- L11 counts CURRENT targets, allowing a vertex to occur in both classes.
def targetPaths {n : Nat} (paths : Finset (Route n)) (current : State n)
    (v u : Fin n) : Finset (Route n) :=
  paths.filter fun r => r.v=v ∧ currentTarget current r.b r.w=u

theorem migrated_target_load_le_two {n : Nat} (J : EGraph n) (initial current : State n)
    (paths : Finset (Route n)) (subset : ∀r∈paths,r∈selectedPaths J initial)
    (v u : Fin n) : ∑r∈targetPaths paths current v u,routeWeight J initial r≤2 := by
  let Q := targetPaths paths current v u
  let left := Q.filter fun r => Ternary current r.b
  let right := Q.filter fun r => ¬Ternary current r.b
  have leftSub : ∀r∈left,r∈selectedPaths J initial := by
    intro r hr
    exact subset r (Finset.mem_filter.mp (Finset.mem_filter.mp hr).1).1
  have rightSub : ∀r∈right,r∈selectedPaths J initial := by
    intro r hr
    exact subset r (Finset.mem_filter.mp (Finset.mem_filter.mp hr).1).1
  have leftSource : ∀r∈left,r.v=v := by
    intro r hr
    exact (Finset.mem_filter.mp (Finset.mem_filter.mp hr).1).2.1
  have rightSource : ∀r∈right,r.v=v := by
    intro r hr
    exact (Finset.mem_filter.mp (Finset.mem_filter.mp hr).1).2.1
  have leftMiddle : ∀r∈left,r.b=u := by
    intro r hr
    obtain ⟨hq,hfull⟩ := Finset.mem_filter.mp hr
    have target := (Finset.mem_filter.mp hq).2.2
    simpa only [currentTarget,hfull,if_true] using target
  have rightTarget : ∀r∈right,r.w=u := by
    intro r hr
    obtain ⟨hq,hfull⟩ := Finset.mem_filter.mp hr
    have target := (Finset.mem_filter.mp hq).2.2
    simpa only [currentTarget,hfull,if_false] using target
  have b2 := source_fiber_mass_le_one J initial left leftSub v u leftSource leftMiddle
  have b3 := fixed_endpoints_mass_le_one J initial right rightSub v u rightSource rightTarget
  have split := Finset.sum_filter_add_sum_filter_not Q
    (fun r => Ternary current r.b) (routeWeight J initial)
  change (∑r∈left,routeWeight J initial r)+(∑r∈right,routeWeight J initial r)=_ at split
  change (∑r∈Q,routeWeight J initial r)≤2
  linarith

theorem selected_current_target_load {n : Nat} (J : EGraph n) (initial current : State n)
    (v u : Fin n) :
    ∑r∈targetPaths (selectedPaths J initial).toFinset current v u,routeWeight J initial r≤2 :=
  migrated_target_load_le_two J initial current _ (by intro r hr; exact List.mem_toFinset.mp hr) v u

def currentTargets {n : Nat} (paths : Finset (Route n)) (current : State n)
    (v : Fin n) : Finset (Fin n) :=
  (paths.filter fun r => r.v=v).image fun r => currentTarget current r.b r.w

theorem outgoing_mass_le_two_targets {n : Nat} (J : EGraph n) (initial current : State n)
    (paths : Finset (Route n)) (subset : ∀r∈paths,r∈selectedPaths J initial) (v : Fin n) :
    (∑r∈paths.filter (fun r => r.v=v),routeWeight J initial r)≤
      2*((currentTargets paths current v).card:ℚ) := by
  let Q := paths.filter fun r => r.v=v
  let U := currentTargets paths current v
  have maps : ∀r∈Q,currentTarget current r.b r.w∈U := by
    intro r hr
    exact Finset.mem_image.mpr ⟨r,hr,rfl⟩
  have bound : ∀u∈U,
      (∑r∈Q.filter (fun r => currentTarget current r.b r.w=u),routeWeight J initial r)≤2 := by
    intro u hu
    have same : Q.filter (fun r => currentTarget current r.b r.w=u)=targetPaths paths current v u := by
      ext r
      simp [Q,targetPaths,and_assoc]
    rw [same]
    exact migrated_target_load_le_two J initial current paths subset v u
  have total := Finset.sum_le_sum bound
  rw [Finset.sum_fiberwise_of_maps_to maps] at total
  simpa only [Finset.sum_const,nsmul_eq_mul,mul_comm] using total

end SmallDiameterColoring.D3C65.Persistence
