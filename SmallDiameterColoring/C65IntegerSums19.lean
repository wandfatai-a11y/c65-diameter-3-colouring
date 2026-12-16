import SmallDiameterColoring.C65IntegerPreparation19

namespace SmallDiameterColoring.D3C65.SamplingCost19
open Exec D3 SIM14 IntegerWeights18
open SmallDiameterColoring.C65.Geometry17
open scoped BigOperators

def sumRows19 {n : Nat} : List (Route n × Nat) → Costed.Run Nat
  | [] => (0,1)
  | x::xs => let rest:=sumRows19 xs; let sum:=add19 x.2 rest.1
      (sum.1,rest.2+sum.2+2)

theorem sum_rows_value19 {n : Nat} (rows : List (Route n × Nat)) :
    (sumRows19 rows).1=(rows.map Prod.snd).sum := by
  induction rows with
  | nil => rfl
  | cons x xs ih => simp only [sumRows19,add_value19,ih,List.map_cons,List.sum_cons]

theorem sum_rows_bound19 {n : Nat} (rows : List (Route n × Nat)) (B : Nat)
    (bits : (rows.map Prod.snd).sum≤2^B) :
    (sumRows19 rows).2≤rows.length*(bitTariff19 (B+1)+5)+1 := by
  induction rows with
  | nil => simp [sumRows19]
  | cons x xs ih =>
    have total : x.2+(xs.map Prod.snd).sum≤2^B := bits
    have small : (xs.map Prod.snd).sum≤2^B := by omega
    have rest:=ih small
    have a:=size_power_bound19 (show x.2≤2^B by omega)
    have b:=size_power_bound19 small
    have c:=size_power_bound19 total
    have fee:=scalar_size_bound19 .add x.2 (xs.map Prod.snd).sum (B+1) a b c
    simp only [sumRows19,add19,natOp19,sum_rows_value19,List.length_cons,Nat.add_mul,Nat.one_mul]
    omega

theorem filtered_mass_le19 {n : Nat} (rows : List (Route n × Nat)) (pred : Route n × Nat → Bool) :
    ((rows.filter pred).map Prod.snd).sum≤(rows.map Prod.snd).sum := by
  induction rows with
  | nil => simp
  | cons x xs ih =>
    simp only [List.filter_cons,List.map_cons,List.sum_cons]
    cases h:pred x <;> simp [h] <;> omega

theorem prepared_mass_exact19 {n : Nat} (G : EGraph n) (s : State n) :
    (((weightedPaths19 G s).1).map Prod.snd).sum=massNumerator18 G s (selectedPaths G s).toFinset := by
  have nodup : (selectedPaths G s).Nodup := List.Nodup.of_map endKey (selected_no_duplicate_endpoints G s)
  simp only [weighted_paths_value19,List.map_map,Function.comp_def]
  exact (List.sum_toFinset (routeNumerator18 G s) nodup).symm

theorem prepared_mass_bits19 {n : Nat} (G : EGraph n) (s : State n) :
    (((weightedPaths19 G s).1).map Prod.snd).sum≤2^((n+2)*(n+1)) := by
  rw [prepared_mass_exact19]
  exact mass_binary18 G s _ (fun r hr => List.mem_toFinset.mp hr)

end SmallDiameterColoring.D3C65.SamplingCost19
