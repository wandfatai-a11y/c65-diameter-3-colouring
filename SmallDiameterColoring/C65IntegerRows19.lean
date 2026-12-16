import SmallDiameterColoring.C65IntegerSums19

namespace SmallDiameterColoring.D3C65.SamplingCost19
open Exec D3 SIM14 IntegerWeights18
open SmallDiameterColoring.C65.Geometry17
open scoped BigOperators
set_option maxHeartbeats 2000000

/-- Lists are runtime data; the finite set is only the mathematical specification. -/
def RowsRepresent19 {n : Nat} (G : EGraph n) (s : State n)
    (rows : List (Route n × Nat)) (P : Finset (Route n)) : Prop :=
  ∃routes : List (Route n), routes.Nodup ∧ rows=routes.map (fun r => (r,routeNumerator18 G s r)) ∧ routes.toFinset=P

theorem prepared_rows_represent19 {n : Nat} (G : EGraph n) (s : State n) :
    RowsRepresent19 G s (weightedPaths19 G s).1 (selectedPaths G s).toFinset := by
  exact ⟨selectedPaths G s,List.Nodup.of_map endKey (selected_no_duplicate_endpoints G s),weighted_paths_value19 G s,rfl⟩

theorem rows_mass_exact19 {n : Nat} (G : EGraph n) (s : State n) (rows : List (Route n × Nat))
    (P : Finset (Route n)) (rep : RowsRepresent19 G s rows P) :
    (rows.map Prod.snd).sum=massNumerator18 G s P := by
  obtain ⟨routes,nd,rfl,rfl⟩:=rep
  simp only [List.map_map,Function.comp_def]
  exact (List.sum_toFinset (routeNumerator18 G s) nd).symm

theorem filter_rows_represent19 {n : Nat} (G : EGraph n) (s : State n) (rows : List (Route n × Nat))
    (P : Finset (Route n)) (rep : RowsRepresent19 G s rows P) (pred : Route n → Bool) :
    RowsRepresent19 G s (rows.filter fun row => pred row.1) (P.filter fun r => pred r=true) := by
  obtain ⟨routes,nd,rfl,rfl⟩:=rep
  refine ⟨routes.filter pred,nd.filter pred,?_,?_⟩
  · induction routes with
    | nil => rfl
    | cons r rs ih =>
      simp only [List.map_cons,List.filter_cons]
      have tail:=ih (List.nodup_cons.mp nd).2
      cases h:pred r <;> simp [h,tail]
  · ext r
    simp

def endpointTest19 {n : Nat} (u : Fin n) (row : Route n × Nat) : Costed.Run Bool :=
  let left:=eq19 row.1.v.val u.val
  let right:=eq19 row.1.w.val u.val
  (left.1 || right.1,left.2+right.2+1)

theorem endpoint_test_value19 {n : Nat} (u : Fin n) (row : Route n × Nat) :
    (endpointTest19 u row).1=decide (row.1.v=u ∨ row.1.w=u) := by
  apply Bool.eq_iff_iff.mpr
  simp [endpointTest19,eq19,Fin.ext_iff]

def endpointRows19 {n : Nat} (u : Fin n) (rows : List (Route n × Nat)) : Costed.Run Nat :=
  let kept:=Costed.filterM (endpointTest19 u) rows
  let sum:=sumRows19 kept.1
  (sum.1,kept.2+sum.2+1)

theorem endpoint_rows_value19 {n : Nat} (u : Fin n) (rows : List (Route n × Nat)) :
    (endpointRows19 u rows).1=((rows.filter fun row => decide (row.1.v=u ∨ row.1.w=u)).map Prod.snd).sum := by
  simp only [endpointRows19,sum_rows_value19,Costed.filterM_value,endpoint_test_value19]

theorem endpoint_rows_exact19 {n : Nat} (G : EGraph n) (s : State n) (rows : List (Route n × Nat))
    (P : Finset (Route n)) (rep : RowsRepresent19 G s rows P) (u : Fin n) :
    (endpointRows19 u rows).1=endpointNumerator18 G s P u := by
  rw [endpoint_rows_value19]
  have filtered:=filter_rows_represent19 G s rows P rep (fun r => decide (r.v=u ∨ r.w=u))
  simpa only [decide_eq_true_eq,endpointNumerator18] using rows_mass_exact19 G s _ _ filtered

def endpointBudget19 (n k B : Nat) : Nat := k*(2*bitTariff19 (indexBits19 n n)+bitTariff19 (B+1)+18)+3

theorem endpoint_rows_bound19 {n : Nat} (u : Fin n) (rows : List (Route n × Nat)) (B : Nat)
    (bits : (rows.map Prod.snd).sum≤2^B) : (endpointRows19 u rows).2≤endpointBudget19 n rows.length B := by
  have point : ∀row∈rows,(endpointTest19 u row).2≤2*bitTariff19 (indexBits19 n n)+9 := by
    intro row hr
    have a : row.1.v.val.size≤ indexBits19 n n := (size_linear19 _).trans (by have:=row.1.v.isLt; unfold indexBits19; omega)
    have b : row.1.w.val.size≤ indexBits19 n n := (size_linear19 _).trans (by have:=row.1.w.isLt; unfold indexBits19; omega)
    have c : u.val.size≤ indexBits19 n n := (size_linear19 _).trans (by have:=u.isLt; unfold indexBits19; omega)
    have left:=eq_bound19 a c (by unfold indexBits19; omega)
    have right:=eq_bound19 b c (by unfold indexBits19; omega)
    unfold endpointTest19
    dsimp only
    omega
  have filter:=Costed.filterM_bound (endpointTest19 u) rows _ point
  have length : (Costed.filterM (endpointTest19 u) rows).1.length≤rows.length := by
    rw [Costed.filterM_value]
    exact List.length_filter_le _ _
  have small : (((Costed.filterM (endpointTest19 u) rows).1).map Prod.snd).sum≤2^B := by
    rw [Costed.filterM_value]
    exact (filtered_mass_le19 rows _).trans bits
  have sum:=sum_rows_bound19 _ B small
  have sum':=sum.trans (Nat.add_le_add_right (Nat.mul_le_mul_right _ length) 1)
  unfold endpointRows19 endpointBudget19
  dsimp only
  nlinarith

end SmallDiameterColoring.D3C65.SamplingCost19
