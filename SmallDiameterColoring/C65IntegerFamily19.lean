import SmallDiameterColoring.C65SamplingMark19
import SmallDiameterColoring.C65IntegerRows19

namespace SmallDiameterColoring.D3C65.SamplingCost19
open Exec D3 SIM14 Sampling IntegerWeights18
open SmallDiameterColoring.C65.Geometry17
set_option maxHeartbeats 2000000

def markedRows19 {n p : Nat} (G : EGraph n) (s : State n) (hp : 0<p) (j : Nat) (seed : Seed p) :
    Costed.Run (List (Route n × Nat)) :=
  let prepared:=weightedPaths19 G s
  let kept:=Costed.filterM (fun row => marked19 G s hp j seed row.1) prepared.1
  (kept.1,prepared.2+kept.2+1)

theorem marked_rows_value19 {n p : Nat} (G : EGraph n) (s : State n) (hp : 0<p) (j : Nat) (seed : Seed p) :
    (markedRows19 G s hp j seed).1=(weightedPaths19 G s).1.filter
      (fun row => (eligibleVertices17 G s row.1).any (selectedLabel17 s hp j seed)) := by
  simp only [markedRows19,Costed.filterM_value,marked_value19]

theorem marked_rows_represent19 {n p : Nat} (G : EGraph n) (s : State n) (hp : 0<p) (j : Nat) (seed : Seed p) :
    RowsRepresent19 G s (markedRows19 G s hp j seed).1 (markedPaths18 G s hp j seed) := by
  rw [marked_rows_value19]
  simpa only [markedPaths18] using filter_rows_represent19 G s _ _ (prepared_rows_represent19 G s)
    (fun r:Route n => (eligibleVertices17 G s r).any (selectedLabel17 s hp j seed))

theorem marked_rows_size19 {n p : Nat} (G : EGraph n) (s : State n) (hp : 0<p) (j : Nat) (seed : Seed p) :
    (markedRows19 G s hp j seed).1.length≤n*n ∧
      (((markedRows19 G s hp j seed).1).map Prod.snd).sum≤2^((n+2)*(n+1)) := by
  rw [marked_rows_value19]
  constructor
  · apply (List.length_filter_le _ _).trans
    rw [weighted_paths_value19,List.length_map]
    exact selected_length_bound G s
  · exact (filtered_mass_le19 _ _).trans (prepared_mass_bits19 G s)

def markedRowsBudget19 (n L e p j : Nat) : Nat := preparationBudget19 n L e+
  n*n*(markedBudget19 n L e p j+4)+2

theorem marked_rows_bound19 {n p : Nat} (G : EGraph n) (s : State n) (hp : 0<p) (j : Nat) (seed : Seed p) :
    (markedRows19 G s hp j seed).2≤markedRowsBudget19 n s.length G.edges.length p j := by
  have scan:=Costed.filterM_bound (fun row:Route n×Nat => marked19 G s hp j seed row.1) (weightedPaths19 G s).1
    (markedBudget19 n s.length G.edges.length p j) (by intro row hr; exact marked_bound19 G s hp j seed row.1)
  have length : (weightedPaths19 G s).1.length≤n*n := by
    rw [weighted_paths_value19,List.length_map]
    exact selected_length_bound G s
  have scan':=scan.trans (Nat.add_le_add_right (Nat.mul_le_mul_right _ length) 1)
  have prep:=weighted_paths_bound19 G s
  unfold markedRows19 markedRowsBudget19
  dsimp only
  omega

def measure19 {n : Nat} (s : State n) : Costed.Run Nat :=
  let vs:=ternaries19 s
  let count:=length19 vs.1
  (count.1,vs.2+count.2+1)

theorem measure_value19 {n : Nat} (s : State n) : (measure19 s).1=mu s := by
  simp only [measure19,length_value19,ternaries_value19,ternaryVertices_length]

def measureBudget19 (n L : Nat) : Nat := ternariesBudget19 n L+n*(bitTariff19 (n+2)+6)+2

theorem measure_bound19 {n : Nat} (s : State n) : (measure19 s).2≤measureBudget19 n s.length := by
  have vs:=ternaries_bound19 s
  have count:=length_bound19 (ternaries19 s).1 n (ternaries_length19 s)
  have count':=count.trans (Nat.add_le_add_right (Nat.mul_le_mul_right _ (ternaries_length19 s)) 1)
  unfold measure19 measureBudget19
  dsimp only
  omega

def threshold19 (m j D : Nat) : Costed.Run Nat :=
  let a:=mul19 64 m
  let b:=mul19 a.1 j
  let c:=mul19 b.1 D
  (c.1,a.2+b.2+c.2+3)

theorem threshold_value19 (m j D : Nat) : (threshold19 m j D).1=64*m*j*D := by
  simp only [threshold19,mul_value19]

def cutoffRow19 {n : Nat} (p threshold : Nat) (rows : List (Route n × Nat)) (row : Route n × Nat) : Costed.Run Bool :=
  let left:=endpointRows19 row.1.v rows
  let right:=endpointRows19 row.1.w rows
  let a:=mul19 left.1 p
  let b:=mul19 right.1 p
  let x:=le19 a.1 threshold
  let y:=le19 b.1 threshold
  (x.1 && y.1,left.2+right.2+a.2+b.2+x.2+y.2+3)

theorem cutoff_row_value19 {n p : Nat} (G : EGraph n) (s : State n) (hp : 0<p) (j : Nat) (seed : Seed p)
    (row : Route n × Nat) :
    (cutoffRow19 p (64*mu s*j*denominator18 n) (markedRows19 G s hp j seed).1 row).1=
      decide (integerCutoff18 G s hp j seed row.1.v ∧ integerCutoff18 G s hp j seed row.1.w) := by
  simp only [cutoffRow19,endpoint_rows_exact19 G s _ _ (marked_rows_represent19 G s hp j seed),
    mul_value19,le19,integerCutoff18,Bool.decide_and]

def integerFamily19 {n p : Nat} (G : EGraph n) (s : State n) (hp : 0<p) (j : Nat) (seed : Seed p) :
    Costed.Run (List (Route n × Nat)) :=
  let marked:=markedRows19 G s hp j seed
  let m:=measure19 s
  let D:=factorialC19 n
  let threshold:=threshold19 m.1 j D.1
  let kept:=Costed.filterM (cutoffRow19 p threshold.1 marked.1) marked.1
  (kept.1,marked.2+m.2+D.2+threshold.2+kept.2+4)

theorem integer_family_value19 {n p : Nat} (G : EGraph n) (s : State n) (hp : 0<p) (j : Nat) (seed : Seed p) :
    (integerFamily19 G s hp j seed).1=(markedRows19 G s hp j seed).1.filter (fun row =>
      decide (integerCutoff18 G s hp j seed row.1.v ∧ integerCutoff18 G s hp j seed row.1.w)) := by
  simp only [integerFamily19,Costed.filterM_value,threshold_value19,measure_value19,factorial_value19,cutoff_row_value19]

theorem integer_family_represent19 {n p : Nat} (G : EGraph n) (s : State n) (hp : 0<p) (j : Nat) (seed : Seed p) :
    RowsRepresent19 G s (integerFamily19 G s hp j seed).1 (integerGoodFamily18 G s hp j seed) := by
  rw [integer_family_value19]
  simpa only [decide_eq_true_eq,integerGoodFamily18] using filter_rows_represent19 G s _ _
    (marked_rows_represent19 G s hp j seed)
    (fun r => decide (integerCutoff18 G s hp j seed r.v ∧ integerCutoff18 G s hp j seed r.w))

theorem integer_family_size19 {n p : Nat} (G : EGraph n) (s : State n) (hp : 0<p) (j : Nat) (seed : Seed p) :
    (integerFamily19 G s hp j seed).1.length≤n*n ∧
      (((integerFamily19 G s hp j seed).1).map Prod.snd).sum≤2^((n+2)*(n+1)) := by
  rw [integer_family_value19]
  exact ⟨(List.length_filter_le _ _).trans (marked_rows_size19 G s hp j seed).1,
    (filtered_mass_le19 _ _).trans (marked_rows_size19 G s hp j seed).2⟩

def familyScore19 {n p : Nat} (G : EGraph n) (s : State n) (hp : 0<p) (j : Nat) (seed : Seed p) : Costed.Run Nat :=
  let family:=integerFamily19 G s hp j seed
  let sum:=sumRows19 family.1
  (sum.1,family.2+sum.2+1)

theorem family_score_value19 {n p : Nat} (G : EGraph n) (s : State n) (hp : 0<p) (j : Nat) (seed : Seed p) :
    (familyScore19 G s hp j seed).1=massNumerator18 G s (integerGoodFamily18 G s hp j seed) := by
  simp only [familyScore19,sum_rows_value19]
  exact rows_mass_exact19 G s _ _ (integer_family_represent19 G s hp j seed)

end SmallDiameterColoring.D3C65.SamplingCost19
