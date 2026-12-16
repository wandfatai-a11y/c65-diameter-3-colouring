import SmallDiameterColoring.C65SamplingArgmax19
import SmallDiameterColoring.C65SamplingTargets19

namespace SmallDiameterColoring.D3C65.SamplingCost19
open Exec D3 SIM14 Sampling IntegerWeights18 Survival Persistence Collective
open SmallDiameterColoring.C65.Geometry17
open scoped BigOperators
set_option maxHeartbeats 2000000

def sourceRows19 {n : Nat} (v : Fin n) (rows : List (Route n × Nat)) : Costed.Run Nat :=
  let kept:=Costed.filterM (fun row => eq19 row.1.v.val v.val) rows
  let sum:=sumRows19 kept.1
  (sum.1,kept.2+sum.2+1)

theorem source_rows_value19 {n : Nat} (v : Fin n) (rows : List (Route n × Nat)) :
    (sourceRows19 v rows).1=((rows.filter fun row => decide (row.1.v=v)).map Prod.snd).sum := by
  simp only [sourceRows19,Costed.filterM_value,sum_rows_value19,eq19]
  congr 3
  funext row
  simp [Fin.ext_iff]

theorem source_rows_exact19 {n : Nat} (G : EGraph n) (initial : State n) (v : Fin n)
    (rows : List (Route n × Nat)) (P : Finset (Route n)) (rep : RowsRepresent19 G initial rows P) :
    (sourceRows19 v rows).1=massNumerator18 G initial (P.filter fun r => r.v=v) := by
  rw [source_rows_value19]
  simpa only [decide_eq_true_eq] using rows_mass_exact19 G initial _ _
    (filter_rows_represent19 G initial rows P rep (fun r => decide (r.v=v)))

def sourceRowsBudget19 (n k B : Nat) : Nat := k*(bitTariff19 (indexBits19 n n)+bitTariff19 (B+1)+13)+3

theorem source_rows_bound19 {n : Nat} (v : Fin n) (rows : List (Route n × Nat)) (B : Nat)
    (bits : (rows.map Prod.snd).sum≤2^B) : (sourceRows19 v rows).2≤sourceRowsBudget19 n rows.length B := by
  have scan:=Costed.filterM_bound (fun row:Route n×Nat => eq19 row.1.v.val v.val) rows
    (4+bitTariff19 (indexBits19 n n)) (by
      intro row hr
      have a : row.1.v.val.size≤ indexBits19 n n := (size_linear19 _).trans (by have:=row.1.v.isLt; unfold indexBits19; omega)
      have b : v.val.size≤ indexBits19 n n := (size_linear19 _).trans (by have:=v.isLt; unfold indexBits19; omega)
      exact eq_bound19 a b (by unfold indexBits19; omega))
  have length : (Costed.filterM (fun row:Route n×Nat => eq19 row.1.v.val v.val) rows).1.length≤rows.length := by
    rw [Costed.filterM_value]
    exact List.length_filter_le _ _
  have small : (((Costed.filterM (fun row:Route n×Nat => eq19 row.1.v.val v.val) rows).1).map Prod.snd).sum≤2^B := by
    rw [Costed.filterM_value]
    exact (filtered_mass_le19 _ _).trans bits
  have sum:=sum_rows_bound19 _ B small
  have sum':=sum.trans (Nat.add_le_add_right (Nat.mul_le_mul_right _ length) 1)
  unfold sourceRows19 sourceRowsBudget19
  dsimp only
  nlinarith

theorem source_rows_result19 {n : Nat} (v : Fin n) (rows : List (Route n × Nat)) (B : Nat)
    (bits : (rows.map Prod.snd).sum≤2^B) : (sourceRows19 v rows).1≤2^B := by
  rw [source_rows_value19]
  exact (filtered_mass_le19 _ _).trans bits

def pivotRows19 {n : Nat} (initial : State n) (rows : List (Route n × Nat)) : Costed.Run (Option (Fin n)) :=
  let vertices:=ternaries19 initial
  let winner:=argmaxScan19 (fun v => sourceRows19 v rows) none vertices.1
  (winner.1,vertices.2+winner.2+1)

theorem pivot_rows_value19 {n : Nat} (G : EGraph n) (initial : State n)
    (rows : List (Route n × Nat)) (P : Finset (Route n)) (rep : RowsRepresent19 G initial rows P)
    (subset : ∀r∈P,r∈selectedPaths G initial) :
    (pivotRows19 initial rows).1=bestSeed17 (activeVertices initial) (sourceScore P (routeWeight G initial) Route.v) := by
  unfold pivotRows19
  dsimp only
  rw [argmax_scan_value19,ternaries_value19]
  change (activeVertices initial).argmax (fun v => (sourceRows19 v rows).1)=_
  have scores : (fun v:Fin n => (sourceRows19 v rows).1)=
      (fun v => massNumerator18 G initial (P.filter fun r => r.v=v)) :=
    funext (fun v => source_rows_exact19 G initial v rows P rep)
  rw [scores,integer_argmax18 G initial _ _ (by
    intro v r hr
    exact subset r (Finset.mem_filter.mp hr).1)]
  have same : (fun v:Fin n => ∑r∈P.filter (fun r => r.v=v),routeWeight G initial r)=
      sourceScore P (routeWeight G initial) Route.v := by
    funext v
    rw [Finset.sum_filter]
    rfl
  rw [same]
  rfl

def pivotRowsBudget19 (n L k B : Nat) : Nat := ternariesBudget19 n L+
  n*(2*sourceRowsBudget19 n k B+bitTariff19 (B+1)+8)+2

theorem pivot_rows_bound19 {n : Nat} (initial : State n) (rows : List (Route n × Nat)) (B : Nat)
    (bits : (rows.map Prod.snd).sum≤2^B) : (pivotRows19 initial rows).2≤pivotRowsBudget19 n initial.length rows.length B := by
  have scan:=argmax_scan_bound19 (fun v:Fin n => sourceRows19 v rows) none (ternaries19 initial).1
    (sourceRowsBudget19 n rows.length B) B (fun v => source_rows_bound19 v rows B bits)
    (fun v => source_rows_result19 v rows B bits)
  have scan':=scan.trans (Nat.add_le_add_right (Nat.mul_le_mul_right _ (ternaries_length19 initial)) 1)
  have vertices:=ternaries_bound19 initial
  unfold pivotRows19 pivotRowsBudget19
  dsimp only
  omega

def selectRows19 {n : Nat} (G : EGraph n) (initial current : State n) (rows : List (Route n × Nat)) :
    Costed.Run (Option (Fin n × Color)) :=
  let live:=liveRows19 current rows
  let pivot:=pivotRows19 initial live.1
  match pivot.1 with
  | none => (none,live.2+pivot.2+1)
  | some v =>
    let targets:=targetsRows19 current v live.1
    let color:=chooseColor19 G current v targets.1
    (some (v,color.1),live.2+pivot.2+targets.2+color.2+4)

theorem select_rows_value19 {n : Nat} (G : EGraph n) (initial current : State n)
    (rows : List (Route n × Nat)) (P : Finset (Route n)) (rep : RowsRepresent19 G initial rows P)
    (subset : ∀r∈P,r∈selectedPaths G initial) :
    (selectRows19 G initial current rows).1=Controller18.select18 G initial current P := by
  have liveRep:=live_rows_represent19 G initial current rows P rep
  have liveSub : ∀r∈liveFamily P Route.v Route.w (activeSet current),r∈selectedPaths G initial :=
    fun r hr => subset r (Finset.mem_filter.mp hr).1
  unfold selectRows19 Controller18.select18
  dsimp only
  rw [pivot_rows_value19 G initial _ _ liveRep liveSub]
  cases choice : bestSeed17 (activeVertices initial)
      (sourceScore (liveFamily P Route.v Route.w (activeSet current)) (routeWeight G initial) Route.v) with
  | none => rfl
  | some v =>
    dsimp only
    rw [choose_color_value19 G current v _ (targets_nodup19 current v _),targets_value19 G initial current v _ _ liveRep]
    rfl

def selectRowsBudget19 (n N L0 L e k B : Nat) : Nat := liveBudget19 n L k+pivotRowsBudget19 n L0 k B+
  targetsBudget19 n L k+chooseColorBudget19 n N L e+4

theorem select_rows_bound19 {n N : Nat} (G : EGraph n) (initial current : State n)
    (rows : List (Route n × Nat)) (B : Nat) (hn : n≤N) (bits : (rows.map Prod.snd).sum≤2^B) :
    (selectRows19 G initial current rows).2≤selectRowsBudget19 n N initial.length current.length G.edges.length rows.length B := by
  have live:=live_rows_bound19 current rows
  have length : (liveRows19 current rows).1.length≤rows.length := by
    rw [liveRows19,Costed.filterM_value]
    exact List.length_filter_le _ _
  have small : (((liveRows19 current rows).1).map Prod.snd).sum≤2^B := by
    rw [liveRows19,Costed.filterM_value]
    exact (filtered_mass_le19 _ _).trans bits
  have pivot : (pivotRows19 initial (liveRows19 current rows).1).2≤pivotRowsBudget19 n initial.length rows.length B :=
    (pivot_rows_bound19 initial _ B small).trans (by
    unfold pivotRowsBudget19 sourceRowsBudget19
    gcongr)
  unfold selectRows19
  dsimp only
  cases choice:(pivotRows19 initial (liveRows19 current rows).1).1 with
  | none => unfold selectRowsBudget19; dsimp only; omega
  | some v =>
    have targets : (targetsRows19 current v (liveRows19 current rows).1).2≤targetsBudget19 n current.length rows.length :=
      (targets_bound19 current v (liveRows19 current rows).1).trans (by
      unfold targetsBudget19
      gcongr)
    have targetLength : (targetsRows19 current v (liveRows19 current rows).1).1.length≤n := by
      simp only [targetsRows19,Costed.filterM_value,rangeFin19]
      exact (List.length_filter_le _ _).trans (by simp)
    have color:=choose_color_bound19 G current v _ hn targetLength
    unfold selectRowsBudget19
    dsimp only
    omega

end SmallDiameterColoring.D3C65.SamplingCost19
