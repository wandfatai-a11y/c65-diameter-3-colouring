import SmallDiameterColoring.C65IntegerRows19
import SmallDiameterColoring.C65OrdinaryHits19

namespace SmallDiameterColoring.D3C65.SamplingCost19
open Exec D3 SIM14 IntegerWeights18 Survival Persistence Collective
open SmallDiameterColoring.C65.Geometry17
set_option maxHeartbeats 2000000

def liveRows19 {n : Nat} (current : State n) (rows : List (Route n × Nat)) : Costed.Run (List (Route n × Nat)) :=
  Costed.filterM (fun row => let v:=ternary19 current row.1.v; let w:=ternary19 current row.1.w
    (v.1 && w.1,v.2+w.2+1)) rows

theorem live_rows_represent19 {n : Nat} (G : EGraph n) (initial current : State n)
    (rows : List (Route n × Nat)) (P : Finset (Route n)) (rep : RowsRepresent19 G initial rows P) :
    RowsRepresent19 G initial (liveRows19 current rows).1 (liveFamily P Route.v Route.w (activeSet current)) := by
  have filtered:=filter_rows_represent19 G initial rows P rep
    (fun r => decide (Ternary current r.v) && decide (Ternary current r.w))
  simpa only [liveRows19,Costed.filterM_value,ternary_value19,Bool.and_eq_true,decide_eq_true_eq,
    liveFamily,activeSet,List.mem_toFinset,mem_activeVertices] using filtered

def liveBudget19 (n L k : Nat) : Nat := k*(2*ternaryBudget19 n L+5)+1

theorem live_rows_bound19 {n : Nat} (current : State n) (rows : List (Route n × Nat)) :
    (liveRows19 current rows).2≤liveBudget19 n current.length rows.length := by
  apply Costed.filterM_bound _ _ (2*ternaryBudget19 n current.length+1)
  intro row hr
  have v:=ternary_bound19 current row.1.v
  have w:=ternary_bound19 current row.1.w
  dsimp only
  omega

def targetTest19 {n : Nat} (current : State n) (v u : Fin n) (row : Route n × Nat) : Costed.Run Bool :=
  let middle:=ternary19 current row.1.b
  let target:=if middle.1 then row.1.b else row.1.w
  let source:=eq19 row.1.v.val v.val
  let destination:=eq19 target.val u.val
  (source.1 && destination.1,middle.2+source.2+destination.2+2)

theorem target_test_value19 {n : Nat} (current : State n) (v u : Fin n) (row : Route n × Nat) :
    (targetTest19 current v u row).1=decide (row.1.v=v ∧ currentTarget current row.1.b row.1.w=u) := by
  by_cases h : Ternary current row.1.b <;>
    simp [targetTest19,ternary_value19,eq19,currentTarget,h,Fin.ext_iff]

def targetsRows19 {n : Nat} (current : State n) (v : Fin n) (rows : List (Route n × Nat)) : Costed.Run (List (Fin n)) :=
  let vs:=rangeFin19 n
  let targets:=Costed.filterM (fun u => any19 (targetTest19 current v u) rows) vs.1
  (targets.1,vs.2+targets.2+1)

theorem targets_nodup19 {n : Nat} (current : State n) (v : Fin n) (rows : List (Route n × Nat)) :
    (targetsRows19 current v rows).1.Nodup := by
  simp only [targetsRows19,Costed.filterM_value,rangeFin19]
  exact (finRange_nodup n).filter _

theorem targets_value19 {n : Nat} (G : EGraph n) (initial current : State n) (v : Fin n)
    (rows : List (Route n × Nat)) (P : Finset (Route n)) (rep : RowsRepresent19 G initial rows P) :
    (targetsRows19 current v rows).1.toFinset=currentTargets P current v := by
  obtain ⟨routes,nd,rfl,rfl⟩:=rep
  ext u
  simp [targetsRows19,Costed.filterM_value,any_value19,target_test_value19,rangeFin19,
    List.any_eq_true,List.mem_map,currentTargets,Finset.mem_image]
  aesop

def targetTestBudget19 (n L : Nat) : Nat := ternaryBudget19 n L+2*bitTariff19 (indexBits19 n n)+10

theorem target_test_bound19 {n : Nat} (current : State n) (v u : Fin n) (row : Route n × Nat) :
    (targetTest19 current v u row).2≤targetTestBudget19 n current.length := by
  let target:=if (ternary19 current row.1.b).1 then row.1.b else row.1.w
  have middle:=ternary_bound19 current row.1.b
  have size (z : Fin n) : z.val.size≤ indexBits19 n n :=
    (size_linear19 _).trans (by have:=z.isLt; unfold indexBits19; omega)
  have source:=eq_bound19 (size row.1.v) (size v) (by unfold indexBits19; omega)
  have destination:=eq_bound19 (size target) (size u) (by unfold indexBits19; omega)
  change (ternary19 current row.1.b).2+(eq19 row.1.v.val v.val).2+(eq19 target.val u.val).2+2≤_
  unfold targetTestBudget19
  omega

def targetsBudget19 (n L k : Nat) : Nat := rangeBudget19 n+n*(k*(targetTestBudget19 n L+2)+5)+2

theorem targets_bound19 {n : Nat} (current : State n) (v : Fin n) (rows : List (Route n × Nat)) :
    (targetsRows19 current v rows).2≤targetsBudget19 n current.length rows.length := by
  have scan:=Costed.filterM_bound (fun u:Fin n => any19 (targetTest19 current v u) rows) (List.finRange n)
    (rows.length*(targetTestBudget19 n current.length+2)+1) (by
      intro u hu
      exact any_bound19 _ _ _ (by intro row hr; exact target_test_bound19 current v u row))
  have range:=range_bound19 n
  unfold rangeFin19 at range
  simp only [List.length_finRange] at scan
  unfold targetsRows19 rangeFin19 targetsBudget19
  dsimp only
  nlinarith

def servesCount19 {n : Nat} (G : EGraph n) (s : State n) (v : Fin n) (c : Color) (targets : List (Fin n)) : Costed.Run Nat :=
  let hit:=Costed.filterM (Ordinary19.servesC19 G s v c) targets
  let count:=length19 hit.1
  (count.1,hit.2+count.2+1)

theorem serves_count_value19 {n : Nat} (G : EGraph n) (s : State n) (v : Fin n) (c : Color)
    (targets : List (Fin n)) (nd : targets.Nodup) :
    (servesCount19 G s v c targets).1=(hitTargets G s v targets.toFinset c).card := by
  simp only [servesCount19,length_value19,Costed.filterM_value,Ordinary19.serves_value19]
  rw [←List.toFinset_card_of_nodup (nd.filter (fun u => decide (Serves G s v c u)))]
  congr 1
  ext u
  simp [hitTargets]

def servesCountBudget19 (n N L e k : Nat) : Nat :=
  k*(Ordinary19.servesBudget19 n N L e+bitTariff19 (n+2)+10)+3

theorem serves_count_bound19 {n N : Nat} (G : EGraph n) (s : State n) (v : Fin n) (c : Color)
    (targets : List (Fin n)) (hn : n≤N) (length : targets.length≤n) :
    (servesCount19 G s v c targets).2≤servesCountBudget19 n N s.length G.edges.length targets.length := by
  have scan:=Costed.filterM_bound (Ordinary19.servesC19 G s v c) targets
    (Ordinary19.servesBudget19 n N s.length G.edges.length) (by intro u hu; exact Ordinary19.serves_count19 G s v c u hn)
  have filtered : (Costed.filterM (Ordinary19.servesC19 G s v c) targets).1.length≤targets.length := by
    rw [Costed.filterM_value]
    exact List.length_filter_le _ _
  have count:=length_bound19 _ n (filtered.trans length)
  have count':=count.trans (Nat.add_le_add_right (Nat.mul_le_mul_right _ filtered) 1)
  unfold servesCount19 servesCountBudget19
  dsimp only
  nlinarith

def chooseColor19 {n : Nat} (G : EGraph n) (s : State n) (v : Fin n) (targets : List (Fin n)) : Costed.Run Color :=
  let a:=servesCount19 G s v 0 targets
  let b:=servesCount19 G s v 1 targets
  let c:=servesCount19 G s v 2 targets
  let x:=le19 b.1 a.1
  let y:=le19 c.1 a.1
  let z:=le19 c.1 b.1
  (if x.1 && y.1 then 0 else if z.1 then 1 else 2,a.2+b.2+c.2+x.2+y.2+z.2+4)

theorem choose_color_value19 {n : Nat} (G : EGraph n) (s : State n) (v : Fin n)
    (targets : List (Fin n)) (nd : targets.Nodup) :
    (chooseColor19 G s v targets).1=chooseColor G s v targets.toFinset := by
  simp [chooseColor19,serves_count_value19 G s v _ targets nd,le19,chooseColor]

def chooseColorBudget19 (n N L e : Nat) : Nat := 3*servesCountBudget19 n N L e n+
  3*bitTariff19 (indexBits19 n n)+16

theorem choose_color_bound19 {n N : Nat} (G : EGraph n) (s : State n) (v : Fin n)
    (targets : List (Fin n)) (hn : n≤N) (length : targets.length≤n) :
    (chooseColor19 G s v targets).2≤chooseColorBudget19 n N s.length G.edges.length := by
  have point (c : Color) : (servesCount19 G s v c targets).2≤servesCountBudget19 n N s.length G.edges.length n := by
    apply (serves_count_bound19 G s v c targets hn length).trans
    unfold servesCountBudget19
    exact Nat.add_le_add_right (Nat.mul_le_mul_right _ length) 3
  have count (c : Color) : (servesCount19 G s v c targets).1≤n := by
    simp only [servesCount19,length_value19,Costed.filterM_value]
    exact (List.length_filter_le _ _).trans length
  have size (c : Color) : (servesCount19 G s v c targets).1.size≤ indexBits19 n n :=
    (size_linear19 _).trans (by have:=count c; unfold indexBits19; omega)
  have a:=point 0
  have b:=point 1
  have c:=point 2
  have x:=le_bound19 (size 1) (size 0) (by unfold indexBits19; omega)
  have y:=le_bound19 (size 2) (size 0) (by unfold indexBits19; omega)
  have z:=le_bound19 (size 2) (size 1) (by unfold indexBits19; omega)
  unfold chooseColor19 chooseColorBudget19
  dsimp only
  omega

end SmallDiameterColoring.D3C65.SamplingCost19
