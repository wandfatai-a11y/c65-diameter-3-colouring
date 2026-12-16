import SmallDiameterColoring.C65SamplingPivot19

namespace SmallDiameterColoring.D3C65.SamplingCost19
open Exec D3 SIM14 Sampling Survival
set_option maxHeartbeats 2000000

def empty19 {n : Nat} (s : State n) (v : Fin n) : Costed.Run Bool :=
  let a:=pairMem19 (v,(0:Color)) s
  let b:=pairMem19 (v,(1:Color)) s
  let c:=pairMem19 (v,(2:Color)) s
  (!(a.1 || b.1 || c.1),a.2+b.2+c.2+4)

theorem empty_value19 {n : Nat} (s : State n) (v : Fin n) :
    (empty19 s v).1=decide (∀c,¬sem s v c) := by
  apply Bool.eq_iff_iff.mpr
  simp [empty19,pair_mem_value19,sem,forall_colors]
  tauto

theorem empty_bound19 {n : Nat} (s : State n) (v : Fin n) :
    (empty19 s v).2≤ternaryBudget19 n s.length+1 := by
  have a:=pair_mem_bound19 (v,(0:Color)) s
  have b:=pair_mem_bound19 (v,(1:Color)) s
  have c:=pair_mem_bound19 (v,(2:Color)) s
  unfold empty19 ternaryBudget19
  dsimp only
  nlinarith

def reject19 {n : Nat} (s : State n) : Costed.Run Bool :=
  let vs:=rangeFin19 n
  let rejected:=any19 (empty19 s) vs.1
  (rejected.1,vs.2+rejected.2+1)

theorem reject_value19 {n : Nat} (s : State n) : (reject19 s).1=reject s := by
  simp only [reject19,any_value19,empty_value19,rangeFin19,reject]

def rejectBudget19 (n L : Nat) : Nat := rangeBudget19 n+n*(ternaryBudget19 n L+3)+2

theorem reject_bound19 {n : Nat} (s : State n) : (reject19 s).2≤rejectBudget19 n s.length := by
  have scan:=any_bound19 (empty19 s) (List.finRange n) (ternaryBudget19 n s.length+1)
    (by intro v hv; exact empty_bound19 s v)
  have range:=range_bound19 n
  unfold rangeFin19 at range
  simp only [List.length_finRange] at scan
  unfold reject19 rangeFin19 rejectBudget19
  dsimp only
  nlinarith

def lost19 {n : Nat} (initial current : State n) : Costed.Run Nat :=
  let vs:=rangeFin19 n
  let lost:=Costed.filterM (fun v => let old:=ternary19 initial v; let now:=ternary19 current v
    (old.1 && !now.1,old.2+now.2+2)) vs.1
  let count:=length19 lost.1
  (count.1,vs.2+lost.2+count.2+1)

theorem lost_value19 {n : Nat} (initial current : State n) :
    (lost19 initial current).1=Controller18.lost18 initial current := by
  simp only [lost19,length_value19,Costed.filterM_value,ternary_value19,rangeFin19]
  rw [←List.toFinset_card_of_nodup ((finRange_nodup n).filter _)]
  congr 1
  ext v
  simp [Controller18.lost18,activeSet,mem_activeVertices]

theorem lost_result19 {n : Nat} (initial current : State n) : (lost19 initial current).1≤n := by
  simp only [lost19,length_value19,Costed.filterM_value,rangeFin19]
  exact (List.length_filter_le _ _).trans (by simp)

def lostBudget19 (n L0 L : Nat) : Nat := rangeBudget19 n+
  n*(ternaryBudget19 n L0+ternaryBudget19 n L+6)+n*(bitTariff19 (n+2)+6)+3

theorem lost_bound19 {n : Nat} (initial current : State n) :
    (lost19 initial current).2≤lostBudget19 n initial.length current.length := by
  have scan:=Costed.filterM_bound (fun v:Fin n => let old:=ternary19 initial v; let now:=ternary19 current v
      (old.1 && !now.1,old.2+now.2+2)) (List.finRange n)
    (ternaryBudget19 n initial.length+ternaryBudget19 n current.length+2) (by
      intro v hv
      have a:=ternary_bound19 initial v
      have b:=ternary_bound19 current v
      dsimp only
      omega)
  have length : (Costed.filterM (fun v:Fin n => let old:=ternary19 initial v; let now:=ternary19 current v
      (old.1 && !now.1,old.2+now.2+2)) (List.finRange n)).1.length≤n := by
    rw [Costed.filterM_value]
    exact (List.length_filter_le _ _).trans (by simp)
  have count:=length_bound19 _ n length
  have count':=count.trans (Nat.add_le_add_right (Nat.mul_le_mul_right _ length) 1)
  have range:=range_bound19 n
  unfold rangeFin19 at range
  simp only [List.length_finRange] at scan
  dsimp only at scan count count'
  unfold lost19 rangeFin19 lostBudget19
  dsimp only
  nlinarith

def exit19 {n : Nat} (initial current : State n) : Costed.Run Bool :=
  let m:=measure19 initial
  let lost:=lost19 initial current
  let scaled:=mul19 8192 lost.1
  let test:=lt19 m.1 scaled.1
  (test.1,m.2+lost.2+scaled.2+test.2+3)

theorem exit_value19 {n : Nat} (initial current : State n) :
    (exit19 initial current).1=Controller18.exit18 initial current := by
  simp only [exit19,measure_value19,lost_value19,mul_value19,lt_value19,Controller18.exit18]

def exitBudget19 (n L0 L : Nat) : Nat := measureBudget19 n L0+lostBudget19 n L0 L+
  2*bitTariff19 (8193*(n+1)+1)+10

theorem exit_bound19 {n : Nat} (initial current : State n) :
    (exit19 initial current).2≤exitBudget19 n initial.length current.length := by
  let V:=8193*(n+1)
  have m:=measure_bound19 initial
  have lost:=lost_bound19 initial current
  have ml : (measure19 initial).1≤n := by rw [measure_value19]; exact D2.mu_le_vertices initial
  have ll:=lost_result19 initial current
  have product : evalOp .mul 8192 (lost19 initial current).1≤V := by simp only [evalOp]; dsimp [V]; omega
  have fee:=operation_value_fee19 .mul 8192 (lost19 initial current).1 V
    (by dsimp [V]; omega) (by dsimp [V]; omega) product
  have compare:=operation_value_fee19 .lt (measure19 initial).1 (8192*(lost19 initial current).1) V
    (by dsimp [V]; omega) product (by simp only [evalOp]; split <;> dsimp [V] <;> omega)
  unfold exit19 exitBudget19
  dsimp only [mul19,lt19,natOp19,evalOp] at fee compare ⊢
  dsimp only [V] at fee compare
  omega

end SmallDiameterColoring.D3C65.SamplingCost19
