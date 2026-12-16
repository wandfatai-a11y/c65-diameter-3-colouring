import SmallDiameterColoring.C65SamplingMark19

namespace SmallDiameterColoring.D3C65.SamplingCost19
open Exec D3 Sampling
open SmallDiameterColoring.C65.Geometry17
set_option maxHeartbeats 2000000

/-- Only initial ternary vertices are enumerated as sample positions. -/
def sampleC19 {n p : Nat} (s : State n) (hp : 0<p) (seed : Seed p) (j : Nat) : Costed.Run (List (Fin n)) :=
  let vertices:=ternaries19 s
  let selected:=Costed.filterM (fun v => selectedLabel19 s hp j seed v) vertices.1
  (selected.1,vertices.2+selected.2+1)

theorem sample_value19 {n p : Nat} (s : State n) (hp : 0<p) (seed : Seed p) (j : Nat) :
    (sampleC19 s hp seed j).1=sample s p hp (ternaryVertices s) seed j := by
  simp only [sampleC19,Costed.filterM_value,ternaries_value19,selected_label_value19]
  rfl

theorem sample_length19 {n p : Nat} (s : State n) (hp : 0<p) (seed : Seed p) (j : Nat) :
    (sampleC19 s hp seed j).1.length≤n := by
  simp only [sampleC19,Costed.filterM_value]
  exact (List.length_filter_le _ _).trans (ternaries_length19 s)

def sampleBudget19 (n L p j : Nat) : Nat := ternariesBudget19 n L+n*(labelBudget19 n L p j+4)+2

theorem sample_bound19 {n p : Nat} (s : State n) (hp : 0<p) (seed : Seed p) (j : Nat) :
    (sampleC19 s hp seed j).2≤sampleBudget19 n s.length p j := by
  have vertices:=ternaries_bound19 s
  have selected:=Costed.filterM_bound (fun v => selectedLabel19 s hp j seed v) (ternaries19 s).1
    (labelBudget19 n s.length p j) (by intro v hv; exact selected_label_bound19 s hp j seed v)
  have bound:=selected.trans (Nat.add_le_add_right (Nat.mul_le_mul_right _ (ternaries_length19 s)) 1)
  unfold sampleC19 sampleBudget19
  dsimp only
  omega

end SmallDiameterColoring.D3C65.SamplingCost19
