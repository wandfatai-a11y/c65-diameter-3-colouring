import SmallDiameterColoring.C65SamplingExits20

namespace SmallDiameterColoring.D3C65.SamplingRAM20
open Exec SIM14 SIM14.Propagation SIM14.Arithmetic SIM14.Family15 Controller18
set_option maxRecDepth 12000
set_option maxHeartbeats 2000000

theorem tree_visits_positive20 {n : Nat} (tree : PhaseTree18 n) : 1≤tree.addresses.length := by
  rw [tree_all_nodes18];omega

theorem forest_visits_member20 {n : Nat} (trees : List (PhaseTree18 n)) (t : PhaseTree18 n)
    (member : t∈trees) : t.addresses.length≤forestVisits18 trees := by
  induction trees with
  | nil => simp only [List.not_mem_nil] at member
  | cons a trees ih =>
    simp only [forestVisits18,List.map_cons,List.sum_cons]
    rcases List.mem_cons.mp member with same|tail
    · subst t;omega
    · have bound:=ih tail
      unfold forestVisits18 at bound
      omega

theorem forest_count_visits20 {n : Nat} (trees : List (PhaseTree18 n)) : trees.length≤forestVisits18 trees := by
  induction trees with
  | nil => simp [forestVisits18]
  | cons a trees ih =>
    have pos:=tree_visits_positive20 a
    simp only [forestVisits18,List.map_cons,List.sum_cons,List.length_cons] at *
    omega

def forestExitsBody20 : Expr := flatLoopBody 9861 9860
def exitsEntries20 : Program := [(9860,treeExitsBody20),(9861,forestExitsBody20)]
def exitsProgram20 : Program := D2Program15.d2Program15++exitsEntries20

theorem forest_exits_eval20 {n : Nat} (P : Program) (h100 : lookup P 100=some appendBody)
    (h9860 : lookup P 9860=some treeExitsBody20) (h9861 : lookup P 9861=some forestExitsBody20)
    (trees : List (PhaseTree18 n)) :
    BoundedRun P [listVal (trees.map treeVal20),.nil] forestExitsBody20
      (statesVal15 (trees.flatMap PhaseTree18.exits))
      (10*loopFactor P (treeExitsFactor20 P)*(forestVisits18 trees+1)^4) := by
  let f:=fun t:PhaseTree18 n => (t.exits,(t.addresses.length+1)^2)
  have point : ∀t∈trees,BoundedRun P [treeVal20 t,.nil] treeExitsBody20
      (listVal ((f t).1.map stateVal)) (treeExitsFactor20 P*(f t).2) := by
    intro t member
    exact tree_exits_execution20 P h100 h9860 t
  obtain ⟨ticks,ev,bt⟩:=flat_loop_execution P 9861 9860 treeExitsBody20 h9861 h9860 h100
    treeVal20 stateVal f trees .nil (treeExitsFactor20 P) point
  let V:=forestVisits18 trees
  have bounds : ∀t∈trees,(f t).2≤(V+1)^2 ∧ (f t).1.length≤V := by
    intro t member
    have count:=forest_visits_member20 trees t member
    exact ⟨Nat.pow_le_pow_left (Nat.add_le_add_right count 1) 2,(tree_exits_length20 t).trans count⟩
  have flat:=(Costed.flatMapM_bound f trees ((V+1)^2) V bounds)
  have len:=forest_count_visits20 trees
  have counter : (Costed.flatMapM f trees).2≤10*(V+1)^4 := by
    have before:=flat.trans (Nat.add_le_add_right (Nat.mul_le_mul_right ((V+1)^2+V+3) len) 1)
    change (Costed.flatMapM f trees).2≤10*(V+1)^4
    change (Costed.flatMapM f trees).2≤V*((V+1)^2+V+3)+1 at before
    nlinarith
  refine ⟨ticks,?_,?_⟩
  · simpa only [forestExitsBody20,statesVal15,Costed.flatMapM_value,f] using ev
  · exact bt.trans ((Nat.mul_le_mul_left _ counter).trans (le_of_eq (by
      change loopFactor P (treeExitsFactor20 P)*(10*(V+1)^4)=10*loopFactor P (treeExitsFactor20 P)*(V+1)^4
      ring)))

theorem forest_exits_execution20 {n : Nat} (trees : List (PhaseTree18 n)) :
    BoundedRun exitsProgram20 [listVal (trees.map treeVal20),.nil] forestExitsBody20
      (statesVal15 (trees.flatMap PhaseTree18.exits))
      (10*loopFactor exitsProgram20 (treeExitsFactor20 exitsProgram20)*(forestVisits18 trees+1)^4) :=
  forest_exits_eval20 exitsProgram20 rfl rfl rfl trees

end SmallDiameterColoring.D3C65.SamplingRAM20
