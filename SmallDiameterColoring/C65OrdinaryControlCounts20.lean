import SmallDiameterColoring.C65OrdinaryControlAccounting20
import SmallDiameterColoring.C65SamplingForestExits20

namespace SmallDiameterColoring.D3C65.OrdinaryControl20
open Exec SIM14 Solver18 Preliminary18 Controller18 SamplingRAM20 Parameters18
set_option maxRecDepth 12000
set_option maxHeartbeats 1000000

theorem native_preliminary_length20 (p : Problem18) (r : Choice18 p.vertices) :
    (nativePreliminary20 p r).length≤7 :=by
  have straight:=straight_children_length18 p.graph p.state r
  unfold nativePreliminary20
  rw [List.length_append,List.length_map]
  cases r with
  | b1 v =>simp only [List.length_nil,Nat.add_zero];omega
  | b2 v =>simp only [List.length_nil,Nat.add_zero];omega
  | b3 v =>simp only [List.length_nil,Nat.add_zero];omega
  | b4 v z =>
    have filtered:((nativeEquality20 p v z).toList.filter (fun b=> !reject b.child.state)).length≤1 :=by
      apply (List.length_filter_le _ _).trans
      cases nativeEquality20 p v z <;> simp
    dsimp only
    omega

theorem forest_exits_count20 {n : Nat} (trees : List (PhaseTree18 n)) :
    (trees.flatMap PhaseTree18.exits).length≤forestVisits18 trees :=by
  induction trees with
  | nil =>simp [forestVisits18]
  | cons t ts ih =>
    have point:=tree_exits_length20 t
    simp only [List.flatMap_cons,List.length_append,forestVisits18,List.map_cons,List.sum_cons] at *
    omega

theorem native_direct_events_positive20 (p : Problem18) :1≤directEvents18 p :=by
  unfold directEvents18
  split
  · cases Preliminary18.select18 p.graph p.state with
    | some r =>norm_num
    | none =>cases ordinaryForest18 p.graph p.state <;> simp <;> omega
  · exact Nat.le_add_right 1 (3^p.measure)

theorem native_children_direct_count20 (p : Problem18) (bs : List (NativeBranch20 p))
    (computed:nativeExpansion20 p=some bs) :bs.length≤directEvents18 p :=by
  unfold nativeExpansion20 at computed
  split at computed
  · rename_i large
    cases chosen:Preliminary18.select18 p.graph p.state with
    | some r =>
      simp only [chosen,Option.some.injEq] at computed
      cases computed
      have len:=native_preliminary_length20 p r
      simp only [directEvents18,large,chosen,↓reduceIte]
      omega
    | none =>
      simp only [chosen] at computed
      cases forest:ordinaryForest18 p.graph p.state with
      | none =>simp only [forest,Option.map] at computed;contradiction
      | some trees =>
        simp only [forest,Option.map,Option.some.injEq] at computed
        cases computed
        have len:=forest_exits_count20 trees
        simp only [List.length_map,directEvents18,large,chosen,forest,↓reduceIte]
        omega
  · simp at computed

end SmallDiameterColoring.D3C65.OrdinaryControl20
