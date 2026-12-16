import SmallDiameterColoring.C65GainChooseColorRAM20
import SmallDiameterColoring.C65OrdinaryB3Dest20

namespace SmallDiameterColoring.D3C65.Gain.Physical21
open Exec D3 Physical19 Physical20
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

theorem gain_sem_source21 {n : Nat} (s : Flat19 n) (u : Fin n) (c : Color) :
    sem s.domains u c ↔ sem (encodedState (decode19 s)) u c :=
  (decode_dom19 s u c).symm.trans (encodedState_sem (decode19 s) u c).symm

theorem gain_binary_source21 {n : Nat} (s : Flat19 n) (u : Fin n) :
    Binary s.domains u ↔ Binary (encodedState (decode19 s)) u := by
  simp only [Binary,gain_sem_source21]

theorem gain_dest_source21 {n : Nat} (s : Flat19 n) (v u : Fin n) :
    Dest (shadowGraph20 s) s.domains v u ↔
      Dest (shadowGraph (decode19 s)) (encodedState (decode19 s)) v u := by
  rw [dest_iff,dest_iff,gain_shadow_graph_source20]
  simp only [BinaryPath,gain_ternary_source20,gain_binary_source21]

theorem gain_dest3_source21 {n : Nat} (s : Flat19 n) (v u : Fin n) :
    Dest3 (shadowGraph20 s) s.domains v u ↔
      Dest3 (shadowGraph (decode19 s)) (encodedState (decode19 s)) v u := by
  rw [gain_shadow_graph_source20]
  simp only [Dest3,Binary3Path,gain_ternary_source20,gain_binary_source21]

def pathTarget21 {n : Nat} (s : Flat19 n) (v u : Fin n) : Bool :=
  decide (Dest (shadowGraph20 s) s.domains v u ∨ Dest3 (shadowGraph20 s) s.domains v u)

def pathTargetsList21 {n : Nat} (s : Flat19 n) (v : Fin n) : List (Fin n) :=
  (List.finRange n).filter (pathTarget21 s v)

theorem path_targets_nodup21 {n : Nat} (s : Flat19 n) (v : Fin n) :
    (pathTargetsList21 s v).Nodup := (finRange_nodup n).filter _

theorem path_targets_length21 {n : Nat} (s : Flat19 n) (v : Fin n) :
    (pathTargetsList21 s v).length≤n := by
  exact (List.length_filter_le _ _).trans (by simp)

theorem path_targets_source21 {n : Nat} (s : Flat19 n) (v : Fin n) :
    (pathTargetsList21 s v).toFinset=Phase18.pathTargets18 (decode19 s) v := by
  ext u
  simp only [pathTargetsList21,List.mem_toFinset,List.mem_filter,List.mem_finRange,
    pathTarget21,decide_eq_true_eq,Phase18.pathTargets18,Finset.mem_filter,Finset.mem_univ,true_and]
  exact or_congr (gain_dest_source21 s v u) (gain_dest3_source21 s v u)

theorem path_targets_card21 {n : Nat} (s : Flat19 n) (v : Fin n) :
    (pathTargetsList21 s v).length=(Phase18.pathTargets18 (decode19 s) v).card := by
  rw [←List.toFinset_card_of_nodup (path_targets_nodup21 s v),path_targets_source21]

end SmallDiameterColoring.D3C65.Gain.Physical21
