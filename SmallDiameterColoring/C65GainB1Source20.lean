import SmallDiameterColoring.C65GainOrdinaryTrial20
import SmallDiameterColoring.B1Selection15

namespace SmallDiameterColoring.D3C65.Gain.Physical20
open Exec Physical19 SmallDiameterColoring.C65.Geometry17
set_option maxRecDepth 10000
set_option maxHeartbeats 1000000

theorem gain_shadow_edges_source20 {n : Nat} (s : Flat19 n) :
    (shadowGraph20 s).edges=(Gain.shadowGraph (decode19 s)).edges := by
  change shadowEdges20 s=(allPairs n).filter _
  rw [shadow_edges_canonical20]
  apply List.filter_congr
  intro uv member
  apply Bool.eq_iff_iff.mpr
  rw [strong_adjacency_spec20,decide_eq_true_eq]

theorem gain_shadow_graph_source20 {n : Nat} (s : Flat19 n) :
    shadowGraph20 s=Gain.shadowGraph (decode19 s) := by
  have ext (G H : EGraph n) (same : G.edges=H.edges) : G=H := by
    cases G
    cases H
    cases same
    rfl
  exact ext _ _ (gain_shadow_edges_source20 s)

theorem gain_ternary_source20 {n : Nat} (s : Flat19 n) (u : Fin n) :
    Ternary s.domains u ↔ Ternary (encodedState (decode19 s)) u := by
  simp only [Ternary]
  constructor <;> intro h c
  · exact (encodedState_sem _ _ _).mpr ((decode_dom19 _ _ _).mpr (h c))
  · exact (decode_dom19 _ _ _).mp ((encodedState_sem _ _ _).mp (h c))

theorem gain_degree_source20 {n : Nat} (s : Flat19 n) (u : Fin n) :
    degreeU (shadowGraph20 s) s.domains u=degreeU (Gain.shadowGraph (decode19 s)) (encodedState (decode19 s)) u := by
  rw [gain_shadow_graph_source20]
  unfold degreeU
  apply List.countP_congr
  intro v member
  simp only [decide_eq_true_eq,gain_ternary_source20]

theorem gain_find_b1_source20 {n : Nat} (s : Flat19 n) (D : Nat) :
    (Exec.findB1C (shadowGraph20 s) s.domains D).1=Phase18.findB1Gain18 (decode19 s) D := by
  rw [findB1C_value]
  simp only [Sampling.findB1,Phase18.findB1Gain18,gain_degree_source20]

theorem gain_pin_domains_assigned20 {n : Nat} (s : Flat19 n) (v : Fin n) (c : Color) :
    (pinC19 s v c).1.domains=Exec.assigned s.domains v c := by
  change (pinDomainsC19 v c s.domains).1=_
  rw [(pinDomains_result19 _ _ _).1]
  unfold Exec.assigned
  apply List.filter_congr
  intro item member
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq]
  tauto

end SmallDiameterColoring.D3C65.Gain.Physical20
