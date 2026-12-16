import SmallDiameterColoring.C65GainPaths17
import SmallDiameterColoring.C65Geometry17
import SmallDiameterColoring.C65LocalGeometry17
import SmallDiameterColoring.D3B4Deduction12
import SmallDiameterColoring.AdmissibleExecution09

namespace SmallDiameterColoring.D3C65.Gain
open Exec

-- Here n is vertex count, not the physical input length in the time theorem.
def encodedState {n : Nat} (I : Instance n) : State n :=
  encode (fun u a => decide (a∈I.dom u))

theorem encodedState_sem {n : Nat} (I : Instance n) (u : Fin n) (a : Color) :
    sem (encodedState I) u a ↔ a∈I.dom u := by simp [encodedState,encode_sem]

theorem encodedState_nodup {n : Nat} (I : Instance n) : (encodedState I).Nodup :=
  encode_nodup _

theorem encodedState_length {n : Nat} (I : Instance n) : (encodedState I).length≤3*n :=
  encode_length _

theorem encodedState_ternary {n : Nat} (I : Instance n) (u : Fin n) :
    Ternary (encodedState I) u ↔ I.dom u=Finset.univ := by
  simp only [Ternary,encodedState_sem]
  exact Finset.eq_univ_iff_forall.symm

theorem encodedState_singleton {n : Nat} (I : Instance n) (u : Fin n) (a : Color) :
    SingletonAt (sem (encodedState I)) u a ↔ I.dom u={a} := by
  simp only [SingletonAt,encodedState_sem]
  constructor
  · intro h; ext c; exact (h c).trans Finset.mem_singleton.symm
  · intro h c; simp only [h,Finset.mem_singleton]

theorem encodedState_binary {n : Nat} (I : Instance n) (u : Fin n) :
    Binary (encodedState I) u ↔ (I.dom u).card=2 := by
  constructor
  · rintro ⟨a,b,hab,h⟩
    have he : I.dom u={a,b} := by
      ext c
      simpa only [encodedState_sem,Finset.mem_insert,Finset.mem_singleton] using h c
    simp [he,hab]
  · intro h
    obtain ⟨a,b,hab,he⟩ := Finset.card_eq_two.mp h
    exact ⟨a,b,hab,fun c => by simp only [encodedState_sem,he,Finset.mem_insert,Finset.mem_singleton]⟩

theorem encodedState_measure {n : Nat} (I : Instance n) :
    mu (encodedState I)=(ternarySet I).card := by
  have he : (D3.activeVertices (encodedState I)).toFinset=ternarySet I := by
    ext u
    simp only [List.mem_toFinset,D3.mem_activeVertices,encodedState_ternary,
      ternarySet,Finset.mem_filter,Finset.mem_univ,true_and]
  have hc := List.toFinset_card_of_nodup ((finRange_nodup n).filter
    (fun u => decide (Ternary (encodedState I) u)))
  change (D3.activeVertices (encodedState I)).toFinset.card=_ at hc
  rw [he] at hc
  change (ternarySet I).card=(D3.activeVertices (encodedState I)).length at hc
  rw [D3.activeVertices_length] at hc
  exact hc.symm

def shadowGraph {n : Nat} (I : Instance n) : EGraph n where
  edges := (C65.Geometry17.allPairs n).filter (fun uv => decide ((strongShadow I).Adj uv.1 uv.2))
  symm := by
    intro u v h
    have ha := (List.mem_filter.mp h).2
    exact List.mem_filter.mpr ⟨C65.Geometry17.allPairs_mem _,decide_eq_true ((strongShadow I).symm (of_decide_eq_true ha))⟩
  irrefl := by
    intro u h
    exact (strongShadow I).irrefl (of_decide_eq_true (List.mem_filter.mp h).2)

theorem shadowGraph_adj {n : Nat} (I : Instance n) (u v : Fin n) :
    (shadowGraph I).graph.Adj u v ↔ (strongShadow I).Adj u v := by
  simp only [EGraph.graph,shadowGraph,List.mem_filter,decide_eq_true_eq]
  exact ⟨And.right,fun h => ⟨C65.Geometry17.allPairs_mem _,h⟩⟩

theorem shadowGraph_edges_nodup {n : Nat} (I : Instance n) : (shadowGraph I).edges.Nodup :=
  (C65.Geometry17.allPairs_nodup n).filter _

theorem shadowGraph_edges_length {n : Nat} (I : Instance n) : (shadowGraph I).edges.length≤n*n := by
  simpa only [shadowGraph,C65.Geometry17.allPairs_length] using
    List.length_filter_le (fun uv : Fin n × Fin n => decide ((strongShadow I).Adj uv.1 uv.2)) (C65.Geometry17.allPairs n)

theorem shadowGraph_simple {n : Nat} (I : Instance n) : D3.simpleOf (shadowGraph I)=strongShadow I := by
  ext u v
  exact shadowGraph_adj I u v

theorem gain_closed_endpoint_lists {n : Nat} (I : Instance n) (closed : Closed I)
    (nonempty : ∀u,(I.dom u).Nonempty) :
    ∀ v x,Ternary (encodedState I) v → (shadowGraph I).graph.Adj v x →
      Binary (encodedState I) x ∨ Ternary (encodedState I) x := by
  intro v x hv hadj
  by_cases ht : Ternary (encodedState I) x
  · exact Or.inr ht
  · left
    apply nonempty_nonsingleton_binary
    · intro empty
      obtain ⟨a,ha⟩ := nonempty x
      exact empty a ((encodedState_sem I x a).mpr ha)
    · exact ht
    · intro a hs
      have single := (encodedState_singleton I x a).mp hs
      have full := (encodedState_ternary I v).mp hv
      obtain ⟨g,hg⟩ := ((strongShadow I).symm ((shadowGraph_adj I v x).mp hadj)).2
      exact closed_no_singleton_ternary I closed x v a single full g hg

theorem gain_b4_destination_union {n : Nat} (I : Instance n) (g : Fin n → Fin n → Palette)
    (x y w : Fin n) :
    D3.B4Destination (shadowGraph I) (encodedState I) x y w ↔
      w∈Finset.univ.biUnion (classTargets I g x y) := by
  simp only [D3.B4Destination,encodedState_ternary,shadowGraph_adj,Finset.mem_biUnion,
    Finset.mem_univ,true_and,classTargets,ternarySet,commonClass,Finset.mem_filter]
  constructor
  · rintro ⟨hw,a,hxa,hya,haw⟩
    exact ⟨_,hw,a,⟨hxa,hya,rfl⟩,haw⟩
  · rintro ⟨h,hw,a,⟨hxa,hya,_⟩,haw⟩
    exact ⟨hw,a,hxa,hya,haw⟩

theorem gain_b4_count_union {n : Nat} (I : Instance n) (g : Fin n → Fin n → Palette)
    (x y : Fin n) :
    D3.b4Count (shadowGraph I) (encodedState I) x y=
      (Finset.univ.biUnion (classTargets I g x y)).card := by
  let xs := (List.finRange n).filter (fun w => decide
    (D3.B4Destination (shadowGraph I) (encodedState I) x y w))
  have nodup : xs.Nodup := (finRange_nodup n).filter _
  have eqset : xs.toFinset=Finset.univ.biUnion (classTargets I g x y) := by
    ext w
    simp only [xs,List.mem_toFinset,List.mem_filter,decide_eq_true_eq]
    have present : w∈List.finRange n := by simp [List.mem_ofFn]
    simp only [present,true_and]
    exact gain_b4_destination_union I g x y w
  calc
    _ = xs.length := List.countP_eq_length_filter
    _ = xs.toFinset.card := (List.toFinset_card_of_nodup nodup).symm
    _ = _ := congrArg Finset.card eqset

theorem gain_quiet_b4_count {n : Nat} (I : Instance n) (g : Fin n → Fin n → Palette)
    (x y : Fin n) (E : Nat) (quiet : ∀h,(classTargets I g x y h).card<E) :
    D3.b4Count (shadowGraph I) (encodedState I) x y<6*E := by
  rw [gain_b4_count_union]
  exact quiet_six_classes_union I g x y E quiet

theorem gain_selected_abundance {n : Nat} (I : Instance n) (closed : Closed I)
    (nonempty : ∀u,(I.dom u).Nonempty) (D E : Nat)
    (h1 : NoB1 (shadowGraph I) (encodedState I) D)
    (h2 : NoB2 (shadowGraph I) (encodedState I) E)
    (h3 : ∀v,Ternary (encodedState I) v → D3.dest3Count (shadowGraph I) (encodedState I) v<E)
    (hd : D3.DiameterAtMostThree (strongShadow I))
    (small : 4*(1+D*D+E+D*E)≤(ternarySet I).card) :
    (ternarySet I).card*(ternarySet I).card≤
      4*(C65.Geometry17.selectedPaths (shadowGraph I) (encodedState I)).length := by
  have hd' : D3.DiameterAtMostThree (D3.simpleOf (shadowGraph I)) := by
    rwa [shadowGraph_simple]
  have small' : 4*(1+D*D+E+D*E)≤mu (encodedState I) := by
    rwa [encodedState_measure]
  have result := C65.Geometry17.local_selected_abundance (shadowGraph I) (encodedState I)
    (gain_closed_endpoint_lists I closed nonempty) D E h1 h2 h3 hd' small'
  simpa only [encodedState_measure] using result

theorem shadowGraph_restrict {n : Nat} (I : Instance n) (keep : Fin n → Color → Bool) :
    shadowGraph (restrict I keep)=shadowGraph I := rfl

-- Regression certificate: palette transport cannot be replaced by the old
-- ordinary singleton rule, even on a single strong edge.
def closedGainExample : Instance 2 where
  dom u := if u=0 then {0} else {0,2}
  forbidden u v := if u=v then ∅ else matchingTable swap01
  transpose := by
    intro u v a b
    fin_cases u <;> fin_cases v <;> fin_cases a <;> fin_cases b <;> decide

theorem closedGainExample_closed : Closed closedGainExample := by unfold Closed; decide

theorem closedGainExample_models : Models closedGainExample (fun _ => 0) := by decide

theorem closedGainExample_not_ordinary_saturated :
    ¬Saturated (shadowGraph closedGainExample) (encodedState closedGainExample) := by
  intro sat
  apply sat (0,0,1)
  refine ⟨?_,?_,?_⟩
  · exact (encodedState_singleton closedGainExample 0 0).mpr rfl
  · apply (shadowGraph_adj closedGainExample 0 1).mpr
    exact ⟨by decide,swap01,by simpa only [closedGainExample,if_neg (by decide : (0 : Fin 2)≠1)] using matchingTable_strong swap01⟩
  · exact (encodedState_sem closedGainExample 1 0).mpr (by decide)

end SmallDiameterColoring.D3C65.Gain
