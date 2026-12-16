import SmallDiameterColoring.C65Geometry17

namespace SmallDiameterColoring.C65.Geometry17
open Exec D3

-- The sole list-shape hypothesis used by the route classification. It is
-- weaker than ordinary graph-colouring saturation and can hold in gain CSPs.
def EndpointLists {n : Nat} (J : EGraph n) (s : State n) : Prop :=
  ∀v x,Ternary s v → J.graph.Adj v x → Binary s x ∨ Ternary s x

theorem local_short_routes_loss_cover {n : Nat} (J : EGraph n) (s : State n)
    (hlocal : EndpointLists J s) (v u : Fin n)
    (hv : Ternary s v) (hu : Ternary s u) (hroute : RouteThree J v u)
    (hnot : ¬ExactThreeH J s v u) : u∈lossCover J s v := by
  by_cases hb : RadiusTwo J s v u
  · have h := radiusTwo_in_cover J s v u hu hb
    simp only [lossCover,List.mem_append]
    tauto
  have huv : u≠v := fun h => hb (Or.inl h)
  rcases hroute with he | he | ⟨x,hvx,hxu⟩ | ⟨x,y,hvx,hxy,hyu⟩
  · exact False.elim (huv he)
  · exact False.elim (hb (Or.inr (Or.inl he)))
  · rcases hlocal v x hv hvx with hx | hx
    · have hd : Dest J s v u := (dest_iff J s v u).mpr ⟨x,huv,hu,hx,hvx,hxu⟩
      have hm : u∈destinations J s v := by simp [destinations,List.mem_ofFn,hd]
      simp only [lossCover,List.mem_append]; tauto
    · exact False.elim (hb (Or.inr (Or.inr ⟨x,hx,hvx,hxu⟩)))
  · have hcx := hlocal v x hv hvx
    have hcy := hlocal u y hu (J.symm hyu)
    rcases hcx with hx | hx <;> rcases hcy with hy | hy
    · have hd : Dest3 J s v u := ⟨x,y,huv,hv,hu,hx,hy,hvx,hxy,hyu⟩
      have hm : u∈destinations3 J s v := by simp [destinations3,List.mem_ofFn,hd]
      simp only [lossCover,List.mem_append]; tauto
    · have hyv : y≠v := by intro he; exact hb (Or.inr (Or.inl (he ▸ hyu)))
      have hd : Dest J s v y := (dest_iff J s v y).mpr ⟨x,hyv,hy,hx,hvx,hxy⟩
      have hm : u∈pattern23 J s v := List.mem_flatMap.mpr
        ⟨y,by simp [destinations,List.mem_ofFn,hd],(mem_neighborsU J s y u).mpr ⟨hyu,hu⟩⟩
      simp only [lossCover,List.mem_append]; tauto
    · have hux : u≠x := by intro he; exact hb (Or.inr (Or.inl (he ▸ hvx)))
      have hd : Dest J s x u := (dest_iff J s x u).mpr ⟨y,hux,hu,hy,hxy,hyu⟩
      have hm : u∈pattern32 J s v := List.mem_flatMap.mpr
        ⟨x,(mem_neighborsU J s v x).mpr ⟨hvx,hx⟩,by simp [destinations,List.mem_ofFn,hd]⟩
      simp only [lossCover,List.mem_append]; tauto
    · exact False.elim (hnot ⟨hb,x,y,hx,hy,hvx,hxy,hyu⟩)

theorem local_lost_destinations_bound {n : Nat} (J : EGraph n) (s : State n)
    (hlocal : EndpointLists J s) (D E : Nat)
    (h1 : NoB1 J s D) (h2 : NoB2 J s E)
    (h3 : ∀v,Ternary s v → dest3Count J s v<E) (v : Fin n) (hv : Ternary s v) :
    (lostDestinations J s v).length≤lossBudget D E := by
  have hn : (lostDestinations J s v).Nodup := (finRange_nodup n).filter _
  have hi : (lostDestinations J s v).toFinset⊆(lossCover J s v).toFinset := by
    intro u hu
    obtain ⟨_,h⟩ := List.mem_filter.mp (List.mem_toFinset.mp hu)
    have hp : Ternary s u ∧ RouteThree J v u ∧ ¬ExactThreeH J s v u := of_decide_eq_true h
    exact List.mem_toFinset.mpr
      (local_short_routes_loss_cover J s hlocal v u hv hp.1 hp.2.1 hp.2.2)
  calc
    (lostDestinations J s v).length=(lostDestinations J s v).toFinset.card :=
      (List.toFinset_card_of_nodup hn).symm
    _≤(lossCover J s v).toFinset.card := Finset.card_le_card hi
    _≤(lossCover J s v).length := List.toFinset_card_le _
    _≤lossBudget D E := lossCover_bound J s D E h1 h2 h3 v hv

theorem local_lost_ordered_pairs_bound {n : Nat} (J : EGraph n) (s : State n)
    (hlocal : EndpointLists J s) (D E : Nat)
    (h1 : NoB1 J s D) (h2 : NoB2 J s E)
    (h3 : ∀v,Ternary s v → dest3Count J s v<E) :
    (lostOrderedPairs J s).length≤mu s*lossBudget D E := by
  have bound := flatMap_length_bound
    ((List.finRange n).filter fun v => decide (Ternary s v))
    (fun v => (lostDestinations J s v).map fun u => (v,u)) (lossBudget D E) (by
      intro v hv
      rw [List.length_map]
      exact local_lost_destinations_bound J s hlocal D E h1 h2 h3 v
        (of_decide_eq_true (List.mem_filter.mp hv).2))
  simpa only [lostOrderedPairs,mu,List.countP_eq_length_filter] using bound

theorem local_exact_pairs_from_diameter {n : Nat} (J : EGraph n) (s : State n)
    (hlocal : EndpointLists J s) (D E : Nat)
    (h1 : NoB1 J s D) (h2 : NoB2 J s E)
    (h3 : ∀v,Ternary s v → dest3Count J s v<E)
    (hd : DiameterAtMostThree (simpleOf J)) :
    mu s*mu s≤(relationPairs s (ExactThreeH J s)).card+2*mu s*(1+D*D+E+D*E) := by
  have noBad : relationPairs s (fun v u => ¬RouteThree J v u)=∅ := by
    apply Finset.eq_empty_iff_forall_not_mem.mpr
    intro p hp
    obtain ⟨_,_,_,hn⟩ := Finset.mem_filter.mp hp
    obtain ⟨path,hlen⟩ := hd p.1 p.2
    exact hn (walk_to_routeThree J path hlen)
  have allPairs := all_pairs_routable_or_not J s
  rw [noBad,Finset.card_empty,Nat.add_zero] at allPairs
  have splitPairs := routable_pairs_partition J s
  have lost := local_lost_ordered_pairs_bound J s hlocal D E h1 h2 h3
  have lostCard := List.toFinset_card_le (lostOrderedPairs J s)
  have standard := Nat.mul_le_mul_left (mu s) (lossBudget_standard_bound D E)
  nlinarith

theorem local_selected_abundance {n : Nat} (J : EGraph n) (s : State n)
    (hlocal : EndpointLists J s) (D E : Nat)
    (h1 : NoB1 J s D) (h2 : NoB2 J s E)
    (h3 : ∀v,Ternary s v → dest3Count J s v<E)
    (hd : DiameterAtMostThree (simpleOf J)) (small : 4*(1+D*D+E+D*E)≤mu s) :
    mu s*mu s≤4*(selectedPaths J s).length := by
  have old := local_exact_pairs_from_diameter J s hlocal D E h1 h2 h3 hd
  have chosen := ordered_pairs_twice J s
  have paid := Nat.mul_le_mul_left (mu s) small
  nlinarith

end SmallDiameterColoring.C65.Geometry17
