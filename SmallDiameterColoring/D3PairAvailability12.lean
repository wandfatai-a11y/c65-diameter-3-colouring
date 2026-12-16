import SmallDiameterColoring.D3Orientation12
import SmallDiameterColoring.D3Quotient12

namespace SmallDiameterColoring.D3

open Exec

theorem all_ternary_pairs_card {n : Nat} (s : State n) :
    (relationPairs s (fun _ _ => True)).card=mu s*mu s := by
  have he : relationPairs s (fun _ _ => True)=
      (activeVertices s).toFinset.product (activeVertices s).toFinset := by
    ext p
    rcases p with ⟨v,u⟩
    simp [relationPairs,mem_activeVertices]
  have hc : (activeVertices s).toFinset.card=mu s :=
    (List.toFinset_card_of_nodup ((finRange_nodup n).filter _)).trans (activeVertices_length s)
  rw [he,Finset.product_eq_sprod,Finset.card_product,hc]

theorem routable_pairs_partition {n : Nat} (J : EGraph n) (s : State n) :
    (relationPairs s (RouteThree J)).card≤(relationPairs s (ExactThreeH J s)).card+
      (lostOrderedPairs J s).toFinset.card := by
  have hs : relationPairs s (RouteThree J)⊆relationPairs s (ExactThreeH J s) ∪
      (lostOrderedPairs J s).toFinset := by
    intro p hp
    obtain ⟨_,hv,hu,hr⟩ := Finset.mem_filter.mp hp
    by_cases he : ExactThreeH J s p.1 p.2
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hv,hu,he⟩)
    · apply Finset.mem_union_right
      exact List.mem_toFinset.mpr ((mem_lost_ordered_pairs J s p.1 p.2).mpr ⟨hv,hu,hr,he⟩)
  exact (Finset.card_le_card hs).trans (Finset.card_union_le _ _)

theorem all_pairs_routable_or_not {n : Nat} (J : EGraph n) (s : State n) :
    mu s*mu s≤(relationPairs s (RouteThree J)).card+
      (relationPairs s (fun v u => ¬RouteThree J v u)).card := by
  have hs : relationPairs s (fun _ _ => True)⊆relationPairs s (RouteThree J) ∪
      relationPairs s (fun v u => ¬RouteThree J v u) := by
    intro p hp
    obtain ⟨_,hv,hu,_⟩ := Finset.mem_filter.mp hp
    by_cases hr : RouteThree J p.1 p.2
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hv,hu,hr⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hv,hu,hr⟩)
  have hc := (Finset.card_le_card hs).trans (Finset.card_union_le _ _)
  rwa [all_ternary_pairs_card] at hc

theorem unroutable_pairs_induced_monotone {n : Nat} (F : EGraph n) (initial current : State n)
    (hL : Restricts (sem current) (sem initial)) :
    (relationPairs current (fun v u => ¬RouteThree F v u)).card≤
      (relationPairs initial (fun v u => ¬RouteThree F v u)).card := by
  apply Finset.card_le_card
  intro p hp
  obtain ⟨_,hv,hu,hn⟩ := Finset.mem_filter.mp hp
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,fun c => hL p.1 c (hv c),
    fun c => hL p.2 c (hu c),hn⟩

theorem unroutable_pairs_are_distinct {n : Nat} (J : EGraph n) (s : State n)
    (v u : Fin n) (h : (v,u)∈relationPairs s (fun v u => ¬RouteThree J v u)) : v≠u := by
  have hn := (Finset.mem_filter.mp h).2.2.2
  intro he
  exact hn (Or.inl he.symm)

theorem variants_AB_finite_exact_pairs {n : Nat} (J G : EGraph n)
    (hJG : RoutingSubgraph J G) (s : State n) (hs : Saturated G s) (hr : reject s=false)
    (D E : Nat) (hD : 0<D) (h1 : ∀ v, Binary s v ∨ Ternary s v → degreeU J s v<D)
    (h2 : NoB2 J s E) (h3 : ∀ v, Ternary s v → dest3Count J s v<E)
    (hroute : ∀ v u, Ternary s v → Ternary s u → RouteThree J v u) :
    mu s*mu s≤(relationPairs s (ExactThreeH J s)).card+2*mu s*(1+D*D+E+D*E) := by
  have hn : relationPairs s (fun v u => ¬RouteThree J v u)=∅ := by
    apply Finset.eq_empty_iff_forall_not_mem.mpr
    intro p hp
    obtain ⟨_,hv,hu,hn⟩ := Finset.mem_filter.mp hp
    exact hn (hroute p.1 p.2 hv hu)
  have ha := all_pairs_routable_or_not J s
  rw [hn,Finset.card_empty,Nat.add_zero] at ha
  have hb := routable_pairs_partition J s
  have hc := lost_distinct_pairs_standard_bound J G hJG s hs hr D E hD h1 h2 h3
  omega

theorem variant_F_finite_exact_pairs {n : Nat} (F G : EGraph n)
    (hFG : RoutingSubgraph F G) (initial current : State n)
    (hL : Restricts (sem current) (sem initial)) (hs : Saturated G current) (hr : reject current=false)
    (D E B : Nat) (hD : 0<D)
    (h1 : ∀ v, Binary current v ∨ Ternary current v → degreeU F current v<D)
    (h2 : NoB2 F current E) (h3 : ∀ v, Ternary current v → dest3Count F current v<E)
    (hB : (relationPairs initial (fun v u => ¬RouteThree F v u)).card≤B) :
    mu current*mu current≤(relationPairs current (ExactThreeH F current)).card+
      2*mu current*(1+D*D+E+D*E)+B := by
  have ha := all_pairs_routable_or_not F current
  have hb := routable_pairs_partition F current
  have hc := lost_distinct_pairs_standard_bound F G hFG current hs hr D E hD h1 h2 h3
  have hd := (unroutable_pairs_induced_monotone F initial current hL).trans hB
  omega

theorem hereditary_finite_exact_pairs {n : Nat} (F G : EGraph n)
    (hFG : RoutingSubgraph F G) (s : State n) (hs : Saturated G s) (hr : reject s=false)
    (D E : Nat) (hD : 0<D) (h1 : ∀ v, Binary s v ∨ Ternary s v → degreeU F s v<D)
    (h2 : NoB2 F s E) (h3 : ∀ v, Ternary s v → dest3Count F s v<E)
    (δ : ℝ) (hroute : δ*(mu s : ℝ)^2≤((relationPairs s (RouteThree F)).card : ℝ)) :
    δ*(mu s : ℝ)^2≤((relationPairs s (ExactThreeH F s)).card : ℝ)+
      (2*mu s*(1+D*D+E+D*E) : Nat) := by
  have ha := routable_pairs_partition F s
  have hb := lost_distinct_pairs_standard_bound F G hFG s hs hr D E hD h1 h2 h3
  have hc : (relationPairs s (RouteThree F)).card≤
      (relationPairs s (ExactThreeH F s)).card+2*mu s*(1+D*D+E+D*E) := by omega
  have hd := Nat.cast_le (α := ℝ).mpr hc
  push_cast at hd
  push_cast
  exact hroute.trans hd

def HereditaryRoutes {n : Nat} (F : EGraph n) (initial : State n) (δ : ℝ) (R0 : Nat) : Prop :=
  ∀ U : Finset (Fin n), U⊆(activeVertices initial).toFinset → R0≤U.card →
    δ*(U.card : ℝ)^2≤(((U.product U).filter fun p => p.1≠p.2 ∧ RouteThree F p.1 p.2).card : ℝ)

theorem hereditary_routes_current {n : Nat} (F : EGraph n) (initial current : State n)
    (hL : Restricts (sem current) (sem initial)) (δ : ℝ) (R0 : Nat)
    (hh : HereditaryRoutes F initial δ R0) (hR : R0≤mu current) :
    δ*(mu current : ℝ)^2≤((relationPairs current (RouteThree F)).card : ℝ) := by
  let U := (activeVertices current).toFinset
  have hc : U.card=mu current :=
    (List.toFinset_card_of_nodup ((finRange_nodup n).filter _)).trans (activeVertices_length current)
  have hs : U⊆(activeVertices initial).toFinset := by
    intro v hv
    have ht := (mem_activeVertices current v).mp (List.mem_toFinset.mp hv)
    exact List.mem_toFinset.mpr ((mem_activeVertices initial v).mpr (fun c => hL v c (ht c)))
  have ha := hh U hs (by rwa [hc])
  have hi : (U.product U).filter (fun p => p.1≠p.2 ∧ RouteThree F p.1 p.2)⊆
      relationPairs current (RouteThree F) := by
    intro p hp
    obtain ⟨hp,hne,hr⟩ := Finset.mem_filter.mp hp
    obtain ⟨hv,hu⟩ := Finset.mem_product.mp hp
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (mem_activeVertices current p.1).mp (List.mem_toFinset.mp hv),
      (mem_activeVertices current p.2).mp (List.mem_toFinset.mp hu),hr⟩
  rw [hc] at ha
  exact ha.trans (Nat.cast_le.mpr (Finset.card_le_card hi))

theorem variant_hereditary_exact_pairs {n : Nat} (F G : EGraph n)
    (hFG : RoutingSubgraph F G) (initial current : State n) (hL : Restricts (sem current) (sem initial))
    (hs : Saturated G current) (hr : reject current=false) (D E : Nat) (hD : 0<D)
    (h1 : ∀ v, Binary current v ∨ Ternary current v → degreeU F current v<D)
    (h2 : NoB2 F current E) (h3 : ∀ v, Ternary current v → dest3Count F current v<E)
    (δ : ℝ) (R0 : Nat) (hh : HereditaryRoutes F initial δ R0) (hR : R0≤mu current) :
    δ*(mu current : ℝ)^2≤((relationPairs current (ExactThreeH F current)).card : ℝ)+
      (2*mu current*(1+D*D+E+D*E) : Nat) :=
  hereditary_finite_exact_pairs F G hFG current hs hr D E hD h1 h2 h3 δ
    (hereditary_routes_current F initial current hL δ R0 hh hR)

theorem walk_to_routeThree {n : Nat} (J : EGraph n) {v u : Fin n}
    (p : (simpleOf J).Walk v u) (hp : p.length≤3) : RouteThree J v u := by
  cases p with
  | nil => exact Or.inl rfl
  | cons h1 p =>
    cases p with
    | nil => exact Or.inr (Or.inl h1)
    | cons h2 p =>
      cases p with
      | nil => exact Or.inr (Or.inr (Or.inl ⟨_,h1,h2⟩))
      | cons h3 p =>
        cases p with
        | nil => exact Or.inr (Or.inr (Or.inr ⟨_,_,h1,h2,h3⟩))
        | cons h4 p => simp only [SimpleGraph.Walk.length_cons] at hp; omega

theorem variants_AB_from_diameter {n : Nat} (J G : EGraph n)
    (hJG : RoutingSubgraph J G) (s : State n) (hs : Saturated G s) (hr : reject s=false)
    (D E : Nat) (hD : 0<D) (h1 : ∀ v, Binary s v ∨ Ternary s v → degreeU J s v<D)
    (h2 : NoB2 J s E) (h3 : ∀ v, Ternary s v → dest3Count J s v<E)
    (hd : DiameterAtMostThree (simpleOf J)) :
    mu s*mu s≤(relationPairs s (ExactThreeH J s)).card+2*mu s*(1+D*D+E+D*E) := by
  apply variants_AB_finite_exact_pairs J G hJG s hs hr D E hD h1 h2 h3
  intro v u _ _
  obtain ⟨p,hp⟩ := hd v u
  exact walk_to_routeThree J p hp

theorem routeThree_to_walk {n : Nat} (J : EGraph n) (v u : Fin n) (h : RouteThree J v u) :
    ∃ p : (simpleOf J).Walk v u, p.length≤3 := by
  rcases h with he | he | ⟨x,hvx,hxu⟩ | ⟨x,y,hvx,hxy,hyu⟩
  · subst u; exact ⟨.nil,by simp⟩
  · exact ⟨.cons he .nil,by simp⟩
  · exact ⟨.cons hvx (.cons hxu .nil),by simp⟩
  · exact ⟨.cons hvx (.cons hxy (.cons hyu .nil)),by simp⟩

def residualGraph {n : Nat} (J : EGraph n) (s : State n) :
    SimpleGraph {v : Fin n // Ternary s v} := (simpleOf J).comap Subtype.val

theorem residual_short_walk_radiusTwo {n : Nat} (J : EGraph n) (s : State n)
    {v u : {v : Fin n // Ternary s v}} (p : (residualGraph J s).Walk v u)
    (hp : p.length≤2) : RadiusTwo J s v.val u.val := by
  cases p with
  | nil => exact Or.inl rfl
  | @cons a x b h1 p =>
    cases p with
    | nil => exact Or.inr (Or.inl h1)
    | cons h2 p =>
      cases p with
      | nil => exact Or.inr (Or.inr ⟨x.val,x.property,h1,h2⟩)
      | cons h3 p => simp only [SimpleGraph.Walk.length_cons] at hp; omega

theorem exactThreeH_shortest_walk {n : Nat} (J : EGraph n) (s : State n) (v u : Fin n)
    (hv : Ternary s v) (hu : Ternary s u) (he : ExactThreeH J s v u) :
    (∃ p : (residualGraph J s).Walk ⟨v,hv⟩ ⟨u,hu⟩, p.length=3) ∧
    ¬∃ p : (residualGraph J s).Walk ⟨v,hv⟩ ⟨u,hu⟩, p.length≤2 := by
  obtain ⟨hn,x,y,hx,hy,hvx,hxy,hyu⟩ := he
  constructor
  · have h1 : (residualGraph J s).Adj ⟨v,hv⟩ ⟨x,hx⟩ := hvx
    have h2 : (residualGraph J s).Adj ⟨x,hx⟩ ⟨y,hy⟩ := hxy
    have h3 : (residualGraph J s).Adj ⟨y,hy⟩ ⟨u,hu⟩ := hyu
    exact ⟨.cons h1 (.cons h2 (.cons h3 .nil)),by simp⟩
  · rintro ⟨p,hp⟩
    exact hn (residual_short_walk_radiusTwo J s p hp)

end SmallDiameterColoring.D3
