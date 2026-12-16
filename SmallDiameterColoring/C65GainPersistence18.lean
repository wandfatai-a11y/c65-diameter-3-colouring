import SmallDiameterColoring.C65GainClosure17
import SmallDiameterColoring.C65Persistence17
import SmallDiameterColoring.C65TargetLoads17
import SmallDiameterColoring.C65Survival17

namespace SmallDiameterColoring.D3C65.Gain.Phase18
open Exec D3
open Persistence

def samplePin {n : Nat} (I : Instance n) (seeds : List (Fin n))
    (guess : Fin n → Color) : Instance n :=
  restrict I (fun u c => decide (u∉seeds ∨ c=guess u))

def sampleChild {n : Nat} (I : Instance n) (seeds : List (Fin n))
    (guess : Fin n → Color) : Instance n := close (samplePin I seeds guess)

theorem samplePin_models {n : Nat} (I : Instance n) (seeds : List (Fin n))
    (guess f : Fin n → Color) :
    Models (samplePin I seeds guess) f ↔ Models I f ∧ ∀u∈seeds,f u=guess u := by
  constructor
  · intro h
    refine ⟨⟨fun u => (Finset.mem_filter.mp (h.1 u)).1,h.2⟩,?_⟩
    intro u hu
    exact (of_decide_eq_true (Finset.mem_filter.mp (h.1 u)).2).resolve_left (not_not_intro hu)
  · rintro ⟨h,eq⟩
    refine ⟨fun u => Finset.mem_filter.mpr ⟨h.1 u,?_⟩,h.2⟩
    exact decide_eq_true (by by_cases hu : u∈seeds; exact Or.inr (eq u hu); exact Or.inl hu)

theorem sampleChild_models {n : Nat} (I : Instance n) (seeds : List (Fin n))
    (guess f : Fin n → Color) :
    Models (sampleChild I seeds guess) f ↔ Models I f ∧ ∀u∈seeds,f u=guess u :=
  ((close_spec _).2.1 f).trans (samplePin_models I seeds guess f)

theorem sample_restricts {n : Nat} (I J : Instance n)
    (seeds : List (Fin n)) (guess : Fin n → Color)
    (shrinks : ∀u,J.dom u⊆(samplePin I seeds guess).dom u) :
    Restricts (sem (encodedState J)) (sem (encodedState I)) := by
  intro u c hc
  exact (encodedState_sem I u c).mpr ((restrict_dom_subset I _ u)
    (shrinks u ((encodedState_sem J u c).mp hc)))

theorem sample_singleton {n : Nat} (I J : Instance n)
    (seeds : List (Fin n)) (guess : Fin n → Color)
    (shrinks : ∀u,J.dom u⊆(samplePin I seeds guess).dom u)
    (hne : ∀u,(J.dom u).Nonempty) (x : Fin n) (hx : x∈seeds) :
    J.dom x={guess x} := by
  have only : ∀c∈J.dom x,c=guess x := by
    intro c hc
    exact (of_decide_eq_true (Finset.mem_filter.mp (shrinks x hc)).2).resolve_left (not_not_intro hx)
  obtain ⟨c,hc⟩ := hne x
  have mem : guess x∈J.dom x := (only c hc) ▸ hc
  ext d
  exact ⟨fun hd => Finset.mem_singleton.mpr (only d hd),
    fun hd => (Finset.mem_singleton.mp hd) ▸ mem⟩

theorem same_shadow {n : Nat} (I J : Instance n) (tables : J.forbidden=I.forbidden) :
    shadowGraph J=shadowGraph I := by
  cases I; cases J; cases tables; rfl

theorem marked_first_binary {n : Nat} (I J : Instance n)
    (seeds : List (Fin n)) (guess : Fin n → Color)
    (shrinks : ∀u,J.dom u⊆(samplePin I seeds guess).dom u)
    (tables : J.forbidden=I.forbidden) (closed : Closed J)
    (hne : ∀u,(J.dom u).Nonempty)
    (v a : Fin n) (hv : Ternary (encodedState J) v)
    (edge : (shadowGraph I).graph.Adj v a)
    (marked : ∃x∈seeds,(shadowGraph I).graph.Adj x a) :
    Binary (encodedState J) a := by
  have endpoints :=  gain_closed_endpoint_lists J closed hne
  rw [same_shadow I J tables] at endpoints
  obtain ⟨x,hx,ha⟩ := marked
  obtain ⟨_,g,hg⟩ := (shadowGraph_adj I x a).mp ha
  have hg' : StrongWitness (J.forbidden x a) g := by simpa only [tables] using hg
  have notFull : ¬Ternary (encodedState J) a := by
    intro full
    exact closed_no_singleton_ternary J closed x a (guess x)
      (sample_singleton I J seeds guess shrinks hne x hx)
      ((encodedState_ternary J a).mp full) g hg'
  exact (endpoints v a hv edge).resolve_right notFull

theorem marked_live_route {n : Nat} (I J : Instance n)
    (seeds : List (Fin n)) (guess : Fin n → Color)
    (shrinks : ∀u,J.dom u⊆(samplePin I seeds guess).dom u)
    (tables : J.forbidden=I.forbidden) (closed : Closed J)
    (hne : ∀u,(J.dom u).Nonempty)
    (v a b w : Fin n) (hv : Ternary (encodedState J) v)
    (hw : Ternary (encodedState J) w) (hvb : v≠b) (hvw : v≠w)
    (hva : (shadowGraph I).graph.Adj v a) (hab : (shadowGraph I).graph.Adj a b)
    (hbw : (shadowGraph I).graph.Adj b w)
    (marked : ∃x∈seeds,(shadowGraph I).graph.Adj x a) :
    Dest (shadowGraph I) (encodedState J) v (currentTarget (encodedState J) b w) ∨
    Dest3 (shadowGraph I) (encodedState J) v (currentTarget (encodedState J) b w) := by
  have ha := marked_first_binary I J seeds guess shrinks tables closed hne v a hv hva marked
  by_cases hb : Ternary (encodedState J) b
  · left
    simp only [currentTarget,hb,if_true]
    exact (dest_iff _ _ _ _).mpr ⟨a,hvb.symm,hb,ha,hva,hab⟩
  · right
    have endpoints :=  gain_closed_endpoint_lists J closed hne
    rw [same_shadow I J tables] at endpoints
    have binaryB := (endpoints w b hw ((shadowGraph I).symm hbw)).resolve_right hb
    simp only [currentTarget,hb,if_false]
    exact ⟨a,b,hvw.symm,hv,hw,ha,binaryB,hva,hab,hbw⟩

theorem encoded_active {n : Nat} (I : Instance n) :
    Survival.activeSet (encodedState I)=ternarySet I := by
  ext u
  simp only [Survival.activeSet,List.mem_toFinset,mem_activeVertices,ternarySet,
    Finset.mem_filter,Finset.mem_univ,true_and,encodedState_ternary]

theorem shortChild_progress {n : Nat} (I : Instance n) (v : Fin n) (c : Color)
    (full : I.dom v=Finset.univ) :
    (ternarySet (shortChild I v c)).card+1≤(ternarySet I).card := by
  have subset : ternarySet (shortChild I v c)⊆ternarySet I := by
    intro u hu
    have h := (Finset.mem_filter.mp hu).2
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _,Finset.Subset.antisymm (Finset.subset_univ _) ?_⟩
    rw [←h]
    exact ((close_spec _).2.2.1 u).trans (restrict_dom_subset I _ u)
  have lost : v∉ternarySet (shortChild I v c) := by
    intro hv
    have hc : c∈(shortChild I v c).dom v := by simp [(Finset.mem_filter.mp hv).2]
    have h := (close_spec (erase I v c)).2.2.1 v hc
    have bad : v≠v ∨ c≠c := of_decide_eq_true (Finset.mem_filter.mp h).2
    simp at bad
  have strict : ternarySet (shortChild I v c) ⊂ ternarySet I :=
    Finset.ssubset_iff_subset_ne.mpr ⟨subset,by
      intro eq
      exact lost (eq.symm ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _,full⟩)⟩
  exact Finset.card_lt_card strict

end SmallDiameterColoring.D3C65.Gain.Phase18
