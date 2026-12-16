import SmallDiameterColoring.B2
import Mathlib.Tactic

namespace SmallDiameterColoring.D3

open Exec

-- Route discovery may use fewer edges; restrictions and propagation use G.
def RoutingSubgraph {n : Nat} (J G : EGraph n) : Prop :=
  ∀ u v, J.graph.Adj u v → G.graph.Adj u v

structure RoutingState (n : Nat) where
  ambient : EGraph n
  routing : EGraph n
  spanning : EGraph n
  routing_le : RoutingSubgraph routing ambient
  spanning_le : RoutingSubgraph spanning ambient
  lists : State n

def inducedTernary {n : Nat} (J : EGraph n) (s : State n) (u v : Fin n) : Prop :=
  Ternary s u ∧ Ternary s v ∧ J.graph.Adj u v

theorem ambient_valid_routing {n : Nat} (J G : EGraph n) (hJG : RoutingSubgraph J G)
    (s : State n) (f : Coloring n) (hf : Valid G.graph (sem s) f) :
    Valid J.graph (sem s) f := ⟨hf.1,fun u v h => hf.2 u v (hJG u v h)⟩

theorem routing_b1_progress {n : Nat} (J G : EGraph n) (hJG : RoutingSubgraph J G)
    (s : State n) (v : Fin n) (c : Color) (D : Nat)
    (he : D ≤ degreeU J s v) (hr : reject (child G s v c) = false) :
    mu (child G s v c)+D ≤ mu s := by
  apply b1_progress G s v c D _ hr
  apply he.trans
  apply List.countP_mono_left
  intro u _ hu
  have h : J.graph.Adj v u ∧ Ternary s u := of_decide_eq_true hu
  exact decide_eq_true ⟨hJG v u h.1,h.2⟩

-- Non-rejection, rather than satisfiability, supplies a remaining color.
theorem singleton_of_only {n : Nat} (s : State n) (v : Fin n) (c : Color)
    (hr : reject s = false) (honly : ∀ k, sem s v k → k=c) :
    SingletonAt (sem s) v c := by
  have hc : sem s v c := by
    by_contra hn
    have he : HasEmpty s := ⟨v,fun k hk => hn (honly k hk ▸ hk)⟩
    have ht := (reject_iff s).mpr he
    simp [hr] at ht
  exact fun k => ⟨honly k,fun he => he ▸ hc⟩

theorem binary_path_ambient_lost {n : Nat} (J G : EGraph n)
    (hJG : RoutingSubgraph J G) (s : State n) (v u x : Fin n) (c : Color)
    (hp : BinaryPath J s v u x) (hc : sem s x c)
    (hr : reject (child G s v c) = false) : ¬ Ternary (child G s v c) u := by
  obtain ⟨d,hcd,hpair⟩ := binary_other s x c hp.2.2.1 hc
  have hsat := (saturate_spec G (assigned s v c)).1
  have hn := saturated_excludes G _ hsat v x c (child_pivot_singleton G s v c hr)
    (hJG v x hp.2.2.2.1)
  have hd : SingletonAt (sem (child G s v c)) x d := by
    apply singleton_of_only _ x d hr
    intro k hk
    rcases (hpair k).mp (child_restricts G s v c x k hk) with he | he
    · exact False.elim (hn (he ▸ hk))
    · exact he
  exact saturated_no_singleton_ternary G _ hsat x u d hd (hJG x u hp.2.2.2.2)

theorem routing_b2_long_progress {n : Nat} (J G : EGraph n)
    (hJG : RoutingSubgraph J G) (s : State n) (v : Fin n) (E : Nat)
    (he : E ≤ destCount J s v)
    (hr : reject (child G s v (bestColor J s v)) = false) :
    mu (child G s v (bestColor J s v))+ceilThird E ≤ mu s := by
  have hb : mu (child G s v (bestColor J s v))+hits J s v (bestColor J s v) ≤ mu s := by
    apply count_disjoint
    · intro u _ hu
      exact decide_eq_true (fun k => child_restricts G s v _ u k
        ((of_decide_eq_true hu : Ternary _ u) k))
    · intro u _ hu
      exact decide_eq_true (witness_spec J s v u (of_decide_eq_true hu : hit J s v _ u).1).2.1
    · intro u _ hu
      have hh : hit J s v (bestColor J s v) u := of_decide_eq_true hu.2
      exact binary_path_ambient_lost J G hJG s v u _ _
        (witness_spec J s v u hh.1) hh.2 hr (of_decide_eq_true hu.1)
  have hc := (ceilThird_le_iff E _).mpr (bestColor_progress J s v E he)
  omega

theorem routing_branch_cover {n : Nat} (G : EGraph n) (s : State n)
    (v : Fin n) (c : Color) (f : Coloring n) : Valid G.graph (sem s) f ↔
    Valid G.graph (sem (shortChild G s v c)) f ∨
    Valid G.graph (sem (child G s v c)) f := b2_coverage G s v c f

theorem singleton_routing_degree_zero {n : Nat} (J G : EGraph n)
    (hJG : RoutingSubgraph J G) (s : State n) (hs : Saturated G s)
    (v : Fin n) (c : Color) (hv : SingletonAt (sem s) v c) : degreeU J s v=0 := by
  have hn : ¬0<degreeU J s v := by
    intro h
    obtain ⟨u,_,hu⟩ := List.countP_pos_iff.mp h
    have he : J.graph.Adj v u ∧ Ternary s u := of_decide_eq_true hu
    exact saturated_no_singleton_ternary G s hs v u c hv (hJG v u he.1) he.2
  omega

theorem noB1_from_enabled {n : Nat} (J G : EGraph n) (hJG : RoutingSubgraph J G)
    (s : State n) (hs : Saturated G s) (hr : reject s=false) (D : Nat) (hD : 0<D)
    (hdisabled : ∀ v, Binary s v ∨ Ternary s v → degreeU J s v<D) : NoB1 J s D := by
  intro v
  by_cases hb : Binary s v ∨ Ternary s v
  · exact hdisabled v hb
  · have ht : ¬Ternary s v := fun h => hb (Or.inr h)
    have hex : ∃ c, SingletonAt (sem s) v c := by
      by_contra hnone
      have hn : ¬(∀ c, ¬sem s v c) := by
        intro he
        have hh := (reject_iff s).mpr ⟨v,he⟩
        simp [hr] at hh
      have hbin := nonempty_nonsingleton_binary s v hn ht (fun c hc => hnone ⟨c,hc⟩)
      exact hb (Or.inl hbin)
    obtain ⟨c,hc⟩ := hex
    rw [singleton_routing_degree_zero J G hJG s hs v c hc]
    exact hD

end SmallDiameterColoring.D3
