import SmallDiameterColoring.D3BinaryPaths12
import Mathlib.Data.Finset.Card

namespace SmallDiameterColoring.D3

open Exec

def RouteThree {n : Nat} (J : EGraph n) (v u : Fin n) : Prop :=
  u=v ∨ J.graph.Adj v u ∨ (∃ x, J.graph.Adj v x ∧ J.graph.Adj x u) ∨
    ∃ x y, J.graph.Adj v x ∧ J.graph.Adj x y ∧ J.graph.Adj y u

instance {n : Nat} (J : EGraph n) (v u : Fin n) : Decidable (RouteThree J v u) := by
  unfold RouteThree; infer_instance

def ExactThreeH {n : Nat} (J : EGraph n) (s : State n) (v u : Fin n) : Prop :=
  ¬RadiusTwo J s v u ∧ ∃ x y, Ternary s x ∧ Ternary s y ∧
    J.graph.Adj v x ∧ J.graph.Adj x y ∧ J.graph.Adj y u

instance {n : Nat} (J : EGraph n) (s : State n) (v u : Fin n) :
    Decidable (ExactThreeH J s v u) := by unfold ExactThreeH; infer_instance

def neighborsU {n : Nat} (J : EGraph n) (s : State n) (v : Fin n) : List (Fin n) :=
  (List.finRange n).filter fun u => decide (J.graph.Adj v u ∧ Ternary s u)

theorem neighborsU_length {n : Nat} (J : EGraph n) (s : State n) (v : Fin n) :
    (neighborsU J s v).length=degreeU J s v := List.countP_eq_length_filter.symm

theorem mem_neighborsU {n : Nat} (J : EGraph n) (s : State n) (v u : Fin n) :
    u∈neighborsU J s v ↔ J.graph.Adj v u ∧ Ternary s u := by
  simp [neighborsU,List.mem_ofFn]

def destinations3 {n : Nat} (J : EGraph n) (s : State n) (v : Fin n) : List (Fin n) :=
  (List.finRange n).filter fun u => decide (Dest3 J s v u)

theorem destinations3_length {n : Nat} (J : EGraph n) (s : State n) (v : Fin n) :
    (destinations3 J s v).length=dest3Count J s v := List.countP_eq_length_filter.symm

def ballTwoList {n : Nat} (J : EGraph n) (s : State n) (v : Fin n) : List (Fin n) :=
  v :: (neighborsU J s v ++ (neighborsU J s v).flatMap (neighborsU J s))

def pattern23 {n : Nat} (J : EGraph n) (s : State n) (v : Fin n) : List (Fin n) :=
  (destinations J s v).flatMap (neighborsU J s)

def pattern32 {n : Nat} (J : EGraph n) (s : State n) (v : Fin n) : List (Fin n) :=
  (neighborsU J s v).flatMap (destinations J s)

def lossCover {n : Nat} (J : EGraph n) (s : State n) (v : Fin n) : List (Fin n) :=
  ballTwoList J s v ++ destinations J s v ++ destinations3 J s v ++ pattern23 J s v ++ pattern32 J s v

theorem flatMap_length_bound {α β : Type*} (l : List α) (f : α → List β) (B : Nat)
    (hb : ∀ a∈l, (f a).length≤B) : (l.flatMap f).length≤l.length*B := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have ha := hb a (by simp)
    have ht := ih (by intro x hx; exact hb x (by simp [hx]))
    simp only [List.flatMap_cons,List.length_append,List.length_cons,Nat.add_mul,Nat.one_mul]
    omega

theorem ballTwoList_bound {n : Nat} (J : EGraph n) (s : State n) (D : Nat)
    (h1 : NoB1 J s D) (v : Fin n) : (ballTwoList J s v).length≤1+D+D*D := by
  have hv : (neighborsU J s v).length≤D := (neighborsU_length J s v).le.trans (h1 v).le
  have hf := flatMap_length_bound (neighborsU J s v) (neighborsU J s) D
    (by intro x _; rw [neighborsU_length]; exact (h1 x).le)
  have hm := Nat.mul_le_mul_right D hv
  simp only [ballTwoList,List.length_cons,List.length_append]
  omega

theorem pattern2_bound {n : Nat} (J : EGraph n) (s : State n) (E : Nat)
    (h2 : NoB2 J s E) (v : Fin n) (hv : Ternary s v) :
    (destinations J s v).length<E := by rw [destinations_length]; exact h2 v hv

theorem pattern22_bound {n : Nat} (J : EGraph n) (s : State n) (E : Nat)
    (h3 : ∀ v, Ternary s v → dest3Count J s v<E) (v : Fin n) (hv : Ternary s v) :
    (destinations3 J s v).length<E := by rw [destinations3_length]; exact h3 v hv

theorem pattern23_bound {n : Nat} (J : EGraph n) (s : State n) (D E : Nat)
    (h1 : NoB1 J s D) (h2 : NoB2 J s E) (v : Fin n) (hv : Ternary s v) :
    (pattern23 J s v).length≤E*D := by
  have hf := flatMap_length_bound (destinations J s v) (neighborsU J s) D
    (by intro x _; rw [neighborsU_length]; exact (h1 x).le)
  exact hf.trans (Nat.mul_le_mul_right D (pattern2_bound J s E h2 v hv).le)

theorem pattern32_bound {n : Nat} (J : EGraph n) (s : State n) (D E : Nat)
    (h1 : NoB1 J s D) (h2 : NoB2 J s E) (v : Fin n) :
    (pattern32 J s v).length≤D*E := by
  have hf := flatMap_length_bound (neighborsU J s v) (destinations J s) E (by
    intro x hx
    exact (pattern2_bound J s E h2 x ((mem_neighborsU J s v x).mp hx).2).le)
  exact hf.trans (Nat.mul_le_mul_right E (by rw [neighborsU_length]; exact (h1 v).le))

theorem adjacent_endpoint_binary_or_ternary {n : Nat} (J G : EGraph n)
    (hJG : RoutingSubgraph J G) (s : State n) (hs : Saturated G s) (hr : reject s=false)
    (v x : Fin n) (hv : Ternary s v) (hx : J.graph.Adj v x) : Binary s x ∨ Ternary s x := by
  by_cases ht : Ternary s x
  · exact Or.inr ht
  · left
    apply nonempty_nonsingleton_binary s x
    · intro he
      have hh := (reject_iff s).mpr ⟨x,he⟩
      simp [hr] at hh
    · exact ht
    · intro c hc
      exact saturated_no_singleton_ternary G s hs x v c hc (G.symm (hJG v x hx)) hv

theorem radiusTwo_in_cover {n : Nat} (J : EGraph n) (s : State n) (v u : Fin n)
    (hu : Ternary s u) (hb : RadiusTwo J s v u) : u∈ballTwoList J s v := by
  rcases hb with he | he | ⟨x,hx,hvx,hxu⟩
  · simp [ballTwoList,he]
  · exact List.mem_cons_of_mem _ (List.mem_append_left _ ((mem_neighborsU J s v u).mpr ⟨he,hu⟩))
  · apply List.mem_cons_of_mem
    apply List.mem_append_right
    exact List.mem_flatMap.mpr ⟨x,(mem_neighborsU J s v x).mpr ⟨hvx,hx⟩,
      (mem_neighborsU J s x u).mpr ⟨hxu,hu⟩⟩

theorem short_routes_loss_cover {n : Nat} (J G : EGraph n) (hJG : RoutingSubgraph J G)
    (s : State n) (hs : Saturated G s) (hr : reject s=false) (v u : Fin n)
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
  · rcases adjacent_endpoint_binary_or_ternary J G hJG s hs hr v x hv hvx with hx | hx
    · have hd : Dest J s v u := (dest_iff J s v u).mpr ⟨x,huv,hu,hx,hvx,hxu⟩
      have hm : u∈destinations J s v := by simp [destinations,List.mem_ofFn,hd]
      simp only [lossCover,List.mem_append]; tauto
    · exact False.elim (hb (Or.inr (Or.inr ⟨x,hx,hvx,hxu⟩)))
  · have hcx := adjacent_endpoint_binary_or_ternary J G hJG s hs hr v x hv hvx
    have hcy := adjacent_endpoint_binary_or_ternary J G hJG s hs hr u y hu (J.symm hyu)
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

def lossBudget (D E : Nat) := 1+D+D*D+2*E+2*(D*E)

theorem lossCover_bound {n : Nat} (J : EGraph n) (s : State n) (D E : Nat)
    (h1 : NoB1 J s D) (h2 : NoB2 J s E)
    (h3 : ∀ v, Ternary s v → dest3Count J s v<E) (v : Fin n) (hv : Ternary s v) :
    (lossCover J s v).length≤lossBudget D E := by
  have ha := ballTwoList_bound J s D h1 v
  have hb := (pattern2_bound J s E h2 v hv).le
  have hc := (pattern22_bound J s E h3 v hv).le
  have hd := pattern23_bound J s D E h1 h2 v hv
  rw [Nat.mul_comm E D] at hd
  have he := pattern32_bound J s D E h1 h2 v
  simp only [lossCover,List.length_append,lossBudget]
  omega

def lostDestinations {n : Nat} (J : EGraph n) (s : State n) (v : Fin n) : List (Fin n) :=
  (List.finRange n).filter fun u => decide (Ternary s u ∧ RouteThree J v u ∧ ¬ExactThreeH J s v u)

theorem lost_destinations_bound {n : Nat} (J G : EGraph n) (hJG : RoutingSubgraph J G)
    (s : State n) (hs : Saturated G s) (hr : reject s=false) (D E : Nat)
    (h1 : NoB1 J s D) (h2 : NoB2 J s E)
    (h3 : ∀ v, Ternary s v → dest3Count J s v<E) (v : Fin n) (hv : Ternary s v) :
    (lostDestinations J s v).length≤lossBudget D E := by
  have hn : (lostDestinations J s v).Nodup := (finRange_nodup n).filter _
  have hi : (lostDestinations J s v).toFinset⊆(lossCover J s v).toFinset := by
    intro u hu
    have hm := List.mem_toFinset.mp hu
    obtain ⟨_,h⟩ := List.mem_filter.mp hm
    have hp : Ternary s u ∧ RouteThree J v u ∧ ¬ExactThreeH J s v u := of_decide_eq_true h
    exact List.mem_toFinset.mpr (short_routes_loss_cover J G hJG s hs hr v u hv hp.1 hp.2.1 hp.2.2)
  calc
    (lostDestinations J s v).length = (lostDestinations J s v).toFinset.card :=
      (List.toFinset_card_of_nodup hn).symm
    _ ≤ (lossCover J s v).toFinset.card := Finset.card_le_card hi
    _ ≤ (lossCover J s v).length := List.toFinset_card_le _
    _ ≤ lossBudget D E := lossCover_bound J s D E h1 h2 h3 v hv

def lostOrderedPairs {n : Nat} (J : EGraph n) (s : State n) : List (Fin n × Fin n) :=
  ((List.finRange n).filter fun v => decide (Ternary s v)).flatMap fun v =>
    (lostDestinations J s v).map fun u => (v,u)

theorem lost_ordered_pairs_bound {n : Nat} (J G : EGraph n) (hJG : RoutingSubgraph J G)
    (s : State n) (hs : Saturated G s) (hr : reject s=false) (D E : Nat)
    (h1 : NoB1 J s D) (h2 : NoB2 J s E)
    (h3 : ∀ v, Ternary s v → dest3Count J s v<E) :
    (lostOrderedPairs J s).length≤mu s*lossBudget D E := by
  have h := flatMap_length_bound
    ((List.finRange n).filter fun v => decide (Ternary s v))
    (fun v => (lostDestinations J s v).map fun u => (v,u)) (lossBudget D E) (by
      intro v hv
      rw [List.length_map]
      exact lost_destinations_bound J G hJG s hs hr D E h1 h2 h3 v
        (of_decide_eq_true (List.mem_filter.mp hv).2))
  simpa only [lostOrderedPairs,mu,List.countP_eq_length_filter] using h

theorem mem_lost_ordered_pairs {n : Nat} (J : EGraph n) (s : State n) (v u : Fin n) :
    (v,u)∈lostOrderedPairs J s ↔
      Ternary s v ∧ Ternary s u ∧ RouteThree J v u ∧ ¬ExactThreeH J s v u := by
  simp [lostOrderedPairs,lostDestinations,List.mem_ofFn]

theorem lossBudget_standard_bound (D E : Nat) :
    lossBudget D E≤2*(1+D*D+E+D*E) := by
  unfold lossBudget
  cases D <;> nlinarith

theorem lost_distinct_pairs_standard_bound {n : Nat} (J G : EGraph n)
    (hJG : RoutingSubgraph J G) (s : State n) (hs : Saturated G s) (hr : reject s=false)
    (D E : Nat) (hD : 0<D)
    (h1 : ∀ v, Binary s v ∨ Ternary s v → degreeU J s v<D) (h2 : NoB2 J s E)
    (h3 : ∀ v, Ternary s v → dest3Count J s v<E) :
    (lostOrderedPairs J s).toFinset.card≤2*mu s*(1+D*D+E+D*E) := by
  have hb := lost_ordered_pairs_bound J G hJG s hs hr D E
    (noB1_from_enabled J G hJG s hs hr D hD h1) h2 h3
  have hc := List.toFinset_card_le (lostOrderedPairs J s)
  have hd := Nat.mul_le_mul_left (mu s) (lossBudget_standard_bound D E)
  nlinarith

end SmallDiameterColoring.D3
