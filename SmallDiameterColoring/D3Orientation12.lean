import SmallDiameterColoring.D3PathLoss12
import Mathlib.Data.List.Nodup

namespace SmallDiameterColoring.D3

open Exec

def activeVertices {n : Nat} (s : State n) : List (Fin n) :=
  (List.finRange n).filter fun v => decide (Ternary s v)

theorem activeVertices_length {n : Nat} (s : State n) : (activeVertices s).length=mu s :=
  List.countP_eq_length_filter.symm

theorem mem_activeVertices {n : Nat} (s : State n) (v : Fin n) :
    v∈activeVertices s ↔ Ternary s v := by simp [activeVertices,List.mem_ofFn]

theorem radiusTwo_reverse {n : Nat} (J : EGraph n) (s : State n) (v u : Fin n)
    (h : RadiusTwo J s v u) : RadiusTwo J s u v := by
  rcases h with h | h | ⟨x,hx,hvx,hxu⟩
  · exact Or.inl h.symm
  · exact Or.inr (Or.inl (J.symm h))
  · exact Or.inr (Or.inr ⟨x,hx,J.symm hxu,J.symm hvx⟩)

theorem exactThreeH_reverse {n : Nat} (J : EGraph n) (s : State n) (v u : Fin n)
    (h : ExactThreeH J s v u) : ExactThreeH J s u v := by
  obtain ⟨hn,x,y,hx,hy,hvx,hxy,hyu⟩ := h
  exact ⟨fun h => hn (radiusTwo_reverse J s u v h),y,x,hy,hx,J.symm hyu,J.symm hxy,J.symm hvx⟩

def FirstHigh {n : Nat} (J : EGraph n) (s : State n) (t : Nat) (v u : Fin n) : Prop :=
  ExactThreeH J s v u ∧ ∃ a x, Ternary s a ∧ Ternary s x ∧
    J.graph.Adj v a ∧ J.graph.Adj a x ∧ J.graph.Adj x u ∧ t≤degreeU J s a

def SomeHigh {n : Nat} (J : EGraph n) (s : State n) (t : Nat) (v u : Fin n) : Prop :=
  ExactThreeH J s v u ∧ ∃ a x, Ternary s a ∧ Ternary s x ∧
    J.graph.Adj v a ∧ J.graph.Adj a x ∧ J.graph.Adj x u ∧
    (t≤degreeU J s a ∨ t≤degreeU J s x)

instance {n : Nat} (J : EGraph n) (s : State n) (t : Nat) (v u : Fin n) :
    Decidable (FirstHigh J s t v u) := by unfold FirstHigh; infer_instance
instance {n : Nat} (J : EGraph n) (s : State n) (t : Nat) (v u : Fin n) :
    Decidable (SomeHigh J s t v u) := by unfold SomeHigh; infer_instance

theorem someHigh_orientation {n : Nat} (J : EGraph n) (s : State n) (t : Nat)
    (v u : Fin n) (h : SomeHigh J s t v u) : FirstHigh J s t v u ∨ FirstHigh J s t u v := by
  obtain ⟨he,a,x,ha,hx,hva,hax,hxu,hh⟩ := h
  rcases hh with hh | hh
  · exact Or.inl ⟨he,a,x,ha,hx,hva,hax,hxu,hh⟩
  · exact Or.inr ⟨exactThreeH_reverse J s v u he,x,a,hx,ha,J.symm hxu,J.symm hax,J.symm hva,hh⟩

def relationPairs {n : Nat} (s : State n) (R : Fin n → Fin n → Prop) [DecidableRel R] :
    Finset (Fin n × Fin n) := Finset.univ.filter fun p => Ternary s p.1 ∧ Ternary s p.2 ∧ R p.1 p.2

theorem global_orientation_half {n : Nat} (J : EGraph n) (s : State n) (t : Nat) :
    (relationPairs s (SomeHigh J s t)).card≤2*(relationPairs s (FirstHigh J s t)).card := by
  have hs : relationPairs s (SomeHigh J s t)⊆relationPairs s (FirstHigh J s t) ∪
      (relationPairs s (FirstHigh J s t)).image Prod.swap := by
    intro p hp
    obtain ⟨_,hv,hu,h⟩ := Finset.mem_filter.mp hp
    rcases someHigh_orientation J s t p.1 p.2 h with h | h
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hv,hu,h⟩)
    · apply Finset.mem_union_right
      exact Finset.mem_image.mpr ⟨(p.2,p.1),Finset.mem_filter.mpr ⟨Finset.mem_univ _,hu,hv,h⟩,by cases p; rfl⟩
  have h1 := Finset.card_le_card hs
  have h2 := Finset.card_union_le (relationPairs s (FirstHigh J s t))
    ((relationPairs s (FirstHigh J s t)).image Prod.swap)
  have h3 := Finset.card_image_le (s := relationPairs s (FirstHigh J s t)) (f := Prod.swap)
  omega

def lowNeighbors {n : Nat} (J : EGraph n) (s : State n) (d : Nat) (a : Fin n) : List (Fin n) :=
  if degreeU J s a≤d then (neighborsU J s a).filter fun b => decide (degreeU J s b≤d) else []

theorem lowNeighbors_bound {n : Nat} (J : EGraph n) (s : State n) (d : Nat) (a : Fin n) :
    (lowNeighbors J s d a).length≤d := by
  unfold lowNeighbors
  split
  · rename_i h
    exact (List.length_filter_le _ _).trans (by rwa [neighborsU_length])
  · simp

theorem mem_lowNeighbors {n : Nat} (J : EGraph n) (s : State n) (d : Nat) (a b : Fin n) :
    b∈lowNeighbors J s d a ↔ degreeU J s a≤d ∧ J.graph.Adj a b ∧ Ternary s b ∧ degreeU J s b≤d := by
  by_cases h : degreeU J s a≤d <;> simp [lowNeighbors,h,mem_neighborsU,and_assoc]

def lowEdges {n : Nat} (J : EGraph n) (s : State n) (d : Nat) : List (Fin n × Fin n) :=
  (activeVertices s).flatMap fun a => (lowNeighbors J s d a).map fun b => (a,b)

theorem lowEdges_bound {n : Nat} (J : EGraph n) (s : State n) (d : Nat) :
    (lowEdges J s d).length≤mu s*d := by
  have h := flatMap_length_bound (activeVertices s)
    (fun a => (lowNeighbors J s d a).map fun b => (a,b)) d
    (by intro a _; simpa using lowNeighbors_bound J s d a)
  simpa only [lowEdges,activeVertices_length] using h

theorem mem_lowEdges {n : Nat} (J : EGraph n) (s : State n) (d : Nat) (a b : Fin n) :
    (a,b)∈lowEdges J s d ↔
      Ternary s a ∧ degreeU J s a≤d ∧ J.graph.Adj a b ∧ Ternary s b ∧ degreeU J s b≤d := by
  simp [lowEdges,List.mem_flatMap,List.mem_map,mem_activeVertices,mem_lowNeighbors]

def lowWalks {n : Nat} (J : EGraph n) (s : State n) (d : Nat) :
    List (Fin n × Fin n × Fin n × Fin n) :=
  (lowEdges J s d).flatMap fun e => (neighborsU J s e.1).flatMap fun v =>
    (neighborsU J s e.2).map fun u => (v,e.1,e.2,u)

theorem lowWalks_bound {n : Nat} (J : EGraph n) (s : State n) (d : Nat) :
    (lowWalks J s d).length≤mu s*d^3 := by
  have h := flatMap_length_bound (lowEdges J s d)
    (fun e => (neighborsU J s e.1).flatMap fun v => (neighborsU J s e.2).map fun u => (v,e.1,e.2,u))
    (d*d) (by
      intro e he
      obtain ⟨_,ha,_,_,hb⟩ := (mem_lowEdges J s d e.1 e.2).mp he
      have h' := flatMap_length_bound (neighborsU J s e.1)
        (fun v => (neighborsU J s e.2).map fun u => (v,e.1,e.2,u)) d
        (by intro v _; simpa only [List.length_map,neighborsU_length] using hb)
      exact h'.trans (Nat.mul_le_mul_right d (by rwa [neighborsU_length])))
  have h' := Nat.mul_le_mul_right (d*d) (lowEdges_bound J s d)
  change (lowWalks J s d).length≤_ at h
  nlinarith

theorem lowWalk_mem_of_path {n : Nat} (J : EGraph n) (s : State n) (d : Nat)
    (v a x u : Fin n) (hv : Ternary s v) (ha : Ternary s a) (hx : Ternary s x)
    (hu : Ternary s u) (hva : J.graph.Adj v a) (hax : J.graph.Adj a x)
    (hxu : J.graph.Adj x u) (haLow : degreeU J s a≤d) (hxLow : degreeU J s x≤d) :
    (v,a,x,u)∈lowWalks J s d := by
  apply List.mem_flatMap.mpr
  refine ⟨(a,x),(mem_lowEdges J s d a x).mpr ⟨ha,haLow,hax,hx,hxLow⟩,?_⟩
  apply List.mem_flatMap.mpr
  exact ⟨v,(mem_neighborsU J s a v).mpr ⟨J.symm hva,hv⟩,
    List.mem_map.mpr ⟨u,(mem_neighborsU J s x u).mpr ⟨hxu,hu⟩,rfl⟩⟩

theorem noHigh_pairs_bound {n : Nat} (J : EGraph n) (s : State n) (t : Nat) :
    (relationPairs s (fun v u => ExactThreeH J s v u ∧ ¬SomeHigh J s t v u)).card≤mu s*(t-1)^3 := by
  have hs : relationPairs s (fun v u => ExactThreeH J s v u ∧ ¬SomeHigh J s t v u)⊆
      (lowWalks J s (t-1)).toFinset.image (fun p => (p.1,p.2.2.2)) := by
    intro p hp
    obtain ⟨_,hv,hu,he,hn⟩ := Finset.mem_filter.mp hp
    have hexact := he
    obtain ⟨_,a,x,ha,hx,hva,hax,hxu⟩ := he
    have haLow : degreeU J s a≤t-1 := by
      have h : ¬t≤degreeU J s a := fun h => hn ⟨hexact,a,x,ha,hx,hva,hax,hxu,Or.inl h⟩
      omega
    have hxLow : degreeU J s x≤t-1 := by
      have h : ¬t≤degreeU J s x := fun h => hn ⟨hexact,a,x,ha,hx,hva,hax,hxu,Or.inr h⟩
      omega
    refine Finset.mem_image.mpr ⟨(p.1,a,x,p.2),?_,by cases p; rfl⟩
    exact List.mem_toFinset.mpr (lowWalk_mem_of_path J s (t-1) p.1 a x p.2 hv ha hx hu hva hax hxu haLow hxLow)
  calc
    _ ≤ ((lowWalks J s (t-1)).toFinset.image (fun p => (p.1,p.2.2.2))).card := Finset.card_le_card hs
    _ ≤ (lowWalks J s (t-1)).toFinset.card := Finset.card_image_le
    _ ≤ (lowWalks J s (t-1)).length := List.toFinset_card_le _
    _ ≤ _ := lowWalks_bound J s (t-1)

theorem exact_pairs_high_or_low {n : Nat} (J : EGraph n) (s : State n) (t : Nat) :
    (relationPairs s (ExactThreeH J s)).card≤
      2*(relationPairs s (FirstHigh J s t)).card+mu s*(t-1)^3 := by
  have hs : relationPairs s (ExactThreeH J s)⊆relationPairs s (SomeHigh J s t) ∪
      relationPairs s (fun v u => ExactThreeH J s v u ∧ ¬SomeHigh J s t v u) := by
    intro p hp
    obtain ⟨_,hv,hu,he⟩ := Finset.mem_filter.mp hp
    by_cases hh : SomeHigh J s t p.1 p.2
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hv,hu,hh⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hv,hu,he,hh⟩)
  have ha := Finset.card_le_card hs
  have hb := Finset.card_union_le (relationPairs s (SomeHigh J s t))
    (relationPairs s (fun v u => ExactThreeH J s v u ∧ ¬SomeHigh J s t v u))
  have hc := global_orientation_half J s t
  have hd := noHigh_pairs_bound J s t
  omega

theorem high_degree_ceil_iff (degree : Nat) (T : ℝ) : ⌈T⌉₊≤degree ↔ T≤(degree : ℝ) := Nat.ceil_le

theorem ceil_predecessor_le (T : ℝ) (hT : 0≤T) : ((⌈T⌉₊-1 : Nat) : ℝ)≤T := by
  by_cases h : ⌈T⌉₊=0
  · simpa only [h,Nat.zero_sub,Nat.cast_zero] using hT
  · have hpos : 1≤⌈T⌉₊ := by omega
    rw [Nat.cast_sub hpos,Nat.cast_one]
    have hc := Nat.ceil_lt_add_one hT
    linarith

theorem noHigh_pairs_real_bound {n : Nat} (J : EGraph n) (s : State n) (T : ℝ) (hT : 0≤T) :
    ((relationPairs s (fun v u => ExactThreeH J s v u ∧ ¬SomeHigh J s ⌈T⌉₊ v u)).card : ℝ)
      ≤(mu s : ℝ)*T^3 := by
  have h := Nat.cast_le (α := ℝ).mpr (noHigh_pairs_bound J s ⌈T⌉₊)
  push_cast at h
  have hp := pow_le_pow_left₀ (Nat.cast_nonneg (⌈T⌉₊-1)) (ceil_predecessor_le T hT) 3
  have hm := mul_le_mul_of_nonneg_left hp (Nat.cast_nonneg (mu s))
  exact h.trans hm

theorem predecessor_parent_replace {n : Nat} (J : EGraph n) (s : State n) (t : Nat)
    (v u x b : Fin n) (he : ExactThreeH J s v u)
    (hx : Ternary s x)
    (hxu : J.graph.Adj x u) (hb : Ternary s b) (hvb : J.graph.Adj v b)
    (hbx : J.graph.Adj b x) (hhigh : t≤degreeU J s b) :
    FirstHigh J s t v u ∧ x≠v ∧ ¬J.graph.Adj v x := by
  refine ⟨⟨he,b,x,hb,hx,hvb,hbx,hxu,hhigh⟩,?_,?_⟩
  · intro h; exact he.1 (Or.inr (Or.inl (h ▸ hxu)))
  · intro h; exact he.1 (Or.inr (Or.inr ⟨x,hx,h,hxu⟩))

end SmallDiameterColoring.D3
