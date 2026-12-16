import SmallDiameterColoring.D3Routing12

namespace SmallDiameterColoring.D3

open Exec

-- Includes equal lists (e=c) and different lists (e≠c).
theorem binary_pair_chain (a b p q : Color) (hab : a≠b) (hpq : p≠q) :
    ∃ c d e : Color, c≠d ∧ d≠e ∧
      (∀ k, (k=a ∨ k=b) ↔ (k=c ∨ k=d)) ∧
      (∀ k, (k=p ∨ k=q) ↔ (k=d ∨ k=e)) := by
  fin_cases a <;> fin_cases b <;> fin_cases p <;> fin_cases q <;>
    norm_num at hab hpq ⊢ <;> decide

def Favorable {n : Nat} (s : State n) (x y : Fin n) (c : Color) : Prop :=
  ∃ d e : Color, c≠d ∧ d≠e ∧
    (∀ k, sem s x k ↔ k=c ∨ k=d) ∧ (∀ k, sem s y k ↔ k=d ∨ k=e)

instance {n : Nat} (s : State n) (x y : Fin n) (c : Color) :
    Decidable (Favorable s x y c) := by unfold Favorable; infer_instance

theorem favorable_exists {n : Nat} (s : State n) (x y : Fin n)
    (hx : Binary s x) (hy : Binary s y) : ∃ c, Favorable s x y c := by
  obtain ⟨a,b,hab,ha⟩ := hx
  obtain ⟨p,q,hpq,hp⟩ := hy
  obtain ⟨c,d,e,hcd,hde,hx,hy⟩ := binary_pair_chain a b p q hab hpq
  exact ⟨c,d,e,hcd,hde,fun k => (ha k).trans (hx k),fun k => (hp k).trans (hy k)⟩

theorem identical_lists_chain {n : Nat} (s : State n) (x y : Fin n)
    (a b : Color) (hab : a≠b)
    (hx : ∀ k, sem s x k ↔ k=a ∨ k=b) (hy : ∀ k, sem s y k ↔ k=a ∨ k=b) :
    Favorable s x y a := by
  exact ⟨b,a,hab,Ne.symm hab,hx,fun k => (hy k).trans or_comm⟩

theorem favorable_different_exclusive {n : Nat} (s : State n) (x y : Fin n)
    (hx : Binary s x) (hy : Binary s y) (hdiff : ¬∀ k, sem s x k ↔ sem s y k) :
    ∃ c, Favorable s x y c ∧ sem s x c ∧ ¬sem s y c := by
  obtain ⟨c,d,e,hcd,hde,ha,hb⟩ := favorable_exists s x y hx hy
  have hce : c≠e := by
    intro he
    apply hdiff
    intro k
    rw [ha,hb,←he]
    exact or_comm
  exact ⟨c,⟨d,e,hcd,hde,ha,hb⟩,(ha c).mpr (Or.inl rfl),
    fun h => ((hb c).mp h).elim hcd hce⟩

theorem different_lists_chain {n : Nat} (s : State n) (x y : Fin n)
    (c d e : Color) (hcd : c≠d) (hde : d≠e) (hce : c≠e)
    (hx : ∀ k, sem s x k ↔ k=c ∨ k=d) (hy : ∀ k, sem s y k ↔ k=d ∨ k=e) :
    Favorable s x y c ∧ sem s x c ∧ ¬sem s y c := by
  exact ⟨⟨d,e,hcd,hde,hx,hy⟩,(hx c).mpr (Or.inl rfl),
    fun h => ((hy c).mp h).elim hcd hce⟩

def Binary3Path {n : Nat} (J : EGraph n) (s : State n) (v u x y : Fin n) : Prop :=
  u≠v ∧ Ternary s v ∧ Ternary s u ∧ Binary s x ∧ Binary s y ∧
    J.graph.Adj v x ∧ J.graph.Adj x y ∧ J.graph.Adj y u

instance {n : Nat} (J : EGraph n) (s : State n) (v u x y : Fin n) :
    Decidable (Binary3Path J s v u x y) := by unfold Binary3Path; infer_instance

def Dest3 {n : Nat} (J : EGraph n) (s : State n) (v u : Fin n) : Prop :=
  ∃ x y, Binary3Path J s v u x y

instance {n : Nat} (J : EGraph n) (s : State n) (v u : Fin n) :
    Decidable (Dest3 J s v u) := by unfold Dest3; infer_instance

def Hit3 {n : Nat} (J : EGraph n) (s : State n) (v : Fin n) (c : Color) (u : Fin n) : Prop :=
  ∃ x y, Binary3Path J s v u x y ∧ Favorable s x y c

instance {n : Nat} (J : EGraph n) (s : State n) (v : Fin n) (c : Color) (u : Fin n) :
    Decidable (Hit3 J s v c u) := by unfold Hit3; infer_instance

def dest3Count {n : Nat} (J : EGraph n) (s : State n) (v : Fin n) : Nat :=
  (List.finRange n).countP fun u => decide (Dest3 J s v u)

def hits3 {n : Nat} (J : EGraph n) (s : State n) (v : Fin n) (c : Color) : Nat :=
  (List.finRange n).countP fun u => decide (Hit3 J s v c u)

theorem destinations3_covered {n : Nat} (J : EGraph n) (s : State n) (v : Fin n) :
    dest3Count J s v ≤ hits3 J s v 0+hits3 J s v 1+hits3 J s v 2 := by
  apply cover_three
  intro u _ hu
  obtain ⟨x,y,hp⟩ := (of_decide_eq_true hu : Dest3 J s v u)
  obtain ⟨c,hc⟩ := favorable_exists s x y hp.2.2.2.1 hp.2.2.2.2.1
  have hh : Hit3 J s v c u := ⟨x,y,hp,hc⟩
  fin_cases c
  · exact Or.inl (decide_eq_true hh)
  · exact Or.inr (Or.inl (decide_eq_true hh))
  · exact Or.inr (Or.inr (decide_eq_true hh))

def bestColor3 {n : Nat} (J : EGraph n) (s : State n) (v : Fin n) : Color :=
  if hits3 J s v 0 ≥ hits3 J s v 1 ∧ hits3 J s v 0 ≥ hits3 J s v 2 then 0
  else if hits3 J s v 1 ≥ hits3 J s v 2 then 1 else 2

theorem bestColor3_progress {n : Nat} (J : EGraph n) (s : State n) (v : Fin n)
    (E : Nat) (he : E≤dest3Count J s v) : E≤3*hits3 J s v (bestColor3 J s v) := by
  have hh := destinations3_covered J s v
  unfold bestColor3
  split
  · rename_i h; omega
  · split <;> omega

theorem binary3_hit_lost {n : Nat} (J G : EGraph n) (hJG : RoutingSubgraph J G)
    (s : State n) (v u : Fin n) (c : Color) (hh : Hit3 J s v c u)
    (hr : reject (child G s v c) = false) : ¬Ternary (child G s v c) u := by
  obtain ⟨x,y,hp,d,e,hcd,hde,hx,hy⟩ := hh
  have hsat := (saturate_spec G (assigned s v c)).1
  have hn := saturated_excludes G _ hsat v x c (child_pivot_singleton G s v c hr)
    (hJG v x hp.2.2.2.2.2.1)
  have hsinglex : SingletonAt (sem (child G s v c)) x d := by
    apply singleton_of_only _ x d hr
    intro k hk
    rcases (hx k).mp (child_restricts G s v c x k hk) with he | he
    · exact False.elim (hn (he ▸ hk))
    · exact he
  have hn' := saturated_excludes G _ hsat x y d hsinglex (hJG x y hp.2.2.2.2.2.2.1)
  have hsingley : SingletonAt (sem (child G s v c)) y e := by
    apply singleton_of_only _ y e hr
    intro k hk
    rcases (hy k).mp (child_restricts G s v c y k hk) with he | he
    · exact False.elim (hn' (he ▸ hk))
    · exact he
  exact saturated_no_singleton_ternary G _ hsat y u e hsingley (hJG y u hp.2.2.2.2.2.2.2)

theorem b3_long_progress {n : Nat} (J G : EGraph n) (hJG : RoutingSubgraph J G)
    (s : State n) (v : Fin n) (E : Nat) (he : E≤dest3Count J s v)
    (hr : reject (child G s v (bestColor3 J s v)) = false) :
    mu (child G s v (bestColor3 J s v))+ceilThird E≤mu s := by
  have hb : mu (child G s v (bestColor3 J s v))+hits3 J s v (bestColor3 J s v)≤mu s := by
    apply count_disjoint
    · intro u _ hu
      exact decide_eq_true (fun k => child_restricts G s v _ u k
        ((of_decide_eq_true hu : Ternary _ u) k))
    · intro u _ hu
      obtain ⟨x,y,hp,_⟩ := (of_decide_eq_true hu : Hit3 J s v _ u)
      exact decide_eq_true hp.2.2.1
    · intro u _ hu
      exact binary3_hit_lost J G hJG s v u _ (of_decide_eq_true hu.2) hr (of_decide_eq_true hu.1)
  have hc := (ceilThird_le_iff E _).mpr (bestColor3_progress J s v E he)
  omega

theorem b3_short_progress {n : Nat} (G : EGraph n) (s : State n) (v : Fin n)
    (c : Color) (hv : Ternary s v) : mu (shortChild G s v c)+1≤mu s :=
  b2_short_progress G s v c hv

theorem b3_solution_cover {n : Nat} (G : EGraph n) (s : State n) (v : Fin n)
    (c : Color) (f : Coloring n) : Valid G.graph (sem s) f ↔
    Valid G.graph (sem (shortChild G s v c)) f ∨
    Valid G.graph (sem (child G s v c)) f := b2_coverage G s v c f

def b3Children {n : Nat} (J G : EGraph n) (s : State n) (v : Fin n) : List (State n) :=
  [shortChild G s v (bestColor3 J s v),child G s v (bestColor3 J s v)].filter fun t => !reject t

theorem b3_children_cover {n : Nat} (J G : EGraph n) (s : State n) (v : Fin n) (f : Coloring n) :
    Valid G.graph (sem s) f ↔ ∃ t∈b3Children J G s v, Valid G.graph (sem t) f := by
  constructor
  · intro h
    rcases (b3_solution_cover G s v (bestColor3 J s v) f).mp h with hh | hh
    · refine ⟨shortChild G s v (bestColor3 J s v),?_,hh⟩
      simp [b3Children,valid_not_reject G _ f hh]
    · refine ⟨child G s v (bestColor3 J s v),?_,hh⟩
      simp [b3Children,valid_not_reject G _ f hh]
  · rintro ⟨t,ht,hf⟩
    have hm := (List.mem_filter.mp ht).1
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
    apply (b3_solution_cover G s v (bestColor3 J s v) f).mpr
    rcases hm with rfl | rfl
    · exact Or.inl hf
    · exact Or.inr hf

theorem b3_children_progress {n : Nat} (J G : EGraph n) (hJG : RoutingSubgraph J G)
    (s : State n) (v : Fin n) (E : Nat) (hv : Ternary s v) (he : E≤dest3Count J s v)
    (t : State n) (ht : t∈b3Children J G s v) : Restricts (sem t) (sem s) ∧
      ((t=shortChild G s v (bestColor3 J s v) ∧ mu t+1≤mu s) ∨
       (t=child G s v (bestColor3 J s v) ∧ mu t+ceilThird E≤mu s)) := by
  have hh := List.mem_filter.mp ht
  have hr : reject t=false := by simpa using hh.2
  have hm := hh.1
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl | rfl
  · exact ⟨short_restricts G s v _,Or.inl ⟨rfl,b3_short_progress G s v _ hv⟩⟩
  · exact ⟨child_restricts G s v _,Or.inr ⟨rfl,b3_long_progress J G hJG s v E he hr⟩⟩

end SmallDiameterColoring.D3
