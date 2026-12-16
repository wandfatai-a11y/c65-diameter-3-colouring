import SmallDiameterColoring.D3Routing12

namespace SmallDiameterColoring.D3

open Exec

def twoChild {n : Nat} (G : EGraph n) (s : State n) (v y : Fin n) (c d : Color) : State n :=
  saturate G (assigned (assigned s v c) y d)

theorem twoChild_restricts {n : Nat} (G : EGraph n) (s : State n)
    (v y : Fin n) (c d : Color) : Restricts (sem (twoChild G s v y c d)) (sem s) := by
  intro u k hk
  have h := (saturate_spec G (assigned (assigned s v c) y d)).2.1 u k hk
  exact ((assigned_sem s v u c k).mp ((assigned_sem (assigned s v c) y u d k).mp h).1).1

theorem twoChild_valid {n : Nat} (G : EGraph n) (s : State n)
    (v y : Fin n) (c d : Color) (f : Coloring n) :
    Valid G.graph (sem (twoChild G s v y c d)) f ↔
      Valid G.graph (sem s) f ∧ f v=c ∧ f y=d := by
  rw [twoChild,(saturate_spec G _).2.2.2 f,assigned_valid,assigned_valid]
  tauto

theorem twoChild_singletons {n : Nat} (G : EGraph n) (s : State n)
    (v y : Fin n) (c d : Color) (hr : reject (twoChild G s v y c d)=false) :
    SingletonAt (sem (twoChild G s v y c d)) v c ∧
    SingletonAt (sem (twoChild G s v y c d)) y d := by
  constructor
  · apply singleton_of_only _ v c hr
    intro k hk
    have h := (saturate_spec G (assigned (assigned s v c) y d)).2.1 v k hk
    exact ((assigned_sem s v v c k).mp ((assigned_sem (assigned s v c) y v d k).mp h).1).2 rfl
  · apply singleton_of_only _ y d hr
    intro k hk
    have h := (saturate_spec G (assigned (assigned s v c) y d)).2.1 y k hk
    exact ((assigned_sem (assigned s v c) y y d k).mp h).2 rfl

theorem third_color_exists (c d : Color) (hcd : c≠d) : ∃ e : Color, c≠e ∧ d≠e := by
  fin_cases c <;> fin_cases d <;> norm_num at hcd ⊢ <;> decide

def B4Destination {n : Nat} (J : EGraph n) (s : State n) (v y u : Fin n) : Prop :=
  Ternary s u ∧ ∃ x, J.graph.Adj v x ∧ J.graph.Adj y x ∧ J.graph.Adj x u

instance {n : Nat} (J : EGraph n) (s : State n) (v y u : Fin n) :
    Decidable (B4Destination J s v y u) := by unfold B4Destination; infer_instance

def b4Count {n : Nat} (J : EGraph n) (s : State n) (v y : Fin n) : Nat :=
  (List.finRange n).countP fun u => decide (B4Destination J s v y u)

theorem b4_common_forced {n : Nat} (J G : EGraph n) (hJG : RoutingSubgraph J G)
    (s : State n) (v y x : Fin n) (c d e : Color) (hcd : c≠d) (hce : c≠e) (hde : d≠e)
    (hvx : J.graph.Adj v x) (hyx : J.graph.Adj y x)
    (hr : reject (twoChild G s v y c d)=false) :
    SingletonAt (sem (twoChild G s v y c d)) x e := by
  have hs := (saturate_spec G (assigned (assigned s v c) y d)).1
  obtain ⟨hv,hy⟩ := twoChild_singletons G s v y c d hr
  have hn := saturated_excludes G _ hs v x c hv (hJG v x hvx)
  have hm := saturated_excludes G _ hs y x d hy (hJG y x hyx)
  apply singleton_of_only _ x e hr
  intro k hk
  rcases three_colors c d e k hcd hce hde with he | he | he
  · exact False.elim (hn (he ▸ hk))
  · exact False.elim (hm (he ▸ hk))
  · exact he

theorem b4_destination_lost {n : Nat} (J G : EGraph n) (hJG : RoutingSubgraph J G)
    (s : State n) (v y u : Fin n) (c d : Color) (hcd : c≠d)
    (hu : B4Destination J s v y u) (hr : reject (twoChild G s v y c d)=false) :
    ¬Ternary (twoChild G s v y c d) u := by
  obtain ⟨e,hce,hde⟩ := third_color_exists c d hcd
  obtain ⟨_,x,hvx,hyx,hxu⟩ := hu
  have hx := b4_common_forced J G hJG s v y x c d e hcd hce hde hvx hyx hr
  exact saturated_no_singleton_ternary G _
    (saturate_spec G (assigned (assigned s v c) y d)).1 x u e hx (hJG x u hxu)

theorem b4_long_progress {n : Nat} (J G : EGraph n) (hJG : RoutingSubgraph J G)
    (s : State n) (v y : Fin n) (c d : Color) (hcd : c≠d)
    (hr : reject (twoChild G s v y c d)=false) :
    mu (twoChild G s v y c d)+b4Count J s v y≤mu s := by
  apply count_disjoint
  · intro u _ hu
    exact decide_eq_true (fun k => twoChild_restricts G s v y c d u k
      ((of_decide_eq_true hu : Ternary _ u) k))
  · intro u _ hu
    exact decide_eq_true (of_decide_eq_true hu : B4Destination J s v y u).1
  · intro u _ hu
    exact b4_destination_lost J G hJG s v y u c d hcd (of_decide_eq_true hu.2) hr
      (of_decide_eq_true hu.1)

def distinctColorPairs : List (Color × Color) :=
  ((List.finRange 3).flatMap fun c => (List.finRange 3).map fun d => (c,d)).filter fun p => decide (p.1≠p.2)

theorem distinctColorPairs_length : distinctColorPairs.length=6 := by decide

theorem mem_distinctColorPairs (c d : Color) : (c,d)∈distinctColorPairs ↔ c≠d := by
  simp [distinctColorPairs,List.mem_ofFn]

theorem b4_distinct_cover {n : Nat} (G : EGraph n) (s : State n)
    (v y : Fin n) (f : Coloring n) :
    (Valid G.graph (sem s) f ∧ f v≠f y) ↔
      ∃ p∈distinctColorPairs, Valid G.graph (sem (twoChild G s v y p.1 p.2)) f := by
  constructor
  · rintro ⟨hf,hne⟩
    exact ⟨(f v,f y),(mem_distinctColorPairs _ _).mpr hne,
      (twoChild_valid G s v y _ _ f).mpr ⟨hf,rfl,rfl⟩⟩
  · rintro ⟨⟨c,d⟩,hp,hf⟩
    obtain ⟨hf,hv,hy⟩ := (twoChild_valid G s v y c d f).mp hf
    exact ⟨hf,by rw [hv,hy]; exact (mem_distinctColorPairs c d).mp hp⟩

theorem adjacent_no_equal_branch {n : Nat} (G : EGraph n) (s : State n)
    (v y : Fin n) (ha : G.graph.Adj v y) (f : Coloring n)
    (hf : Valid G.graph (sem s) f) : f v≠f y := hf.2 v y ha

end SmallDiameterColoring.D3
