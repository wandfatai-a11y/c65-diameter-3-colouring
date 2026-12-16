import SmallDiameterColoring.C65GainBranch17

namespace SmallDiameterColoring.D3C65.Gain
open scoped BigOperators

def Preferred {n : Nat} (I : Instance n) (g : Fin n → Fin n → Palette) : Prop :=
  ∀ u v,(strongShadow I).Adj u v → StrongWitness (I.forbidden u v) (g u v)

def commonClass {n : Nat} (I : Instance n) (g : Fin n → Fin n → Palette)
    (x y : Fin n) (h : Palette) : Finset (Fin n) :=
  Finset.univ.filter (fun a => (strongShadow I).Adj x a ∧
    (strongShadow I).Adj y a ∧ relationOfCommon (g x a) (g y a)=h)

def classTargets {n : Nat} (I : Instance n) (g : Fin n → Fin n → Palette)
    (x y : Fin n) (h : Palette) : Finset (Fin n) :=
  (ternarySet I).filter (fun w => ∃a∈commonClass I g x y h,(strongShadow I).Adj a w)

theorem commonClass_partition {n : Nat} (I : Instance n) (g : Fin n → Fin n → Palette)
    (x y a : Fin n) :
    (∃h,a∈commonClass I g x y h) ↔ (strongShadow I).Adj x a ∧ (strongShadow I).Adj y a := by
  simp only [commonClass,Finset.mem_filter,Finset.mem_univ,true_and]
  exact ⟨fun ⟨h,hx,hy,_⟩ => ⟨hx,hy⟩,fun ⟨hx,hy⟩ => ⟨_,hx,hy,rfl⟩⟩

theorem commonClass_disjoint {n : Nat} (I : Instance n) (g : Fin n → Fin n → Palette)
    (x y : Fin n) (h k : Palette) (hne : h≠k) :
    Disjoint (commonClass I g x y h) (commonClass I g x y k) := by
  apply Finset.disjoint_left.mpr
  intro a ha hb
  exact hne ((Finset.mem_filter.mp ha).2.2.2.symm.trans (Finset.mem_filter.mp hb).2.2.2)

theorem quiet_six_classes_union {n : Nat} (I : Instance n) (g : Fin n → Fin n → Palette)
    (x y : Fin n) (E : Nat) (quiet : ∀h,(classTargets I g x y h).card<E) :
    (Finset.univ.biUnion (classTargets I g x y)).card<6*E := by
  have upper := Finset.card_biUnion_le (s := (Finset.univ : Finset Palette))
    (t := classTargets I g x y)
  have strict : (∑h : Palette,(classTargets I g x y h).card)<∑_h : Palette,E := by
    apply Finset.sum_lt_sum_of_nonempty
    · exact Finset.univ_nonempty
    · intro h hh; exact quiet h
  have sum_const : (∑_h : Palette,E)=6*E := by simp [palette_card]
  rw [sum_const] at strict
  exact upper.trans_lt strict

theorem closed_two_pins_singleton {n : Nat} (J : Instance n) (hc : Closed J)
    (x y a : Fin n) (gx gy : Palette) (s t : Color)
    (hx : J.dom x={s}) (hy : J.dom y={t})
    (hgx : StrongWitness (J.forbidden x a) gx) (hgy : StrongWitness (J.forbidden y a) gy)
    (ht : t≠relationOfCommon gx gy s) (nonempty : (J.dom a).Nonempty) :
    ∃c,J.dom a={c} := by
  have sub : J.dom a ⊆ residualTwo J x y a s t := by
    intro c ha
    exact Finset.mem_filter.mpr ⟨ha,hc x a s c hx ha,hc y a t c hy ha⟩
  have card := (Finset.card_le_card sub).trans (residualTwo_card_le_one J x y a gx gy hgx hgy s t ht)
  obtain ⟨c,hc⟩ := nonempty
  refine ⟨c,?_⟩
  ext d
  constructor
  · intro hd
    exact Finset.mem_singleton.mpr ((Finset.card_le_one.mp card) d hd c hc)
  · intro hd
    simpa only [Finset.mem_singleton.mp hd] using hc

theorem gain_b4_target_lost {n : Nat} (I J : Instance n)
    (g : Fin n → Fin n → Palette) (pref : Preferred I g)
    (tableIncl : ∀u v,I.forbidden u v⊆J.forbidden u v) (closed : Closed J)
    (nonempty : ∀u,(J.dom u).Nonempty) (x y : Fin n) (h : Palette) (s t : Color)
    (hx : J.dom x={s}) (hy : J.dom y={t}) (ht : t≠h s)
    (w : Fin n) (hw : w∈classTargets I g x y h) : w∉ternarySet J := by
  obtain ⟨_,a,ha,haw⟩ := Finset.mem_filter.mp hw
  have ha' := (Finset.mem_filter.mp ha).2
  have gx : StrongWitness (J.forbidden x a) (g x a) :=
    fun c => tableIncl x a (pref x a ha'.1 c)
  have gy : StrongWitness (J.forbidden y a) (g y a) :=
    fun c => tableIncl y a (pref y a ha'.2.1 c)
  have ht' : t≠relationOfCommon (g x a) (g y a) s := by simpa only [ha'.2.2] using ht
  obtain ⟨c,ha_single⟩ := closed_two_pins_singleton J closed x y a _ _ s t hx hy gx gy ht' (nonempty a)
  obtain ⟨gw,hgw⟩ := haw.2
  intro bad
  exact closed_no_singleton_ternary J closed a w c ha_single (Finset.mem_filter.mp bad).2 gw
    (fun b => tableIncl a w (hgw b))

theorem gain_b4_long_measure_drop {n : Nat} (I J : Instance n)
    (g : Fin n → Fin n → Palette) (pref : Preferred I g)
    (tableIncl : ∀u v,I.forbidden u v⊆J.forbidden u v)
    (shrinks : ∀u,J.dom u⊆I.dom u) (closed : Closed J)
    (nonempty : ∀u,(J.dom u).Nonempty) (x y : Fin n) (h : Palette) (s t : Color)
    (hx : J.dom x={s}) (hy : J.dom y={t}) (ht : t≠h s) :
    (ternarySet J).card+(classTargets I g x y h).card≤(ternarySet I).card := by
  have sub : ternarySet J⊆ternarySet I := by
    intro u hu
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _,Finset.eq_univ_iff_forall.mpr ?_⟩
    intro a
    exact shrinks u (by simp [(Finset.mem_filter.mp hu).2])
  have targetSub : classTargets I g x y h⊆ternarySet I := Finset.filter_subset _ _
  have disjoint : Disjoint (ternarySet J) (classTargets I g x y h) := by
    apply Finset.disjoint_right.mpr
    intro w hw
    exact gain_b4_target_lost I J g pref tableIncl closed nonempty x y h s t hx hy ht w hw
  have unionSub := Finset.union_subset sub targetSub
  have sum := Finset.card_le_card unionSub
  rwa [Finset.card_union_of_disjoint disjoint] at sum

end SmallDiameterColoring.D3C65.Gain
