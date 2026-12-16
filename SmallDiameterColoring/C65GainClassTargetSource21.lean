import SmallDiameterColoring.C65GainChooseColorRAM20

namespace SmallDiameterColoring.D3C65.Gain.Physical21
open Exec D3 Physical19 Physical20
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

theorem relation_eq_iff21 (gx gy h : Palette) :
    relationOfCommon gx gy=h ↔ ∀c,gx c=gy (h c) := by
  constructor
  · intro eq c
    rw [←eq]
    exact (relationOfCommon_apply gx gy c).symm
  · intro good
    apply Equiv.ext
    intro c
    apply gy.injective
    rw [relationOfCommon_apply]
    exact good c

def relationTest21 (gx gy h : Palette) : Bool :=
  decide (gx 0=gy (h 0)) && decide (gx 1=gy (h 1)) && decide (gx 2=gy (h 2))

theorem relation_test_source21 (gx gy h : Palette) :
    relationTest21 gx gy h=decide (relationOfCommon gx gy=h) := by
  apply Bool.eq_iff_iff.mpr
  simp only [relationTest21,Bool.and_eq_true,decide_eq_true_eq,relation_eq_iff21,forall_colors]
  tauto

def commonClassTest21 {n : Nat} (s : Flat19 n) (x y : Fin n) (h : Palette) (a : Fin n) : Bool :=
  strongAdjacency20 s x a && strongAdjacency20 s y a &&
    relationTest21 (Phase18.preferred18 (decode19 s) x a) (Phase18.preferred18 (decode19 s) y a) h

def commonClassList21 {n : Nat} (s : Flat19 n) (x y : Fin n) (h : Palette) : List (Fin n) :=
  (List.finRange n).filter (commonClassTest21 s x y h)

theorem common_class_test_source21 {n : Nat} (s : Flat19 n) (x y : Fin n) (h : Palette) (a : Fin n) :
    commonClassTest21 s x y h a=true ↔ a∈commonClass (decode19 s) (Phase18.preferred18 (decode19 s)) x y h := by
  simp only [commonClassTest21,strong_adjacency_spec20,relation_test_source21,
    Bool.and_eq_true,decide_eq_true_eq,commonClass,Finset.mem_filter,Finset.mem_univ,true_and]
  tauto

theorem common_class_source21 {n : Nat} (s : Flat19 n) (x y : Fin n) (h : Palette) :
    (commonClassList21 s x y h).toFinset=commonClass (decode19 s) (Phase18.preferred18 (decode19 s)) x y h := by
  ext a
  simp only [commonClassList21,List.mem_toFinset,List.mem_filter,List.mem_finRange,true_and]
  exact common_class_test_source21 s x y h a

def classTargetTest21 {n : Nat} (s : Flat19 n) (x y : Fin n) (h : Palette) (w : Fin n) : Bool :=
  decide (Ternary s.domains w) && (commonClassList21 s x y h).any (fun a=>strongAdjacency20 s a w)

def classTargetsList21 {n : Nat} (s : Flat19 n) (x y : Fin n) (h : Palette) : List (Fin n) :=
  (List.finRange n).filter (classTargetTest21 s x y h)

theorem class_targets_nodup21 {n : Nat} (s : Flat19 n) (x y : Fin n) (h : Palette) :
    (classTargetsList21 s x y h).Nodup := (finRange_nodup n).filter _

theorem class_targets_length21 {n : Nat} (s : Flat19 n) (x y : Fin n) (h : Palette) :
    (classTargetsList21 s x y h).length≤n :=
  (List.length_filter_le _ _).trans (by simp)

theorem class_targets_source21 {n : Nat} (s : Flat19 n) (x y : Fin n) (h : Palette) :
    (classTargetsList21 s x y h).toFinset=classTargets (decode19 s) (Phase18.preferred18 (decode19 s)) x y h := by
  ext w
  simp only [classTargetsList21,List.mem_toFinset,List.mem_filter,List.mem_finRange,true_and,
    classTargetTest21,Bool.and_eq_true,decide_eq_true_eq,List.any_eq_true,
    strong_adjacency_spec20,classTargets,ternarySet,Finset.mem_filter,Finset.mem_univ,true_and]
  rw [gain_ternary_source20,encodedState_ternary]
  constructor
  · rintro ⟨hw,a,ha,adj⟩
    refine ⟨hw,a,?_,adj⟩
    rw [←common_class_source21]
    exact List.mem_toFinset.mpr ha
  · rintro ⟨hw,a,ha,adj⟩
    refine ⟨hw,a,?_,adj⟩
    rw [←common_class_source21] at ha
    exact List.mem_toFinset.mp ha

theorem class_targets_card21 {n : Nat} (s : Flat19 n) (x y : Fin n) (h : Palette) :
    (classTargetsList21 s x y h).length=(classTargets (decode19 s) (Phase18.preferred18 (decode19 s)) x y h).card := by
  rw [←List.toFinset_card_of_nodup (class_targets_nodup21 s x y h),class_targets_source21]

end SmallDiameterColoring.D3C65.Gain.Physical21
