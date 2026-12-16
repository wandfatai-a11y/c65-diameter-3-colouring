import SmallDiameterColoring.C65GainB4Preliminary21
import SmallDiameterColoring.C65GainMergeShape20

namespace SmallDiameterColoring.D3C65.Gain.Physical21
open Exec D3 Physical19 Physical20 Phase18 Solver18 Control21 SIM14 SIM14.Propagation
set_option maxRecDepth 12000
set_option maxHeartbeats 3000000

theorem flat_two_child_canonical21 {n : Nat} (s : Flat19 n) (x y : Fin n) (st : Color×Color)
    (canonical:CanonicalFlat21 s) : CanonicalFlat21 (twoChildC19 s x y st.1 st.2).1 := by
  have shape:=gain_two_child_shape20 s x y st.1 st.2
  refine ⟨shape.1.length_le.trans canonical.1,?_⟩
  rw [shape.2]
  exact canonical.2

theorem flat_merge_branch_canonical_rep21 {k : Nat} (s : Flat19 (k+1)) (x y : Fin (k+1)) (ne:x≠y) (h : Palette) :
    NativeCanonicalBranchRep21 (NativeBranch21.merge (decode19 s) x y ne h) (flatMergeBranchValue21 s x y ne h) := by
  refine ⟨(mergeC19 s x y ne (paletteWords21 h)).1,?_,merge_physical_shape20 s x y ne (paletteWords21 h),rfl⟩
  simpa only [NativeBranch21.child,paletteWords21] using merge_source19 s x y ne (paletteWords21 h)

theorem flat_merge_trial_canonical_rep21 {n : Nat} (s : Flat19 n) (x y : Fin n) (h : Palette) :
    NativeCanonicalBranchesRep21 ((nativeMerge21 ⟨n,decode19 s⟩ x y h).toList) (flatMergeTrialValues21 s x y h) := by
  cases n with
  | zero => exact Fin.elim0 x
  | succ k =>
      by_cases ne:x≠y
      · simp only [nativeMerge21,flatMergeTrialValues21,dif_pos ne,Option.toList_some,NativeCanonicalBranchesRep21]
        exact List.Forall₂.cons (flat_merge_branch_canonical_rep21 s x y ne h) List.Forall₂.nil
      · simp only [nativeMerge21,flatMergeTrialValues21,dif_neg ne,Option.toList_none,NativeCanonicalBranchesRep21]
        exact List.Forall₂.nil

theorem flat_two_child_branch_canonical_rep21 {n : Nat} (s : Flat19 n) (x y : Fin n) (st : Color×Color)
    (canonical:CanonicalFlat21 s) :
    NativeCanonicalBranchRep21 (NativeBranch21.same ⟨n,decode19 s⟩ (twoChild (decode19 s) x y st.1 st.2))
      (flatSameBranchVal21 (twoChildC19 s x y st.1 st.2).1) :=
  ⟨(twoChildC19 s x y st.1 st.2).1,twoChild_source19 s x y st.1 st.2,
    flat_two_child_canonical21 s x y st canonical,rfl⟩

theorem flat_b4_native_canonical_rep21 {n : Nat} (s : Flat19 n) (x y : Fin n) (h : Palette)
    (canonical:CanonicalFlat21 s) :
    NativeCanonicalBranchesRep21 (nativePreliminary21 ⟨n,decode19 s⟩ (.b4 x y h)) (flatB4Values21 s x y h) := by
  have pairs (xs : List (Color×Color)) :
      List.Forall₂ NativeCanonicalBranchRep21
        (xs.map (fun st=>NativeBranch21.same ⟨n,decode19 s⟩ (twoChild (decode19 s) x y st.1 st.2)))
        (xs.map (fun st=>flatSameBranchVal21 (twoChildC19 s x y st.1 st.2).1)) := by
    induction xs with
    | nil => exact List.Forall₂.nil
    | cons st xs ih => exact List.Forall₂.cons (flat_two_child_branch_canonical_rep21 s x y st canonical) ih
  exact List.rel_append (flat_merge_trial_canonical_rep21 s x y h) (pairs (unequalColorPairs18 h))

theorem b4_preliminary_canonical_execution21 {n : Nat} (s : Flat19 n) (x y : Fin n) (h : Palette)
    (canonical:CanonicalFlat21 s) :
    ∃vs,BoundedRun b4Program21 [.nat n,stateVal s.domains,pairsVal s.tables,.nat x.val,.nat y.val,tripleValue20 (tripleOf20 h)]
      b4PreliminaryBody21 (listVal vs) (b4PreliminaryFee21 s) ∧
      NativeCanonicalBranchesRep21 (nativePreliminary21 ⟨n,decode19 s⟩ (.b4 x y h)) vs :=
  ⟨flatB4Values21 s x y h,b4_preliminary_execution21 s x y h canonical.1 canonical.2.1 canonical.2.2,
    flat_b4_native_canonical_rep21 s x y h canonical⟩

end SmallDiameterColoring.D3C65.Gain.Physical21
