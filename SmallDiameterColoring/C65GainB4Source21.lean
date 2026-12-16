import SmallDiameterColoring.C65GainB4Programs21
import SmallDiameterColoring.C65GainBranchRepresentation21

namespace SmallDiameterColoring.D3C65.Gain.Physical21
open Exec D3 Physical19 Physical20 Phase18 Solver18 Control21 SIM14 SIM14.Propagation
set_option maxRecDepth 12000
set_option maxHeartbeats 3000000

def flatMergeBranchValue21 {k : Nat} (s : Flat19 (k+1)) (x y : Fin (k+1)) (ne:x≠y) (h : Palette) : Value :=
  .pair (physicalProblemVal21 (mergeC19 s x y ne (paletteWords21 h)).1)
    (listVal [.nat 1,.nat x.val,.nat y.val,.nat (k+1),tripleValue20 (tripleOf20 h)])

def flatMergeTrialValues21 : {n : Nat}→(s : Flat19 n)→Fin n→Fin n→Palette→List Value
  | 0,_,x,_,_=>nomatch x
  | _+1,s,x,y,h=>if ne:x≠y then [flatMergeBranchValue21 s x y ne h] else []

theorem flat_merge_branch_rep21 {k : Nat} (s : Flat19 (k+1)) (x y : Fin (k+1)) (ne:x≠y) (h : Palette) :
    NativeBranchRep21 (NativeBranch21.merge (decode19 s) x y ne h) (flatMergeBranchValue21 s x y ne h) := by
  refine ⟨(mergeC19 s x y ne (paletteWords21 h)).1,?_,rfl⟩
  simpa only [NativeBranch21.child,paletteWords21] using merge_source19 s x y ne (paletteWords21 h)

theorem flat_merge_trial_rep21 {n : Nat} (s : Flat19 n) (x y : Fin n) (h : Palette) :
    NativeBranchesRep21 ((nativeMerge21 ⟨n,decode19 s⟩ x y h).toList) (flatMergeTrialValues21 s x y h) := by
  cases n with
  | zero => exact Fin.elim0 x
  | succ k =>
      by_cases ne:x≠y
      · simp only [nativeMerge21,flatMergeTrialValues21,dif_pos ne,Option.toList_some,NativeBranchesRep21]
        exact List.Forall₂.cons (flat_merge_branch_rep21 s x y ne h) List.Forall₂.nil
      · simp only [nativeMerge21,flatMergeTrialValues21,dif_neg ne,Option.toList_none,NativeBranchesRep21]
        exact List.Forall₂.nil

def flatB4Values21 {n : Nat} (s : Flat19 n) (x y : Fin n) (h : Palette) : List Value :=
  flatMergeTrialValues21 s x y h++
    (unequalColorPairs18 h).map (fun st=>flatSameBranchVal21 (twoChildC19 s x y st.1 st.2).1)

theorem flat_two_child_branch_rep21 {n : Nat} (s : Flat19 n) (x y : Fin n) (st : Color×Color) :
    NativeBranchRep21 (NativeBranch21.same ⟨n,decode19 s⟩ (twoChild (decode19 s) x y st.1 st.2))
      (flatSameBranchVal21 (twoChildC19 s x y st.1 st.2).1) := by
  refine ⟨(twoChildC19 s x y st.1 st.2).1,?_,rfl⟩
  exact twoChild_source19 s x y st.1 st.2

theorem flat_b4_native_rep21 {n : Nat} (s : Flat19 n) (x y : Fin n) (h : Palette) :
    NativeBranchesRep21 (nativePreliminary21 ⟨n,decode19 s⟩ (.b4 x y h)) (flatB4Values21 s x y h) := by
  have pairs (xs : List (Color×Color)) :
      List.Forall₂ NativeBranchRep21
        (xs.map (fun st=>NativeBranch21.same ⟨n,decode19 s⟩ (twoChild (decode19 s) x y st.1 st.2)))
        (xs.map (fun st=>flatSameBranchVal21 (twoChildC19 s x y st.1 st.2).1)) := by
    induction xs with
    | nil => exact List.Forall₂.nil
    | cons st xs ih => exact List.Forall₂.cons (flat_two_child_branch_rep21 s x y st) ih
  exact List.rel_append (flat_merge_trial_rep21 s x y h) (pairs (unequalColorPairs18 h))

end SmallDiameterColoring.D3C65.Gain.Physical21
