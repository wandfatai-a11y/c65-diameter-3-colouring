import SmallDiameterColoring.C65GainPreliminaryRepresentation21

namespace SmallDiameterColoring.D3C65.Gain.Physical21
open Exec D3 Physical19 Physical20 Phase18 Control21 SIM14 SIM14.Propagation
set_option maxRecDepth 12000
set_option maxHeartbeats 2000000

theorem same_canonical_branch_values_rep21 {n : Nat} (s : Flat19 n) (xs : List (Flat19 n))
    (canonical:∀J∈xs,CanonicalFlat21 J) :
    NativeCanonicalBranchesRep21 (xs.map (fun J => NativeBranch21.same ⟨n,decode19 s⟩ (decode19 J)))
      (xs.map flatSameBranchVal21) := by
  induction xs with
  | nil => exact List.Forall₂.nil
  | cons J xs ih =>
      refine List.Forall₂.cons ⟨J,rfl,canonical J (by simp),rfl⟩ ?_
      exact ih (by intro K member;exact canonical K (by simp [member]))

theorem b1_preliminary_canonical_rep21 {n : Nat} (s : Flat19 n) (canonical:CanonicalFlat21 s) (v : Fin n) :
    NativeCanonicalBranchesRep21 (nativePreliminary21 ⟨n,decode19 s⟩ (.b1 v))
      ((gainB1Children20 s v).map flatSameBranchVal21) := by
  rw [←b1_preliminary_native_source21]
  exact same_canonical_branch_values_rep21 s _ (b1_children_canonical21 s canonical v)

theorem path_preliminary_canonical_rep21 {n : Nat} (s : Flat19 n) (canonical:CanonicalFlat21 s) (v : Fin n) :
    NativeCanonicalBranchesRep21 (nativePreliminary21 ⟨n,decode19 s⟩ (.path v))
      ((pathChildren21 s v).map flatSameBranchVal21) := by
  rw [←path_preliminary_native_source21]
  exact same_canonical_branch_values_rep21 s _ (path_children_canonical21 s canonical v)

theorem b1_preliminary_canonical_closed21 {n : Nat} (s : Flat19 n) (canonical:CanonicalFlat21 s) (v : Fin n) :
    ∃vs,BoundedRun preliminaryProgram21 [.nat n,stateVal s.domains,pairsVal s.tables,.nat v.val]
      b1PreliminaryBody21 (listVal vs) (10^40*(n+10)^16) ∧
      NativeCanonicalBranchesRep21 (nativePreliminary21 ⟨n,decode19 s⟩ (.b1 v)) vs := by
  obtain ⟨t,ev,paid⟩:=b1_preliminary_execution21 s v canonical.1 canonical.2.1 canonical.2.2
  exact ⟨_,⟨t,ev,paid.trans (b1_preliminary_polynomial21 s canonical.1)⟩,b1_preliminary_canonical_rep21 s canonical v⟩

theorem path_preliminary_canonical_closed21 {n : Nat} (s : Flat19 n) (canonical:CanonicalFlat21 s) (v : Fin n) :
    ∃vs,BoundedRun preliminaryProgram21 [.nat n,stateVal s.domains,pairsVal s.tables,.nat v.val]
      pathPreliminaryBody21 (listVal vs) (10^50*(n+10)^22) ∧
      NativeCanonicalBranchesRep21 (nativePreliminary21 ⟨n,decode19 s⟩ (.path v)) vs := by
  obtain ⟨t,ev,paid⟩:=path_preliminary_execution21 s v canonical.1 canonical.2.1 canonical.2.2
  exact ⟨_,⟨t,ev,paid.trans (path_preliminary_polynomial21 s v canonical.1)⟩,path_preliminary_canonical_rep21 s canonical v⟩

end SmallDiameterColoring.D3C65.Gain.Physical21
