import SmallDiameterColoring.C65GainPreliminaryCosts21
import SmallDiameterColoring.C65GainBranchRepresentation21

namespace SmallDiameterColoring.D3C65.Gain.Physical21
open Exec D3 Physical19 Physical20 Phase18 Control21 SIM14 SIM14.Propagation
set_option maxRecDepth 12000
set_option maxHeartbeats 2000000

theorem same_branch_values_rep21 {n : Nat} (s : Flat19 n) (xs : List (Flat19 n)) :
    NativeBranchesRep21 (xs.map (fun J => NativeBranch21.same ⟨n,decode19 s⟩ (decode19 J)))
      (xs.map flatSameBranchVal21) := by
  induction xs with
  | nil => exact List.Forall₂.nil
  | cons J xs ih => exact List.Forall₂.cons (same_branch_rep21 s J) ih

theorem b1_preliminary_rep21 {n : Nat} (s : Flat19 n) (v : Fin n) :
    NativeBranchesRep21 (nativePreliminary21 ⟨n,decode19 s⟩ (.b1 v))
      ((gainB1Children20 s v).map flatSameBranchVal21) := by
  rw [←b1_preliminary_native_source21]
  exact same_branch_values_rep21 s _

theorem path_preliminary_rep21 {n : Nat} (s : Flat19 n) (v : Fin n) :
    NativeBranchesRep21 (nativePreliminary21 ⟨n,decode19 s⟩ (.path v))
      ((pathChildren21 s v).map flatSameBranchVal21) := by
  rw [←path_preliminary_native_source21]
  exact same_branch_values_rep21 s _

theorem b1_preliminary_closed21 {n : Nat} (s : Flat19 n) (v : Fin n)
    (hl:s.domains.length≤3*n) (ht:s.tables.length≤9*n*n)
    (bound:∀z∈s.tables,z.1≤3*n+3 ∧ z.2≤3*n+3) :
    ∃vs,BoundedRun preliminaryProgram21 [.nat n,stateVal s.domains,pairsVal s.tables,.nat v.val]
      b1PreliminaryBody21 (listVal vs) (10^40*(n+10)^16) ∧
      NativeBranchesRep21 (nativePreliminary21 ⟨n,decode19 s⟩ (.b1 v)) vs := by
  obtain ⟨t,ev,paid⟩:=b1_preliminary_execution21 s v hl ht bound
  exact ⟨_,⟨t,ev,paid.trans (b1_preliminary_polynomial21 s hl)⟩,b1_preliminary_rep21 s v⟩

theorem path_preliminary_closed21 {n : Nat} (s : Flat19 n) (v : Fin n)
    (hl:s.domains.length≤3*n) (ht:s.tables.length≤9*n*n)
    (bound:∀z∈s.tables,z.1≤3*n+3 ∧ z.2≤3*n+3) :
    ∃vs,BoundedRun preliminaryProgram21 [.nat n,stateVal s.domains,pairsVal s.tables,.nat v.val]
      pathPreliminaryBody21 (listVal vs) (10^50*(n+10)^22) ∧
      NativeBranchesRep21 (nativePreliminary21 ⟨n,decode19 s⟩ (.path v)) vs := by
  obtain ⟨t,ev,paid⟩:=path_preliminary_execution21 s v hl ht bound
  exact ⟨_,⟨t,ev,paid.trans (path_preliminary_polynomial21 s v hl)⟩,path_preliminary_rep21 s v⟩

theorem b1_child_canonical21 {n : Nat} (s : Flat19 n) (canonical:CanonicalFlat21 s) (v : Fin n) (c : Color) :
    CanonicalFlat21 (childC19 s v c).1 := by
  have shape:=gain_child_shape20 s v c
  refine ⟨shape.1.length_le.trans canonical.1,?_,?_⟩
  · simpa only [shape.2] using canonical.2.1
  · simpa only [shape.2] using canonical.2.2

theorem short_child_canonical21 {n : Nat} (s : Flat19 n) (canonical:CanonicalFlat21 s) (v : Fin n) (c : Color) :
    CanonicalFlat21 (shortChildC19 s v c).1 := by
  have shape:=gain_short_child_shape20 s v c
  refine ⟨shape.1.length_le.trans canonical.1,?_,?_⟩
  · simpa only [shape.2] using canonical.2.1
  · simpa only [shape.2] using canonical.2.2

theorem b1_children_canonical21 {n : Nat} (s : Flat19 n) (canonical:CanonicalFlat21 s) (v : Fin n)
    (J : Flat19 n) (member:J∈gainB1Children20 s v) : CanonicalFlat21 J := by
  obtain ⟨c,_,eq⟩:=List.mem_map.mp member
  subst J
  exact b1_child_canonical21 s canonical v c

theorem path_children_canonical21 {n : Nat} (s : Flat19 n) (canonical:CanonicalFlat21 s) (v : Fin n)
    (J : Flat19 n) (member:J∈pathChildren21 s v) : CanonicalFlat21 J := by
  simp only [pathChildren21,List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl|rfl
  · exact short_child_canonical21 s canonical v _
  · exact b1_child_canonical21 s canonical v _

end SmallDiameterColoring.D3C65.Gain.Physical21
