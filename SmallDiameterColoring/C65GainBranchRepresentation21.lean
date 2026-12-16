import SmallDiameterColoring.C65GainControlFrames21

namespace SmallDiameterColoring.D3C65.Gain.Control21
open Exec SIM14 SIM14.Propagation Physical19 Solver18

/-- The executable state includes all domain atoms and every forbidden table
entry. Duplicate entries are charged; the promises do not require ordering. -/
def CanonicalFlat21 {n : Nat} (s : Flat19 n) : Prop :=
  s.domains.length≤3*n ∧ s.tables.length≤9*n*n ∧
    ∀z∈s.tables,z.1≤3*n+3 ∧ z.2≤3*n+3

def physicalProblemVal21 {n : Nat} (s : Flat19 n) : Value :=
  listVal [.nat n,stateVal s.domains,pairsVal s.tables]

/-- A relation, not canonicalization: physical child lists retain their actual
order, multiplicities and tables. The source Instance appears only in the
specification; neither it nor its coloring functions are machine instructions. -/
def NativeBranchRep21 {p : Problem18} (b : NativeBranch21 p) (v : Value) : Prop :=
  ∃s : Flat19 b.child.vertices, decode19 s=b.child.data ∧
    v=.pair (physicalProblemVal21 s) b.frameVal

def NativeBranchesRep21 {p : Problem18} (bs : List (NativeBranch21 p)) (vs : List Value) : Prop :=
  List.Forall₂ NativeBranchRep21 bs vs

/-- The recursive controller receives the actual canonical child witness,
not a universal assumption about every extensional representation. -/
def NativeCanonicalBranchRep21 {p : Problem18} (b : NativeBranch21 p) (v : Value) : Prop :=
  ∃s : Flat19 b.child.vertices,decode19 s=b.child.data ∧ CanonicalFlat21 s ∧
    v=.pair (physicalProblemVal21 s) b.frameVal

def NativeCanonicalBranchesRep21 {p : Problem18} (bs : List (NativeBranch21 p)) (vs : List Value) : Prop :=
  List.Forall₂ NativeCanonicalBranchRep21 bs vs

theorem canonical_branch_rep_forget21 {p : Problem18} (b : NativeBranch21 p) (v : Value)
    (rep:NativeCanonicalBranchRep21 b v) : NativeBranchRep21 b v := by
  obtain ⟨s,source,_,value⟩:=rep
  exact ⟨s,source,value⟩

theorem native_branch_vertices21 {p : Problem18} (b : NativeBranch21 p) :
    b.child.vertices≤p.vertices := by
  cases b <;> simp only [NativeBranch21.child] <;> omega

theorem same_branch_rep21 {n : Nat} (parent child : Flat19 n) :
    NativeBranchRep21 (NativeBranch21.same ⟨n,decode19 parent⟩ (decode19 child))
      (.pair (physicalProblemVal21 child) (listVal [.nat 0])) :=
  ⟨child,rfl,rfl⟩

theorem branch_rep_canonical_witness21 {p : Problem18} (b : NativeBranch21 p) (v : Value)
    (rep:NativeBranchRep21 b v)
    (canonical:∀s : Flat19 b.child.vertices,decode19 s=b.child.data →
      v=.pair (physicalProblemVal21 s) b.frameVal → CanonicalFlat21 s) :
    ∃s : Flat19 b.child.vertices,decode19 s=b.child.data ∧ CanonicalFlat21 s ∧
      v=.pair (physicalProblemVal21 s) b.frameVal := by
  obtain ⟨s,source,value⟩:=rep
  exact ⟨s,source,canonical s source value,value⟩

end SmallDiameterColoring.D3C65.Gain.Control21
