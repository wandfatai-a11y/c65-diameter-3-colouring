import SmallDiameterColoring.C65GainPreliminaryDispatcher21

namespace SmallDiameterColoring.D3C65.Gain.Control21
open Exec Physical19 Physical20 Physical21 Phase18 SIM14

def ExpansionRep21 {n : Nat} (s : Flat19 n) (out : Option (List Value)) : Prop :=
  match nativeExpansion21 ⟨n,decode19 s⟩,out with
  | none,none => True
  | some bs,some vs => NativeCanonicalBranchesRep21 bs vs
  | _,_ => False

theorem expansion_rep_none21 {n : Nat} (s : Flat19 n) (out : Option (List Value))
    (rep:ExpansionRep21 s out) : out=none ↔ nativeExpansion21 ⟨n,decode19 s⟩=none :=by
  cases hs:nativeExpansion21 ⟨n,decode19 s⟩ <;> cases out <;> simp_all [ExpansionRep21]

theorem expansion_rep_some21 {n : Nat} (s : Flat19 n) (out : Option (List Value))
    (rep:ExpansionRep21 s out) (bs : List (NativeBranch21 ⟨n,decode19 s⟩))
    (source:nativeExpansion21 ⟨n,decode19 s⟩=some bs) :
    ∃vs,out=some vs ∧ NativeCanonicalBranchesRep21 bs vs :=by
  cases out with
  | none => simp only [ExpansionRep21,source] at rep
  | some vs => exact ⟨vs,rfl,by simpa only [ExpansionRep21,source] using rep⟩
end SmallDiameterColoring.D3C65.Gain.Control21
