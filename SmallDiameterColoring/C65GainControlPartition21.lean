import SmallDiameterColoring.C65GainControlEnvelope21
import SmallDiameterColoring.C65GainControllerFees21

namespace SmallDiameterColoring.D3C65.Gain.Control21
open Solver18 SIM14 SIM14.Catalog20 SIM14.Propagation
set_option maxRecDepth 12000
set_option maxHeartbeats 10000
noncomputable section

attribute [local irreducible] gainLeafCoefficient21 gainLeafProgram21 gainSolvePrice21 eventWork18 nativeExpansion21

def nativeLive21 {p : Problem18} (bs : List (NativeBranch21 p)) : List (NativeBranch21 p) :=
  bs.filter (fun b=> !rejected b.toBranch.child.data)

def nativeRejected21 {p : Problem18} (bs : List (NativeBranch21 p)) : List (NativeBranch21 p) :=
  bs.filter (fun b=> rejected b.toBranch.child.data)

private theorem map_filter_lift21 {α β : Type} (f : α→β) (pred : β→Bool) (xs : List α) :
    (xs.filter (fun x=>pred (f x))).map f=(xs.map f).filter pred := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases h:pred (f x) <;>
      simp only [List.filter_cons,List.map_cons,h,Bool.false_eq_true,ite_true,ite_false,ih]

private theorem sum_filter_partition21 {α : Type} (xs : List α) (pred : α→Bool) (f : α→Nat) :
    (xs.map f).sum=((xs.filter (fun x=> !pred x)).map f).sum+((xs.filter pred).map f).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases h:pred x <;>
      simp only [List.filter_cons,List.map_cons,List.sum_cons,h,Bool.not_false,Bool.not_true,Bool.false_eq_true,
        ite_true,ite_false] at * <;> omega

theorem native_live_source21 {p : Problem18} (bs : List (NativeBranch21 p)) :
    (nativeLive21 bs).map NativeBranch21.toBranch=liveBranches18 (bs.map NativeBranch21.toBranch) := by
  unfold nativeLive21 liveBranches18
  exact map_filter_lift21 NativeBranch21.toBranch (fun b=> !rejected b.child.data) bs

theorem native_sum_partition21 {p : Problem18} (bs : List (NativeBranch21 p))
    (f : NativeBranch21 p → Nat) :
    (bs.map f).sum=((nativeLive21 bs).map f).sum+((nativeRejected21 bs).map f).sum := by
  unfold nativeLive21 nativeRejected21
  exact sum_filter_partition21 bs (fun b=>rejected b.toBranch.child.data) f

/-- Rejected callbacks appear in this direct charge. They do not disappear
from the accounting when eventWork18 filters recursive continuations. -/
def gainExpandingCharge21 (P : Program) (nodeTariff : Problem18 → Nat) (k : Nat)
    (p : Problem18) (bs : List (NativeBranch21 p)) : Nat :=
  rejectionTime15 P p.vertices+gainSolveOverhead21 P (k+1)+nodeTariff p+
    (bs.length+1)*gainScanFee21 P p.vertices+
    ((nativeRejected21 bs).map (fun b=>gainSolvePrice21 P nodeTariff k b.toBranch.child)).sum

theorem called_rejected_price21 (P : Program) (nodeTariff : Problem18 → Nat)
    {initial : Problem18} (core : Core18 initial) {fuel : Nat} {p : Problem18}
    (called : Called18 initial fuel p) (hr : rejected p.data=true) :
    gainSolvePrice21 P nodeTariff fuel p=rejectionTime15 P p.vertices+gainSolveOverhead21 P fuel := by
  have positive:0<fuel:=(called_invariants18 core called).2.1
  cases fuel with
  | zero => exact False.elim (Nat.not_lt_zero 0 positive)
  | succ k =>
    conv_lhs =>
      rw [gainSolvePrice21.eq_2]
      arg 2
      rw [if_pos hr]
    exact Nat.add_zero _

end
end SmallDiameterColoring.D3C65.Gain.Control21
