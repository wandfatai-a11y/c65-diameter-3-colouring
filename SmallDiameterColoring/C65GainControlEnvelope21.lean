import SmallDiameterColoring.C65GainObserved18

namespace SmallDiameterColoring.D3C65.Gain.Control21
open Solver18
set_option maxRecDepth 12000
set_option maxHeartbeats 1500000
noncomputable section

/-- The local charge includes all generated candidates, their rejection tests,
copies and reconstruction attempts. Only surviving recursive work is added. -/
def controlEnvelope21 (rejectFee terminalFee : Nat → Problem18 → Nat)
    (localFee : (fuel : Nat) → (p : Problem18) → List (Branch18 p) → Nat) : Nat → Problem18 → Nat
  | 0,p => terminalFee 0 p
  | k+1,p => if rejected p.data then rejectFee (k+1) p else
      match expansion18 p with
      | none => terminalFee (k+1) p
      | some bs => localFee (k+1) p bs+
          ((liveBranches18 bs).map fun b=>controlEnvelope21 rejectFee terminalFee localFee k b.child).sum

theorem sum_powers_le21 (xs : List Nat) (k : Nat) (positive : k≠0) :
    (xs.map (fun x=>x^k)).sum≤xs.sum^k := by
  induction xs with
  | nil => simp [Nat.zero_pow (Nat.pos_of_ne_zero positive)]
  | cons x xs ih =>
    have add:=pow_add_pow_le (Nat.zero_le x) (Nat.zero_le xs.sum) positive
    simp only [List.map_cons,List.sum_cons]
    omega

theorem sum_scale21 {α : Type} (xs : List α) (f : α → Nat) (K : Nat) :
    (xs.map (fun x=>K*f x)).sum=K*(xs.map f).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp only [List.map_cons,List.sum_cons,ih,Nat.mul_add]

/-- The coefficient is factored once over the whole Gain recursion. The
invariant can be instantiated by called states, physical bounds and fuel. -/
theorem control_envelope_event_bound21 (rejectFee terminalFee : Nat → Problem18 → Nat)
    (localFee : (fuel : Nat) → (p : Problem18) → List (Branch18 p) → Nat)
    (I : Nat → Problem18 → Prop) (K degree : Nat) (positive : degree≠0)
    (zero : ∀p,I 0 p → terminalFee 0 p≤K*(1+3^p.measure)^degree)
    (reject : ∀k p,I (k+1) p → rejected p.data=true → rejectFee (k+1) p≤K)
    (terminal : ∀k p,I (k+1) p → rejected p.data=false → expansion18 p=none → 
      terminalFee (k+1) p≤K*(1+3^p.measure)^degree)
    (localCharge : ∀k p,I (k+1) p → rejected p.data=false → ∀bs,expansion18 p=some bs → 
      localFee (k+1) p bs≤K*(directEvents18 p)^degree)
    (preserves : ∀k p,I (k+1) p → rejected p.data=false → ∀bs,expansion18 p=some bs → 
      ∀b∈liveBranches18 bs,I k b.child) :
    ∀fuel p,I fuel p → controlEnvelope21 rejectFee terminalFee localFee fuel p≤K*(eventWork18 fuel p)^degree := by
  intro fuel
  induction fuel with
  | zero => intro p hp;exact zero p hp
  | succ k ih =>
    intro p hp
    cases hr : rejected p.data with
    | true => simpa only [controlEnvelope21,eventWork18,hr,ite_true,Nat.one_pow,Nat.mul_one] using reject k p hp hr
    | false =>
      cases exp : expansion18 p with
      | none =>
        simpa only [controlEnvelope21,eventWork18,hr,Bool.false_eq_true,ite_false,exp] using terminal k p hp hr exp
      | some bs =>
        let W:=fun b:Branch18 p=>eventWork18 k b.child
        have bounds:=List.sum_le_sum (l:=liveBranches18 bs) (fun b hb=>ih b.child (preserves k p hp hr bs exp b hb))
        rw [sum_scale21] at bounds
        have powers:=sum_powers_le21 ((liveBranches18 bs).map W) degree positive
        simp only [List.map_map,Function.comp_def] at powers
        have paid:=bounds.trans (Nat.mul_le_mul_left K powers)
        have direct:=localCharge k p hp hr bs exp
        have add:=Nat.mul_le_mul_left K (pow_add_pow_le (Nat.zero_le (directEvents18 p))
          (Nat.zero_le (((liveBranches18 bs).map W).sum)) positive)
        simp only [controlEnvelope21,eventWork18,hr,Bool.false_eq_true,ite_false,exp]
        exact (Nat.add_le_add direct paid).trans (by simpa only [Nat.mul_add,W] using add)

end
end SmallDiameterColoring.D3C65.Gain.Control21
