import SmallDiameterColoring.C65OrdinaryControlSolve20
import SmallDiameterColoring.C65GlobalWork18

namespace SmallDiameterColoring.D3C65.OrdinaryControl20
open Exec SIM14 Solver18
set_option maxRecDepth 12000
set_option maxHeartbeats 1000000

def expandingCharge20 (P : Program) (nodeTariff : Problem18→Nat) (fuel : Nat)
    (p : Problem18) (bs : List (NativeBranch20 p)) : Nat :=
  rejectFee20 P p+nodeTariff p+solveOverhead20 P fuel+(bs.length+1)*scanFee20 P p.vertices

theorem sum_fourth_le20 (xs : List Nat) : (xs.map (fun x=>x^4)).sum≤xs.sum^4 := by
  induction xs with
  | nil =>simp
  | cons x xs ih =>
    have add: x^4+xs.sum^4≤(x+xs.sum)^4 :=pow_add_pow_le (Nat.zero_le _) (Nat.zero_le _) (by decide)
    simp only [List.map_cons,List.sum_cons]
    omega

theorem sum_scale20 {α : Type} (xs : List α) (f : α→Nat) (K : Nat) :
    (xs.map (fun x=>K*f x)).sum=K*(xs.map f).sum := by
  induction xs with
  | nil =>simp
  | cons x xs ih =>simp only [List.map_cons,List.sum_cons,ih,Nat.mul_add]

/-- State-sensitive global accounting for the *concrete* source recursion.
The coefficient K is paid once; it is not multiplied at recursive levels. -/
theorem solve_price_event_accounting20 (P : Program) (nodeTariff : Problem18→Nat)
    (initial : Problem18) (hp:Admissible18 initial) (K : Nat)
    (terminal:∀fuel p,Reachable18 initial (fuel+1) p→nativeExpansion20 p=none→
      rejectFee20 P p+nodeTariff p+solveOverhead20 P (fuel+1)+leafFee20 P p≤K*(1+3^p.measure)^4)
    (localCharge:∀fuel p,Reachable18 initial (fuel+1) p→∀bs,nativeExpansion20 p=some bs→
      expandingCharge20 P nodeTariff (fuel+1) p bs≤K*(directEvents18 p)^4) :
    ∀fuel p,Reachable18 initial fuel p→solvePrice20 P nodeTariff fuel p≤K*(eventWork18 fuel p)^4 := by
  intro fuel
  induction fuel with
  | zero =>intro p reachable;exact False.elim ((zero_fallback_unreachable18 hp p) reachable)
  | succ k ih =>
    intro p reachable
    have admissible:Admissible18 p:=(reachable_invariants18 hp reachable).1
    cases factory:nativeExpansion20 p with
    | none =>
      have source:expansion18 p=none :=by rw [←native_expansion_source20,factory];rfl
      have work:eventWork18 (k+1) p=1+3^p.measure :=by
        rw [eventWork18,admissible.2.2]
        simp only [Bool.false_eq_true,ite_false,source]
      rw [work,solvePrice20,factory]
      exact terminal k p reachable factory
    | some bs =>
      have source:expansion18 p=some (bs.map NativeBranch20.toBranch) :=by
        rw [←native_expansion_source20,factory];rfl
      let W:=fun b:NativeBranch20 p=>eventWork18 k b.toBranch.child
      have bounds:∀b∈bs,solvePrice20 P nodeTariff k b.toBranch.child≤K*(W b)^4 :=by
        intro b hb
        apply ih
        exact Reachable18.child k p (bs.map NativeBranch20.toBranch) b.toBranch reachable admissible.2.2 source
          (List.mem_map.mpr ⟨b,hb,rfl⟩)
      have summed:=List.sum_le_sum (l:=bs) bounds
      rw [sum_scale20] at summed
      have fourth:=sum_fourth_le20 (bs.map W)
      simp only [List.map_map,Function.comp_def] at fourth
      have paid:=summed.trans (Nat.mul_le_mul_left K fourth)
      have charge:=localCharge k p reachable bs factory
      have work:eventWork18 (k+1) p=directEvents18 p+(bs.map W).sum :=by
        rw [eventWork18,admissible.2.2]
        simp only [Bool.false_eq_true,ite_false,source,List.map_map,Function.comp_def,W]
      rw [solvePrice20,factory]
      change rejectFee20 P p+nodeTariff p+solveOverhead20 P (k+1)+
        ((bs.map (fun b=>solvePrice20 P nodeTariff k b.toBranch.child)).sum+
          (bs.length+1)*scanFee20 P p.vertices)≤_
      calc
        _=expandingCharge20 P nodeTariff (k+1) p bs+
            (bs.map (fun b=>solvePrice20 P nodeTariff k b.toBranch.child)).sum :=by
          unfold expandingCharge20
          ac_rfl
        _≤K*(directEvents18 p)^4+K*((bs.map W).sum)^4:=Nat.add_le_add charge paid
        _=K*((directEvents18 p)^4+((bs.map W).sum)^4):=by rw [Nat.mul_add]
        _≤K*(directEvents18 p+(bs.map W).sum)^4:=
          Nat.mul_le_mul_left K (pow_add_pow_le (Nat.zero_le _) (Nat.zero_le _) (by decide))
        _=K*(eventWork18 (k+1) p)^4:=by rw [work]

end SmallDiameterColoring.D3C65.OrdinaryControl20
