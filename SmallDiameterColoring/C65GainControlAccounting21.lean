import SmallDiameterColoring.C65GainControlPartition21

namespace SmallDiameterColoring.D3C65.Gain.Control21
open Solver18 SIM14 SIM14.Catalog20 SIM14.Propagation
set_option maxRecDepth 12000
set_option maxHeartbeats 10000
noncomputable section

attribute [local irreducible] gainLeafCoefficient21 gainLeafProgram21 gainSolvePrice21 eventWork18 nativeExpansion21

private theorem gain_live_price_sum_bound21 (P : Program) (nodeTariff : Problem18→ Nat)
    {initial : Problem18} (k : Nat) (p : Problem18) (bs : List (NativeBranch21 p))
    (called : Called18 initial (k+1) p) (hr : rejected p.data=false)
    (source : expansion18 p=some (bs.map NativeBranch21.toBranch))
    (K degree : Nat) (positive : degree≠0)
    (ih : ∀q,Called18 initial k q→ gainSolvePrice21 P nodeTariff k q≤K*(eventWork18 k q)^degree) :
    ((nativeLive21 bs).map (fun b=>gainSolvePrice21 P nodeTariff k b.toBranch.child)).sum≤
      K*(((nativeLive21 bs).map (fun b=>eventWork18 k b.toBranch.child)).sum)^degree := by
  let W:=fun b:NativeBranch21 p=>eventWork18 k b.toBranch.child
  have bounds:∀b∈nativeLive21 bs,gainSolvePrice21 P nodeTariff k b.toBranch.child≤K*(W b)^degree := by
    intro b hb
    have member:b∈bs:=(List.mem_filter.mp hb).1
    exact ih b.toBranch.child (Called18.child k p _ b.toBranch called hr source (List.mem_map.mpr ⟨b,member,rfl⟩))
  have summed :
      ((nativeLive21 bs).map (fun b=>gainSolvePrice21 P nodeTariff k b.toBranch.child)).sum≤
        ((nativeLive21 bs).map (fun b=>K*(W b)^degree)).sum :=
    List.sum_le_sum (l:=nativeLive21 bs) bounds
  have scale:=sum_scale21 (nativeLive21 bs) (fun b=>(W b)^degree) K
  have summedPaid :
      ((nativeLive21 bs).map (fun b=>gainSolvePrice21 P nodeTariff k b.toBranch.child)).sum≤
        K*((nativeLive21 bs).map (fun b=>(W b)^degree)).sum :=
    le_trans summed (Nat.le_of_eq scale)
  have powers:=sum_powers_le21 ((nativeLive21 bs).map W) degree positive
  simp only [List.map_map,Function.comp_def] at powers
  exact le_trans summedPaid (Nat.mul_le_mul_left K powers)

private theorem gain_expanding_price_exact21 (P : Program) (nodeTariff : Problem18→ Nat)
    (k : Nat) (p : Problem18) (bs : List (NativeBranch21 p))
    (hr : rejected p.data=false) (factory : nativeExpansion21 p=some bs) :
    gainSolvePrice21 P nodeTariff (k+1) p=gainExpandingCharge21 P nodeTariff k p bs+
      ((nativeLive21 bs).map (fun b=>gainSolvePrice21 P nodeTariff k b.toBranch.child)).sum := by
  have partition:=native_sum_partition21 bs (fun b=>gainSolvePrice21 P nodeTariff k b.toBranch.child)
  have current : gainSolvePrice21 P nodeTariff (k+1) p=
      rejectionTime15 P p.vertices+gainSolveOverhead21 P (k+1)+
        (nodeTariff p+(((bs.map (fun b=>gainSolvePrice21 P nodeTariff k b.toBranch.child)).sum)+
          (bs.length+1)*gainScanFee21 P p.vertices)) := by
    have nr : ¬rejected p.data=true := by rw [hr];decide
    conv_lhs =>
      rw [gainSolvePrice21.eq_2]
      arg 2
      rw [if_neg nr]
    simp only [factory,gainScanPrice21]
  rw [current]
  unfold gainExpandingCharge21
  omega

private theorem gain_expanding_events_exact21 (k : Nat) (p : Problem18)
    (bs : List (NativeBranch21 p)) (hr : rejected p.data=false)
    (source : expansion18 p=some (bs.map NativeBranch21.toBranch)) :
    eventWork18 (k+1) p=directEvents18 p+
      ((nativeLive21 bs).map (fun b=>eventWork18 k b.toBranch.child)).sum := by
  have nr : ¬rejected p.data=true := by rw [hr];decide
  conv_lhs =>
    rw [eventWork18.eq_2]
    rw [if_neg nr]
  simp only [source,←native_live_source21,List.map_map,Function.comp_def]

private theorem gain_expanding_bound21 (P : Program) (nodeTariff : Problem18→ Nat)
    (k : Nat) (p : Problem18) (bs : List (NativeBranch21 p))
    (hr : rejected p.data=false) (factory : nativeExpansion21 p=some bs)
    (source : expansion18 p=some (bs.map NativeBranch21.toBranch))
    (K degree : Nat) (positive : degree≠0)
    (charge : gainExpandingCharge21 P nodeTariff k p bs≤K*(directEvents18 p)^degree)
    (paid : ((nativeLive21 bs).map (fun b=>gainSolvePrice21 P nodeTariff k b.toBranch.child)).sum≤
      K*(((nativeLive21 bs).map (fun b=>eventWork18 k b.toBranch.child)).sum)^degree) :
    gainSolvePrice21 P nodeTariff (k+1) p≤K*(eventWork18 (k+1) p)^degree := by
  have current:=gain_expanding_price_exact21 P nodeTariff k p bs hr factory
  have work:=gain_expanding_events_exact21 k p bs hr source
  let S:=((nativeLive21 bs).map (fun b=>eventWork18 k b.toBranch.child)).sum
  have add:=Nat.mul_le_mul_left K (pow_add_pow_le (Nat.zero_le (directEvents18 p)) (Nat.zero_le S) positive)
  rw [current,work]
  exact (Nat.add_le_add charge paid).trans (by simpa only [Nat.mul_add,S] using add)

private theorem gain_terminal_bound21 (P : Program) (nodeTariff : Problem18→ Nat)
    (k : Nat) (p : Problem18) (hr : rejected p.data=false)
    (factory : nativeExpansion21 p=none) (source : expansion18 p=none)
    (K degree : Nat)
    (terminal : rejectionTime15 P p.vertices+gainSolveOverhead21 P (k+1)+nodeTariff p+
      gainLeafBudget21 P p≤K*(1+3^p.measure)^degree) :
    gainSolvePrice21 P nodeTariff (k+1) p≤K*(eventWork18 (k+1) p)^degree := by
  have current : gainSolvePrice21 P nodeTariff (k+1) p=
      rejectionTime15 P p.vertices+gainSolveOverhead21 P (k+1)+(nodeTariff p+gainLeafBudget21 P p) := by
    have nr : ¬rejected p.data=true := by rw [hr];decide
    conv_lhs =>
      rw [gainSolvePrice21.eq_2]
      arg 2
      rw [if_neg nr]
    simp only [factory]
  have work : eventWork18 (k+1) p=1+3^p.measure := by
    have nr : ¬rejected p.data=true := by rw [hr];decide
    conv_lhs =>
      rw [eventWork18.eq_2]
      rw [if_neg nr]
    simp only [source]
  rw [current,work]
  omega

theorem gain_solve_price_event_accounting21 (P : Program) (nodeTariff : Problem18 → Nat)
    (initial : Problem18) (core : Core18 initial) (K degree : Nat) (positive : degree≠0)
    (reject : ∀fuel p,Called18 initial (fuel+1) p → rejected p.data=true →
      rejectionTime15 P p.vertices+gainSolveOverhead21 P (fuel+1)≤K)
    (terminal : ∀fuel p,Called18 initial (fuel+1) p → rejected p.data=false → nativeExpansion21 p=none →
      rejectionTime15 P p.vertices+gainSolveOverhead21 P (fuel+1)+nodeTariff p+gainLeafBudget21 P p≤K*(1+3^p.measure)^degree)
    (localCharge : ∀fuel p,Called18 initial (fuel+1) p → rejected p.data=false →
      ∀bs,nativeExpansion21 p=some bs → gainExpandingCharge21 P nodeTariff fuel p bs≤K*(directEvents18 p)^degree) :
    ∀fuel p,Called18 initial fuel p → gainSolvePrice21 P nodeTariff fuel p≤K*(eventWork18 fuel p)^degree := by
  intro fuel
  induction fuel with
  | zero => intro p called;exact False.elim (called_zero_fallback_unreachable18 core p called)
  | succ k ih =>
    intro p called
    cases hr : rejected p.data with
    | true =>
      have work : eventWork18 (k+1) p=1 := by
        rw [eventWork18.eq_2,if_pos hr]
      rw [called_rejected_price21 P nodeTariff core called hr,work,Nat.one_pow,Nat.mul_one]
      exact reject k p called hr
    | false =>
      cases factory : nativeExpansion21 p with
      | none =>
        have source:expansion18 p=none := by rw [←native_expansion_source21,factory];rfl
        exact gain_terminal_bound21 P nodeTariff k p hr factory source K degree (terminal k p called hr factory)
      | some bs =>
        have source:expansion18 p=some (bs.map NativeBranch21.toBranch) := by
          rw [←native_expansion_source21,factory];rfl
        have paid:=gain_live_price_sum_bound21 P nodeTariff k p bs called hr source K degree positive ih
        exact gain_expanding_bound21 P nodeTariff k p bs hr factory source K degree positive
          (localCharge k p called hr bs factory) paid

end
end SmallDiameterColoring.D3C65.Gain.Control21
