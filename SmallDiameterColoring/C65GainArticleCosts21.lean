import SmallDiameterColoring.C65GainControlAuxCosts21
import SmallDiameterColoring.C65OrdinaryControlRuntimeCosts20

namespace SmallDiameterColoring.D3C65.Gain.Control21
open Exec D3 SIM14 SIM14.Propagation SIM14.Family15 SIM14.Arithmetic Solver18
open Physical19 Physical20 SamplingRAM21
set_option maxRecDepth 16000
set_option maxHeartbeats 1600000
noncomputable section
attribute [local irreducible] gainControlProgram21 nodeCoefficient21 gainLeafCoefficient21

def gainRuntimeCoefficient21 : Nat :=gainNodeEventCoefficient21+
  2*(gainRejectCoefficient21+gainOverheadCoefficient21)+2*gainScanCoefficient21+gainLeafCostCoefficient21+1

private theorem gain_sum_constant21 {α : Type} (xs : List α) (B : Nat) :
    (xs.map (fun _=>B)).sum=xs.length*B := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp only [List.map_cons,List.sum_cons,List.length_cons,ih,Nat.succ_mul];omega

/-- Every rejected child executes its rejection routine. The rejected children
are charged here once, before eventWork18 keeps only surviving recursion. -/
theorem gain_called_rejected_children_bound21 (initial : Problem18) (core : Core18 initial)
    {k : Nat} {p : Problem18} (called : Called18 initial (k+1) p) (hr : rejected p.data=false)
    (bs : List (NativeBranch21 p)) (computed : nativeExpansion21 p=some bs) :
    ((nativeRejected21 bs).map (fun b=>gainSolvePrice21 gainControlProgram21 gainControlNodeTariff21 k b.toBranch.child)).sum≤
      (gainRejectCoefficient21+gainOverheadCoefficient21)*(initial.vertices+100)^170*(directEvents18 p)^4 := by
  let B:=(gainRejectCoefficient21+gainOverheadCoefficient21)*(initial.vertices+100)^170
  have source:expansion18 p=some (bs.map NativeBranch21.toBranch) := by
    rw [←native_expansion_source21,computed]
    rfl
  have each:∀b∈nativeRejected21 bs,
      gainSolvePrice21 gainControlProgram21 gainControlNodeTariff21 k b.toBranch.child≤B := by
    intro b hb
    have member:=List.mem_filter.mp hb
    have child:=Called18.child k p (bs.map NativeBranch21.toBranch) b.toBranch called hr source
      (List.mem_map.mpr ⟨b,member.1,rfl⟩)
    rw [called_rejected_price21 gainControlProgram21 gainControlNodeTariff21 core child member.2]
    have bounds:=gain_called_auxiliary_bounds21 child
    have paid:=Nat.add_le_add bounds.1 bounds.2.1
    simpa only [B,Nat.add_mul] using paid
  have paid:=List.sum_le_sum (l:=nativeRejected21 bs) each
  rw [gain_sum_constant21] at paid
  have length:(nativeRejected21 bs).length≤directEvents18 p :=
    (List.length_filter_le _ _).trans (native_children_direct_count21 p bs computed)
  have power:directEvents18 p≤(directEvents18 p)^4 :=Nat.le_self_pow (by decide : (4:Nat)≠0) _
  have count:=(Nat.mul_le_mul_right B length).trans (Nat.mul_le_mul_right B power)
  exact paid.trans (by simpa only [B,Nat.mul_comm,Nat.mul_left_comm,Nat.mul_assoc] using count)

theorem gain_called_local_charge_bound21 (initial : Problem18) (core : Core18 initial)
    {k : Nat} {p : Problem18} (called : Called18 initial (k+1) p) (hr : rejected p.data=false)
    (bs : List (NativeBranch21 p)) (computed : nativeExpansion21 p=some bs) :
    gainExpandingCharge21 gainControlProgram21 gainControlNodeTariff21 k p bs≤
      (gainRuntimeCoefficient21*(initial.vertices+100)^170)*(directEvents18 p)^4 := by
  let Z:=(initial.vertices+100)^170
  let E:=directEvents18 p
  have bounds:=gain_called_auxiliary_bounds21 called
  have auxiliary:=OrdinaryControl20.auxiliary_charge_price20
    gainRejectCoefficient21 gainOverheadCoefficient21 gainScanCoefficient21 Z
    (rejectionTime15 gainControlProgram21 p.vertices) (gainSolveOverhead21 gainControlProgram21 (k+1))
    (gainScanFee21 gainControlProgram21 p.vertices) E bs.length
    bounds.1 bounds.2.1 bounds.2.2 (gain_direct_events_positive21 p) (native_children_direct_count21 p bs computed)
  have node:=gain_called_node_bound21 called
  have rejected:=gain_called_rejected_children_bound21 initial core called hr bs computed
  have total:=Nat.add_le_add (Nat.add_le_add node auxiliary) rejected
  have coefficient:gainNodeEventCoefficient21+(gainRejectCoefficient21+gainOverheadCoefficient21+2*gainScanCoefficient21)+
      (gainRejectCoefficient21+gainOverheadCoefficient21)≤gainRuntimeCoefficient21 := by
    unfold gainRuntimeCoefficient21
    omega
  apply (le_of_eq (show gainExpandingCharge21 gainControlProgram21 gainControlNodeTariff21 k p bs=
    gainControlNodeTariff21 p+
      (rejectionTime15 gainControlProgram21 p.vertices+gainSolveOverhead21 gainControlProgram21 (k+1)+
        (bs.length+1)*gainScanFee21 gainControlProgram21 p.vertices)+
      ((nativeRejected21 bs).map (fun b=>gainSolvePrice21 gainControlProgram21 gainControlNodeTariff21 k b.toBranch.child)).sum by
        unfold gainExpandingCharge21;omega)).trans
  apply total.trans
  simpa only [Z,E,Nat.add_mul,Nat.mul_assoc] using Nat.mul_le_mul_right (Z*E^4) coefficient

theorem gain_called_terminal_charge_bound21 {initial : Problem18} {k : Nat} {p : Problem18}
    (called : Called18 initial (k+1) p) (terminal : nativeExpansion21 p=none) :
    rejectionTime15 gainControlProgram21 p.vertices+gainSolveOverhead21 gainControlProgram21 (k+1)+
      gainControlNodeTariff21 p+gainLeafBudget21 gainControlProgram21 p≤
      (gainRuntimeCoefficient21*(initial.vertices+100)^170)*(1+3^p.measure)^4 := by
  let Z:=(initial.vertices+100)^170
  let Q:=1+3^p.measure
  have positive:1≤Q^4:=Nat.one_le_pow _ _ (by exact Nat.add_pos_left (by decide : 0 < 1) _)
  have bounds:=gain_called_auxiliary_bounds21 called
  have auxiliary:rejectionTime15 gainControlProgram21 p.vertices+gainSolveOverhead21 gainControlProgram21 (k+1)≤
      (gainRejectCoefficient21+gainOverheadCoefficient21)*Z*Q^4 := by
    have sum:=Nat.add_le_add bounds.1 bounds.2.1
    have promoted:=sum.trans (Nat.le_mul_of_pos_right _ (by omega : 0<Q^4))
    simpa only [Z,Nat.add_mul] using promoted
  have node:gainControlNodeTariff21 p≤gainNodeEventCoefficient21*Z*Q^4 :=
    (gain_called_node_bound21 called).trans (Nat.mul_le_mul_left _
      (Nat.pow_le_pow_left (native_terminal_direct_events21 p terminal) 4))
  have leaf:=gain_called_leaf_bound21 called
  have coefficient:(gainRejectCoefficient21+gainOverheadCoefficient21)+gainNodeEventCoefficient21+
      gainLeafCostCoefficient21≤gainRuntimeCoefficient21 := by unfold gainRuntimeCoefficient21;omega
  apply (Nat.add_le_add (Nat.add_le_add auxiliary node) leaf).trans
  simpa only [Z,Q,Nat.add_mul,Nat.mul_assoc] using Nat.mul_le_mul_right (Z*Q^4) coefficient

theorem gain_called_full_price_bound21 (initial : Problem18) (core : Core18 initial)
    (fuel : Nat) (p : Problem18) (called : Called18 initial fuel p) :
    gainSolvePrice21 gainControlProgram21 gainControlNodeTariff21 fuel p≤
      (gainRuntimeCoefficient21*(initial.vertices+100)^170)*(eventWork18 fuel p)^4 := by
  apply gain_solve_price_event_accounting21 gainControlProgram21 gainControlNodeTariff21 initial core
    (gainRuntimeCoefficient21*(initial.vertices+100)^170) 4 (by decide) _ _ _ fuel p called
  · intro k p called rejected
    have bounds:=gain_called_auxiliary_bounds21 called
    have coefficient:gainRejectCoefficient21+gainOverheadCoefficient21≤gainRuntimeCoefficient21 := by
      unfold gainRuntimeCoefficient21
      omega
    apply (Nat.add_le_add bounds.1 bounds.2.1).trans
    simpa only [Nat.add_mul] using Nat.mul_le_mul_right ((initial.vertices+100)^170) coefficient
  · intro k p called rejected terminal
    exact gain_called_terminal_charge_bound21 called terminal
  · intro k p called rejected bs computed
    exact gain_called_local_charge_bound21 initial core called rejected bs computed

def gainArticleCostCoefficient21 : Nat :=
  (gainControlProgram21.length+1)*10^12+10^6*(gainControlProgram21.length+1)+10^6+
    gainRuntimeCoefficient21+3*gainControlProgram21.length+200

/-- The original input size is charged once over the complete recursion. The
counter includes all candidates, also those discarded before a recursive call. -/
theorem gain_article_price_full_events21 :
    ∃A : Nat,∀{n : Nat} (s : Flat19 n),CanonicalFlat21 s →
      DiameterAtMostThree (strongShadow (decode19 s)) →
      gainArticlePrice21 gainControlProgram21 gainControlNodeTariff21 s≤
        A*(n+100)^170*(articleEvents18 (decode19 s)+1)^4 := by
  refine ⟨gainArticleCostCoefficient21,?_⟩
  intro n s cap hd
  let P:=gainControlProgram21
  let p:=gainInitialProblem21 s
  let Z:=(n+100)^170
  let V:=(articleEvents18 (decode19 s)+1)^4
  have zp:1≤Z:=Nat.one_le_pow _ _ (by omega)
  have vp:1≤V:=Nat.one_le_pow _ _ (by omega)
  have source:p=⟨n,close (decode19 s)⟩:=by
    change (⟨n,decode19 (closeC19 s).1⟩:Problem18)=⟨n,close (decode19 s)⟩
    exact congrArg (fun I : Instance n=>(⟨n,I⟩:Problem18)) (close_result19 s)
  have core:Core18 p:=source.symm ▸ closed_initial_core18 (decode19 s) hd
  have runtime:=gain_called_full_price_bound21 p core (p.measure+1) p Called18.root
  have events:eventWork18 (p.measure+1) p≤articleEvents18 (decode19 s)+1 := by
    rw [source]
    unfold articleEvents18
    dsimp only
    change eventWork18 ((ternarySet (close (decode19 s))).card+1) ⟨n,close (decode19 s)⟩ ≤ _
    omega
  have solve:gainSolvePrice21 P gainControlNodeTariff21 (p.measure+1) p≤gainRuntimeCoefficient21*Z*V :=
    runtime.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left events 4))
  have promote (k a : Nat) (hk:k≤170) (ha:a≤100) : (n+a)^k≤Z :=
    (Nat.pow_le_pow_left (by omega : n+a≤n+100) k).trans (Nat.pow_le_pow_right (by omega) hk)
  have closed:(P.length+1)*(1000000000000*(n+3)^8)≤((P.length+1)*10^12)*Z*V := by
    have first:=Nat.mul_le_mul_left ((P.length+1)*10^12) (promote 8 3 (by decide) (by decide))
    simpa only [Nat.mul_assoc] using first.trans (Nat.le_mul_of_pos_right _ (by omega))
  have measured:muTime P n≤(10^6*(P.length+1))*Z*V := by
    have first:=(muTime_polynomial P n).trans (Nat.mul_le_mul_left _ (promote 5 5 (by decide) (by decide)))
    exact first.trans (Nat.le_mul_of_pos_right _ (by omega))
  have measure:p.measure≤n:=by
    change (ternarySet (decode19 (closeC19 s).1)).card≤n
    simpa only [Fintype.card_fin] using Finset.card_le_univ (s:=ternarySet (decode19 (closeC19 s).1))
  have add:scalarCost .add p.measure 1≤10^6*Z*V := by
    have primitive:scalarCost .add p.measure 1≤scalarCeiling (n+3):=by
      apply scalarCost_bound <;> (try simp only [evalOp]) <;> omega
    have padding:scalarCeiling (n+3)≤10^6*(n+100)^3:=by unfold scalarCeiling;ring_nf;omega
    have first:=primitive.trans (padding.trans (Nat.mul_le_mul_left _ (promote 3 100 (by decide) (by decide))))
    exact first.trans (Nat.le_mul_of_pos_right _ (by omega))
  have fixed:3*P.length+200≤(3*P.length+200)*Z*V:=
    (Nat.le_mul_of_pos_right _ (by omega)).trans (Nat.le_mul_of_pos_right _ (by omega))
  have total:=Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add closed measured) add) solve) fixed
  calc
    gainArticlePrice21 P gainControlNodeTariff21 s=
      (P.length+1)*(1000000000000*(n+3)^8)+muTime P n+scalarCost .add p.measure 1+
        gainSolvePrice21 P gainControlNodeTariff21 (p.measure+1) p+(3*P.length+200) := by
      unfold gainArticlePrice21
      dsimp only [p]
      omega
    _≤_:=total
    _=gainArticleCostCoefficient21*Z*V:=by
      simp only [gainArticleCostCoefficient21,P,Nat.add_mul,Nat.mul_assoc,Nat.add_assoc]

end
end SmallDiameterColoring.D3C65.Gain.Control21
