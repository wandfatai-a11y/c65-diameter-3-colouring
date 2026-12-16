import SmallDiameterColoring.C65GainControllerScan21
import SmallDiameterColoring.C65GainLeafCosts21
import SmallDiameterColoring.C65GainSamplingGrowData21

namespace SmallDiameterColoring.D3C65.Gain.Control21
open Exec D3 SIM14 SIM14.Propagation SIM14.Family15 SIM14.Catalog20 SIM14.Arithmetic
open Physical19 Physical20 Solver18 SamplingRAM20 SamplingRAM21
set_option maxRecDepth 12000
set_option maxHeartbeats 1800000

def gainLeafBudget21 (P : Program) (p : Problem18) : Nat :=
  (P.length+1)*(gainLeafCoefficient21*(p.vertices+10)^28*(3^p.measure+1))

theorem gain_control_leaf_execution21 (P : Program) (code : PreservesLookup20 gainLeafProgram21 P)
    (p : Problem18) (s : Flat19 p.vertices) (source : decode19 s=p.data) (cap : CanonicalFlat21 s) :
    BoundedRun P [.nat p.vertices,stateVal s.domains,pairsVal s.tables] gainLeafBody21
      (answerVal21 (leaf18 p.data)) (gainLeafBudget21 P p) := by
  obtain ⟨t,ev,paid⟩:=gain_leaf_answer_execution21 s cap.1 cap.2.1 cap.2.2
  obtain ⟨u,ev',paid'⟩:=eval_transport20 code ev
  rw [source] at ev'
  have measure:mu s.domains=p.measure := by rw [gain_domain_measure21,source];rfl
  have bound:=paid'.trans (Nat.mul_le_mul_left (P.length+1) (paid.trans (gain_leaf_fee_polynomial21 s cap.1)))
  rw [measure] at bound
  exact ⟨u,ev',bound⟩

theorem gain_control_reject_execution21 (P : Program)
    (h0:lookup P 0=some memPairBody) (h10:lookup P 10=some emptyAtBody)
    (h11:lookup P 11=some emptyScanBody) (h100:lookup P 100=some appendBody)
    (h101:lookup P 101=some rangeBody) (p : Problem18) (s : Flat19 p.vertices)
    (source : decode19 s=p.data) (cap : CanonicalFlat21 s) :
    BoundedRun P [stateVal s.domains,.nat p.vertices] rejectBody
      (boolVal (rejected p.data)) (rejectionTime15 P p.vertices) := by
  obtain ⟨t,ev,paid⟩:=reject_source_execution P h0 h10 h11 h100 h101 s.domains
  rw [(rejectC_spec s.domains).1,flat_reject_source20,source] at ev
  have bound:(rejectC s.domains).2≤p.vertices*(9*p.vertices+14)+p.vertices+3 := by
    have hl:=cap.1
    have old:=(rejectC_spec s.domains).2
    have mul:=Nat.mul_le_mul_left p.vertices (show 3*s.domains.length+14≤9*p.vertices+14 by omega)
    omega
  exact ⟨t,ev,paid.trans (Nat.mul_le_mul_left (rejectFactor P p.vertices) bound)⟩

def gainSolveOverhead21 (P : Program) (fuel : Nat) : Nat :=
  4*P.length+scalarCost .eq fuel 0+scalarCost .sub fuel 1+200

/-- Rejected children pay only the rejection and controller work. In particular
neither the leaf exponential nor the macro tariff is charged to an unexecuted
continuation. Surviving recursion remains additive. -/
def gainSolvePrice21 (P : Program) (nodeTariff : Problem18→Nat) : Nat→Problem18→Nat
  | 0,p =>gainLeafBudget21 P p+gainSolveOverhead21 P 0
  | k+1,p =>rejectionTime15 P p.vertices+gainSolveOverhead21 P (k+1)+
    if rejected p.data then 0 else nodeTariff p+
      (match nativeExpansion21 p with
      | none =>gainLeafBudget21 P p
      | some bs =>gainScanPrice21 P p.vertices (fun b=>gainSolvePrice21 P nodeTariff k b.toBranch.child) bs)

end SmallDiameterColoring.D3C65.Gain.Control21
