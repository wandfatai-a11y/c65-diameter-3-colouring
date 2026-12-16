import SmallDiameterColoring.C65GainQuotientCost19

namespace SmallDiameterColoring.D3C65.Gain.Physical19
open Exec SIM14 SIM14.Propagation
set_option maxRecDepth 10000
set_option maxHeartbeats 1800000

-- The explicit per-visit tariff used by the quotient counter is large enough
-- for the already proved binary membership program, including comparisons.
theorem quotient_scan_tariff19 (n : Nat) :
    memFactor queryProgram19 (3*n+3)≤scanTariff19 n := by
  have plen : queryProgram19.length=1:=rfl
  unfold memFactor eqBudget scanTariff19
  rw [plen]
  ring_nf
  omega

theorem quotient_domain_lookup_RAM19 {n : Nat} (s : Flat19 n) (i : Fin n) (a : Color) :
    BoundedRun queryProgram19 [pairVal (indexPair (i,a)),stateVal s.domains] memPairBody
      (boolVal (domQueryC19 s i a).1) (scanTariff19 n*(domQueryC19 s i a).2) := by
  have hi:=i.isLt;have ha:=a.isLt
  obtain ⟨t,run,cost⟩:=memPair_body_execution queryProgram19 rfl (indexPair (i,a))
    (s.domains.map indexPair) (3*n+3) (by dsimp only [indexPair];omega)
    (by intro item h;obtain ⟨⟨j,b⟩,_,rfl⟩:=List.mem_map.mp h;have hj:=j.isLt;have hb:=b.isLt;dsimp only [indexPair];omega)
  rw [memC_indexPair] at run cost
  refine ⟨t,run,?_⟩
  exact cost.trans (Nat.mul_le_mul_right _ (quotient_scan_tariff19 n))

theorem quotient_table_lookup_RAM19 {n : Nat} (s : Flat19 n)
    (bound : ∀t∈s.tables,t.1≤3*n+3 ∧ t.2≤3*n+3) (i j : Fin n) (a b : Color) :
    BoundedRun queryProgram19 [pairVal (atomKey19 i a,atomKey19 j b),pairsVal s.tables] memPairBody
      (boolVal (physicalCellC19 s i j a b).1) (physicalCellC19 s i j a b).2 := by
  have hi:=i.isLt;have hj:=j.isLt;have ha:=a.isLt;have hb:=b.isLt
  obtain ⟨t,run,cost⟩:=memPair_body_execution queryProgram19 rfl (atomKey19 i a,atomKey19 j b) s.tables
    (3*n+3) (by dsimp only [atomKey19];omega) bound
  refine ⟨t,run,?_⟩
  have charged:=cost.trans (Nat.mul_le_mul_right _ (quotient_scan_tariff19 n))
  dsimp only [physicalCellC19,tableQueryC19]
  omega

end SmallDiameterColoring.D3C65.Gain.Physical19
