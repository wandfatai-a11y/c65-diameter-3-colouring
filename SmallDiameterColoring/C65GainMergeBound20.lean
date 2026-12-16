import SmallDiameterColoring.C65GainMergeRAM20

namespace SmallDiameterColoring.D3C65.Gain.Physical20
open Exec SIM14 SIM14.Propagation Physical19
set_option maxRecDepth 10000
set_option maxHeartbeats 3000000

theorem quotient_physical_polynomial20 {k : Nat} (s : Flat19 (k+1)) (x y : Fin (k+1)) (ne : x≠y)
    (p : PaletteWords19) (hl : s.domains.length≤3*(k+1)) (ht : s.tables.length≤9*(k+1)*(k+1)) :
    quotientPhysicalFee20 s x y p≤10^70*(k+11)^30 := by
  have domains:=quotient_domains_polynomial20 s x y ne p hl ht
  have tables:=quotient_tables_polynomial20 s x y ne p hl ht
  have len : mergeProgram20.length=95:=rfl
  have expanded : quotientPhysicalFee20 s x y p≤
      96*(10^60*(k+11)^24+10^40*(k+11)^22)+2*95+100 := by
    unfold quotientPhysicalFee20
    rw [len]
    gcongr
    · norm_num only [Nat.reducePow]
      exact domains
    · norm_num only [Nat.reducePow]
      exact tables
  apply expanded.trans
  ring_nf
  omega

theorem merge_physical_polynomial20 {k : Nat} (s : Flat19 (k+1)) (x y : Fin (k+1)) (ne : x≠y)
    (p : PaletteWords19) (hl : s.domains.length≤3*(k+1)) (ht : s.tables.length≤9*(k+1)*(k+1)) :
    mergePhysicalFee20 s x y p≤10^80*(k+11)^32 := by
  have quotient:=quotient_physical_polynomial20 s x y ne p hl ht
  have len : mergeProgram20.length=95:=rfl
  have expanded : mergePhysicalFee20 s x y p≤10^70*(k+11)^30+96*1000000000000*(k+3)^8+2*95+100 := by
    unfold mergePhysicalFee20
    rw [len]
    omega
  apply expanded.trans
  ring_nf
  omega

/-- A closed operational merge, with materialized output before closure and
before subsequent recursion. Adjacent pairs and arbitrary transposed cells are
allowed; there is no ordinary-colouring or free ancestral-query assumption. -/
theorem merge_operational_contract20 {k : Nat} (s : Flat19 (k+1)) (x y : Fin (k+1)) (ne : x≠y)
    (p : PaletteWords19) (hl : s.domains.length≤3*(k+1)) (ht : s.tables.length≤9*(k+1)*(k+1))
    (bound : ∀z∈s.tables,z.1≤3*(k+1)+3 ∧ z.2≤3*(k+1)+3) :
    decode19 (mergeC19 s x y ne p).1=Phase18.mergeGain18 (decode19 s) x y ne p.spec ∧
    ∃ticks,Eval mergeProgram20 [.nat k,.nat x.val,.nat y.val,tripleValue20 (paletteTriple20 p),stateVal s.domains,pairsVal s.tables]
      mergeBody20 (flatValue20 (mergeC19 s x y ne p).1) ticks ∧ ticks≤10^80*(k+11)^32 := by
  refine ⟨merge_source19 s x y ne p,?_⟩
  obtain ⟨t,run,cost⟩:=merge_physical_execution20 s x y ne p hl ht bound
  exact ⟨t,run,cost.trans (merge_physical_polynomial20 s x y ne p hl ht)⟩

end SmallDiameterColoring.D3C65.Gain.Physical20
