import SmallDiameterColoring.C65GainQuotientDomainsRAM20

namespace SmallDiameterColoring.D3C65.Gain.Physical20
open Exec SIM14 SIM14.Propagation SIM14.Family15 Physical19
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

theorem quotient_domains_polynomial20 {k : Nat} (s : Flat19 (k+1)) (x y : Fin (k+1)) (ne : x≠y)
    (p : PaletteWords19) (hl : s.domains.length≤3*(k+1)) (ht : s.tables.length≤9*(k+1)*(k+1)) :
    quotientDomainsFee20 s x y p≤1000000000000000000000000000000000000000000000000000000000000*(k+11)^24 := by
  have source:=quotient_cost19 s x y ne p hl ht
  have domains : (quotientDomainsC19 s x y p).2≤1000000000*(k+4)^10 := by
    change (quotientDomainsC19 s x y p).2+(quotientTablesC19 s x y p).2+100*(k+4)^3≤_ at source
    omega
  have arith:=Arithmetic.scalarCost_bound .add k 1 (k+3) (by omega) (by omega) (by simp only [evalOp];omega)
  have len : quotientDomainsProgram20.length=93:=rfl
  have atomLen : atomsProgram20.length=90:=rfl
  have range:=Arithmetic.rangeTime_bound atomsProgram20 k
  have expanded : quotientDomainsFee20 s x y p≤
      94*((k+1)^2*(3*90+50+2*Arithmetic.scalarCeiling k)+(5+k*(90+31))+2*90+9)+
      (94*1000000000000000000000000000000*(k+1+10)^12+93+100+4*93+100)*
        (1000000000*(k+4)^10+1)+(1+(3*(k+3)+1)^3)+2*93+100 := by
    unfold quotientDomainsFee20 domainAdapterFactor20 loopFactor atomsTime20
    rw [len,atomLen] at *
    gcongr
  apply expanded.trans
  unfold Arithmetic.scalarCeiling
  ring_nf
  omega

end SmallDiameterColoring.D3C65.Gain.Physical20
