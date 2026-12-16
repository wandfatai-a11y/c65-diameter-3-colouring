import SmallDiameterColoring.C65GainQuotientDomainCell20

namespace SmallDiameterColoring.D3C65.Gain.Physical20
open Exec SIM14 SIM14.Propagation Physical19
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

theorem quotient_domain_cell_polynomial20 {n : Nat} (s : Flat19 n) (ht : s.tables.length≤9*n*n) :
    quotientDomainCellFee20 s≤1000000000000000000000000000000*(n+10)^12 := by
  have len : quotientDomainProgram20.length=88:=rfl
  have unaryLen : unaryScanProgram20.length=87:=rfl
  have range:=Arithmetic.rangeTime_bound quotientDomainProgram20 n
  have contained : (9*n*n+1)*externalScanUnit20 s≤quotientCellFee20 s := by
    have pos : 0<quotientCellProgram20.length+1 := by omega
    have paid:=Nat.le_mul_of_pos_left ((9*n*n+1)*externalScanUnit20 s) pos
    unfold quotientCellFee20
    omega
  have scan:=contained.trans (quotient_cell_polynomial20 s ht)
  have expanded : quotientDomainCellFee20 s≤
      (n+1)^2*(3*88+50+2*Arithmetic.scalarCeiling n)+89*100000*(n+3)^5+
      89*((n+1)*(88*1000000000000*(n+10)^6+2*87+200))+
      89*(100000000000000000000*(n+10)^10)+4*88+300 := by
    unfold quotientDomainCellFee20 unaryScanUnit20
    rw [len,unaryLen] at *
    gcongr
  apply expanded.trans
  unfold Arithmetic.scalarCeiling
  ring_nf
  omega

end SmallDiameterColoring.D3C65.Gain.Physical20
