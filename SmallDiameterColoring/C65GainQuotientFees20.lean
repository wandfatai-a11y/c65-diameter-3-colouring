import SmallDiameterColoring.C65GainQuotientCell20

namespace SmallDiameterColoring.D3C65.Gain.Physical20
open Exec SIM14 SIM14.Propagation Physical19
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

theorem quotient_cell_polynomial20 {n : Nat} (s : Flat19 n) (ht : s.tables.length≤9*n*n) :
    quotientCellFee20 s≤100000000000000000000*(n+10)^10 := by
  have l73 : gainTerminalProgram20.length=73:=rfl
  have l78 : quotientQueryProgram20.length=78:=rfl
  have l79 : externalProgram20.length=79:=rfl
  have l80 : externalScanProgram20.length=80:=rfl
  have l81 : quotientCellProgram20.length=81:=rfl
  let small:=1+(3*(n+4)+1)^3
  let F : Nat→Nat := fun T => 82*100000*(n+3)^5+
    82*((9*n*n+1)*(81*(10*small+80*(2*paletteTariff20 n+79*cellFee20 n*(T+1)+334)+737)+460))+
    small+362
  have expression : quotientCellFee20 s=F s.tables.length := by
    unfold quotientCellFee20 externalScanUnit20 externalUniformFee20 mappedCellFee20
    rw [l78,l79,l80,l81]
    dsimp only [F,small]
    ring
  have mono : Monotone F := by
    intro a b hab
    dsimp only [F]
    gcongr
  rw [expression]
  apply (mono ht).trans
  dsimp only [F,small]
  unfold paletteTariff20 cellFee20 memFactor eqBudget
  rw [l73]
  ring_nf
  omega

end SmallDiameterColoring.D3C65.Gain.Physical20
