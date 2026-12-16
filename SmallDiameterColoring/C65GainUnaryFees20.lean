import SmallDiameterColoring.C65GainQuotientTablesRAM20

namespace SmallDiameterColoring.D3C65.Gain.Physical20
open Exec SIM14 SIM14.Propagation Physical19 Reconstruction19
set_option maxRecDepth 10000
set_option maxHeartbeats 1000000

theorem unary_fee_polynomial20 {k : Nat} (s : Flat19 (k+1)) (x y : Fin (k+1))
    (p : PaletteWords19) (u : Fin k) (a : Color) (i : Fin (k+1))
    (hl : s.domains.length≤3*(k+1)) (ht : s.tables.length≤9*(k+1)*(k+1)) :
    unaryFee20 s x y u a i≤1000000000000*(k+1+10)^6 := by
  have source:=quotientUnary_cost19 s x y p u a i
  have ownerPart : ownerTariff19 x.val y.val i.val+
      scalarCost .eq (ownerNat19 x.val y.val i.val) u.val≤(quotientUnaryC19 s x y p u a i).2 := by
    dsimp only [quotientUnaryC19,ownerQueryC19]
    omega
  have first : unaryFee20 s x y u a i≤quotientUnit19 s+paletteTariff20 (k+1)+
      memFactor quotientQueryProgram20 (3*(k+1)+3)*(s.domains.length+1)+3*quotientQueryProgram20.length+200 := by
    unfold unaryFee20
    omega
  have paid : quotientUnit19 s≤scanTariff19 (k+1)*(3*(k+1)+9*(k+1)*(k+1)+20)+100 := by
    unfold quotientUnit19
    gcongr
  have len : quotientQueryProgram20.length=78:=rfl
  have second : quotientUnit19 s+paletteTariff20 (k+1)+
      memFactor quotientQueryProgram20 (3*(k+1)+3)*(s.domains.length+1)+3*quotientQueryProgram20.length+200≤
      scanTariff19 (k+1)*(3*(k+1)+9*(k+1)*(k+1)+20)+100+paletteTariff20 (k+1)+
      memFactor quotientQueryProgram20 (3*(k+1)+3)*(3*(k+1)+1)+3*quotientQueryProgram20.length+200 := by
    gcongr
  apply (first.trans second).trans
  unfold scanTariff19 paletteTariff20 memFactor eqBudget
  rw [len]
  ring_nf
  omega

end SmallDiameterColoring.D3C65.Gain.Physical20
