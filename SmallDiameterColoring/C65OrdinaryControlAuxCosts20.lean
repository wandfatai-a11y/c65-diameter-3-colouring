import SmallDiameterColoring.C65OrdinaryControlAccounting20
import SmallDiameterColoring.C65SamplingForestPolynomial20

namespace SmallDiameterColoring.D3C65.OrdinaryControl20
open Exec SIM14 SIM14.Arithmetic SIM14.Family15 Solver18 Reconstruction20 SamplingRAM20 SamplingCost19
set_option maxRecDepth 12000
set_option maxHeartbeats 2000000

def rejectCoefficient20 : Nat :=100000000000000000000000000000000

def frameCoefficient20 : Nat :=1000000000000*(reconstructionProgram20.length+1)+101

def scanCoefficient20 : Nat :=frameCoefficient20+204

theorem reject_budget_polynomial20 (n L N : Nat) (hn:n≤N) (hl:L≤3*N) :
    rejectBudget19 n L≤100000000*(N+100)^6 := by
  have mono:rejectBudget19 n L≤rejectBudget19 N (3*N) :=by
    unfold rejectBudget19 rangeBudget19 ternaryBudget19 pairFee19 indexBits19 bitTariff19 scalarCeiling
    gcongr <;> omega
  apply mono.trans
  unfold rejectBudget19 rangeBudget19 ternaryBudget19 pairFee19 indexBits19 bitTariff19 scalarCeiling
  ring_nf
  omega

theorem reject_fee_polynomial20 (P : Program) (p : Problem18) (N : Nat)
    (hn:p.vertices≤N) (hl:p.state.length≤3*N) :
    rejectFee20 P p≤rejectCoefficient20*(P.length+1)*(N+100)^18 := by
  have factor:rejectFactor20 P p.vertices≤forestFactor20 P p.vertices :=by
    simp only [forestFactor20,phaseFactor20,loopFactor,growFactor20]
    omega
  have fact:=factor.trans (forest_factor_physical20 P p.vertices N hn)
  have count:=(reject_bound19 p.state).trans (reject_budget_polynomial20 _ _ N hn hl)
  unfold rejectFee20
  calc
    _≤(1000000000000000000000000*(P.length+1)*(N+100)^12)*(100000000*(N+100)^6):=
      Nat.mul_le_mul fact count
    _=rejectCoefficient20*(P.length+1)*(N+100)^18:=by unfold rejectCoefficient20;ring

theorem frame_padding20 (A K Y : Nat) (hy:1≤Y) :
    (K+1)*(A*Y)+K+100≤(A+101)*(K+1)*Y :=by
  have scaled:=Nat.mul_le_mul_left (K+1) hy
  simp only [Nat.mul_one] at scaled
  nlinarith

theorem frame_fee_polynomial20 (P : Program) (n N : Nat) (hn:n≤N) :
    frameFee20 P n≤frameCoefficient20*(P.length+1)*(N+100)^8 :=by
  have lift:liftTime20 reconstructionProgram20 n≤1000000000000*(reconstructionProgram20.length+1)*(N+100)^8 :=
    (lift_time_polynomial20 _ _).trans
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 8))
  have lifted:=Nat.mul_le_mul_left (P.length+1) lift
  have positive:1≤(N+100)^8:=Nat.one_le_pow _ _ (by omega)
  have pad:=frame_padding20 (1000000000000*(reconstructionProgram20.length+1)) P.length ((N+100)^8) positive
  unfold frameFee20 frameCoefficient20
  omega

theorem scan_padding20 (F A K Y : Nat) (fee:F≤A*(K+1)*Y) (hy:1≤Y) :
    F+4*K+200≤(A+204)*(K+1)*Y :=by
  have scaled:=Nat.mul_le_mul_left (K+1) hy
  simp only [Nat.mul_one] at scaled
  nlinarith

theorem scan_fee_polynomial20 (P : Program) (n N : Nat) (hn:n≤N) :
    scanFee20 P n≤scanCoefficient20*(P.length+1)*(N+100)^8 :=by
  have frame:=frame_fee_polynomial20 P n N hn
  have positive:1≤(N+100)^8:=Nat.one_le_pow _ _ (by omega)
  have pad:=scan_padding20 (frameFee20 P n) frameCoefficient20 P.length ((N+100)^8) frame positive
  unfold scanFee20 returnedFee20 scanCoefficient20
  omega

theorem solve_overhead_polynomial20 (P : Program) (fuel N : Nat) (hf:fuel≤N+1) :
    solveOverhead20 P fuel≤1000000*(P.length+1)*(N+100)^3 :=by
  have eqB:scalarCost .eq fuel 0≤scalarCeiling (N+3) :=by
    apply scalarCost_bound <;> (try simp only [evalOp]) <;> (try split) <;> omega
  have subB:scalarCost .sub fuel 1≤scalarCeiling (N+3) :=by
    apply scalarCost_bound <;> (try simp only [evalOp]) <;> omega
  have padded:4*P.length+2*scalarCeiling (N+3)+200≤1000000*(P.length+1)*(N+100)^3 :=by
    unfold scalarCeiling
    generalize P.length=K
    ring_nf
    omega
  unfold solveOverhead20
  omega

theorem leaf_fee_polynomial20 (P : Program) (p : Problem18) (N : Nat) (hn:p.vertices≤N) :
    leafFee20 P p≤Ordinary20.leafOutputCoefficient20*(P.length+1)*(N+100)^32*(1+3^p.measure)^4 :=by
  have vertices:(p.vertices+10)^32≤(N+100)^32:=Nat.pow_le_pow_left (by omega) 32
  have degree:(3^p.measure+1)^2≤(1+3^p.measure)^4 :=by
    rw [Nat.add_comm (3^p.measure) 1]
    exact Nat.pow_le_pow_right (by positivity) (by decide)
  have bounds:=Nat.mul_le_mul (Nat.mul_le_mul_left ((P.length+1)*Ordinary20.leafOutputCoefficient20) vertices) degree
  simpa only [leafFee20,Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using bounds

end SmallDiameterColoring.D3C65.OrdinaryControl20
