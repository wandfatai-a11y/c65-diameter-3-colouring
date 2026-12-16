import SmallDiameterColoring.C65OrdinaryComputedSelector20

namespace SmallDiameterColoring.D3C65.Ordinary20
open Exec Parameters18 SIM14 SIM14.Propagation SIM14.Arithmetic SIM14.Parameters
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000

def parameterCap20 (m : Nat) : Nat := 100*(m+10)^2
def parameterFee20 (m : Nat) : Nat := 1+(3*parameterCap20 m+1)^3

theorem parameter_sizes20 (m : Nat) :
    ell18 m≤m+3 ∧ m*ell18 m≤(m+10)^2 ∧
      q18 m≤32*(m*(m+3)+1) ∧ 32≤q18 m := by
  have ell : ell18 m≤m+3 := by
    have := Nat.log2_le_self (m+2)
    exact by simpa only [ell18,SmallDiameterColoring.C65.Parameters17.ell] using Nat.add_le_add_right this 1
  have root := Nat.sqrt_le_self (m*ell18 m)
  refine ⟨ell,by nlinarith,?_,?_⟩
  · change 32*(Nat.sqrt (m*ell18 m)+1)≤_
    nlinarith
  · change 32≤32*(Nat.sqrt (m*ell18 m)+1)
    omega

theorem parameter_scalar_bounds20 (m : Nat) :
    scalarCost .add m 2≤parameterFee20 m ∧
    scalarCost .add (Nat.log2 (m+2)) 1≤parameterFee20 m ∧
    scalarCost .mul m (ell18 m)≤parameterFee20 m ∧
    scalarCost .add (Nat.sqrt (m*ell18 m)) 1≤parameterFee20 m ∧
    scalarCost .mul 32 (Nat.sqrt (m*ell18 m)+1)≤parameterFee20 m ∧
    scalarCost .add m (q18 m)≤parameterFee20 m ∧
    scalarCost .sub (m+q18 m) 1≤parameterFee20 m ∧
    scalarCost .div (m+q18 m-1) (q18 m)≤parameterFee20 m ∧
    scalarCost .add (m*ell18 m) (q18 m)≤parameterFee20 m ∧
    scalarCost .sub (m*ell18 m+q18 m) 1≤parameterFee20 m ∧
    scalarCost .div (m*ell18 m+q18 m-1) (q18 m)≤parameterFee20 m := by
  have h := parameter_sizes20 m
  have root := Nat.sqrt_le_self (m*ell18 m)
  have log := Nat.log2_le_self (m+2)
  have hm : m≤parameterCap20 m := by unfold parameterCap20; nlinarith
  have hq : q18 m≤parameterCap20 m := by unfold parameterCap20; nlinarith [h.2.2.1]
  have hsum : m+q18 m≤parameterCap20 m := by unfold parameterCap20; nlinarith [h.2.2.1]
  have htsum : m*ell18 m+q18 m≤parameterCap20 m := by
    unfold parameterCap20
    nlinarith [h.1,h.2.2.1]
  have hsroot : 32*(Nat.sqrt (m*ell18 m)+1)≤parameterCap20 m := hq
  have hroot : Nat.sqrt (m*ell18 m)+1≤parameterCap20 m := by omega
  have one : 1≤parameterCap20 m := by unfold parameterCap20; nlinarith
  have two : 2≤parameterCap20 m := by unfold parameterCap20; nlinarith
  have thirty : 32≤parameterCap20 m := by unfold parameterCap20; nlinarith
  have logInput : Nat.log2 (m+2)≤parameterCap20 m := by unfold parameterCap20; nlinarith
  have ellBound : ell18 m≤parameterCap20 m := by unfold parameterCap20; nlinarith [h.1]
  have logOut : Nat.log2 (m+2)+1≤parameterCap20 m := by unfold parameterCap20; nlinarith
  have sum2 : m+2≤parameterCap20 m := by unfold parameterCap20; nlinarith
  have mulBound : m*ell18 m≤parameterCap20 m := by omega
  have rootBound : Nat.sqrt (m*ell18 m)≤parameterCap20 m := by omega
  have ddiv := Nat.div_le_self (m+q18 m-1) (q18 m)
  have ediv := Nat.div_le_self (m*ell18 m+q18 m-1) (q18 m)
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals apply scalarCost_bound <;> (try simp only [evalOp])
  all_goals first | assumption | omega


theorem parameter_fee_polynomial20 (m : Nat) : parameterFee20 m≤100000000*(m+10)^6 := by
  have sq : 1≤(m+10)^2 := Nat.one_le_pow _ _ (by omega)
  have six : 1≤(m+10)^6 := Nat.one_le_pow _ _ (by omega)
  have base : 3*parameterCap20 m+1≤301*(m+10)^2 := by unfold parameterCap20;omega
  have cube := Nat.pow_le_pow_left base 3
  unfold parameterFee20
  nlinarith [show (301*(m+10)^2)^3=301^3*(m+10)^6 by ring]

attribute [local irreducible] sqrtLoopTime20 ell18 q18

theorem thresholds_time_polynomial20 (P : Program) (m : Nat) :
    ellTime20 P m≤10000000000*(P.length+1)*(m+10)^18 ∧
    qTime20 P m≤1000000000000*(P.length+1)*(m+10)^18 ∧
    deltaTime20 P m≤10000000000000*(P.length+1)*(m+10)^18 ∧
    longTime20 P m≤10000000000000*(P.length+1)*(m+10)^18 := by
  have s2 : (2:Nat).size=2 := by simpa using (Nat.size_pow (n := 1))
  have s32 : (32:Nat).size=6 := by simpa using (Nat.size_pow (n := 5))
  let Z := m+10
  let S := (P.length+1)*Z^18
  have zpos : 1≤Z := by dsimp [Z];omega
  have oneS : 1≤S := by
    have h : 1≤Z^18 := Nat.one_le_pow _ _ zpos
    dsimp [S]
    nlinarith
  have power (k : Nat) (hk : k≤18) : Z^k≤S :=
    (Nat.pow_le_pow_right zpos hk).trans (Nat.le_mul_of_pos_left _ (by omega))
  have Psmall : P.length≤S := by
    have pp : P.length+1≤S := Nat.le_mul_of_pos_right _ (Nat.one_le_pow _ _ zpos)
    omega
  have PZ : Z*P.length≤S := by
    dsimp only [S]
    simpa only [Nat.mul_comm,pow_one] using Nat.mul_le_mul (Nat.le_add_right P.length 1) (Nat.pow_le_pow_right zpos (by decide : 1≤18))
  have fee := parameter_fee_polynomial20 m
  change parameterFee20 m≤100000000*Z^6 at fee
  have feeS : parameterFee20 m≤100000000*S := fee.trans (Nat.mul_le_mul_left _ (power 6 (by decide)))
  have scalar := parameter_scalar_bounds20 m
  have ceiling : scalarCeiling (m+5)≤parameterFee20 m := by
    unfold scalarCeiling parameterFee20
    apply Nat.add_le_add_left
    apply Nat.pow_le_pow_left
    unfold parameterCap20
    nlinarith
  have logBound := logTime_bound P (m+2)
  simp only [show m+2+3=m+5 by omega] at logBound
  have ellBound : ellTime20 P m≤Z*(P.length+30+3*parameterFee20 m)+2*parameterFee20 m+P.length+20 := by
    have log' : logTime P (m+2)≤Z*(P.length+30+3*parameterFee20 m) :=
      logBound.trans (Nat.mul_le_mul (by dsimp [Z];omega) (by omega))
    unfold ellTime20
    simp only [s2,s32,Nat.size_one]
    omega
  have ell : ellTime20 P m≤10000000000*S := by
    apply ellBound.trans
    have bound : Z*(P.length+30+3*parameterFee20 m)+2*parameterFee20 m+P.length+20≤
        Z*(P.length+30+3*(100000000*Z^6))+2*(100000000*Z^6)+P.length+20 := by gcongr
    apply bound.trans
    have p1 := power 1 (by decide)
    have p6 := power 6 (by decide)
    have p7 := power 7 (by decide)
    simp only [pow_one] at p1
    ring_nf at PZ ⊢
    omega
  have root := sqrt_time_polynomial20 P (m*ell18 m)
  have tBound : m*ell18 m+3≤Z^2 := by have h := (parameter_sizes20 m).1;dsimp [Z];nlinarith
  have rootBase : (m*ell18 m+3)^7≤Z^14 := by
    calc
      _≤(Z^2)^7 := Nat.pow_le_pow_left tBound _
      _=Z^14 := by rw [←pow_mul]
  have rootMajorant : 10000*(P.length+1)*(m*ell18 m+3)^7≤10000*S := by
    simpa only [S,Nat.mul_assoc] using Nat.mul_le_mul_left (10000*(P.length+1))
      (rootBase.trans (Nat.pow_le_pow_right zpos (by decide : 14≤18)))
  have rootS : sqrtLoopTime20 P (m*ell18 m) (m*ell18 m)+P.length+6≤10000*S :=
    Nat.le_trans root rootMajorant
  have q : qTime20 P m≤1000000000000*S := by
    unfold qTime20
    simp only [s2,s32,Nat.size_one]
    omega
  have delta : deltaTime20 P m≤10000000000000*S := by
    unfold deltaTime20 ceilTime20
    simp only [s2,s32,Nat.size_one]
    omega
  have long : longTime20 P m≤10000000000000*S := by
    unfold longTime20 ceilTime20
    simp only [s2,s32,Nat.size_one]
    omega
  simpa only [S,Z,Nat.mul_assoc] using And.intro ell (And.intro q (And.intro delta long))

end SmallDiameterColoring.D3C65.Ordinary20
