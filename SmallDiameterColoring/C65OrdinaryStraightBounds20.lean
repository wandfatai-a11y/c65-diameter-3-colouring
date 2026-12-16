import SmallDiameterColoring.C65OrdinaryStraight20

namespace SmallDiameterColoring.D3C65.Ordinary20
open Exec Preliminary18 SIM14 SIM14.Propagation
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

def straightConstant20 (P : Program) : Nat := 10000000000000000000000*(P.length+1)+
  (P.length+1)*Ordinary19.b4InequalityConstant19

theorem straight_time_polynomial20 (P : Program) (n L : Nat) (hL : L≤3*n) :
    straightTime20 P n L≤straightConstant20 P*(n+5)^14 := by
  have positive : 1≤(n+5)^14 := Nat.one_le_pow _ _ (by omega)
  have power (k : Nat) (hk : k≤14) : (n+5)^k≤(n+5)^14 := Nat.pow_le_pow_right (by omega) hk
  have b2 := (b2ChildrenTime_polynomial15 P n).trans
    (Nat.mul_le_mul_left _ (power 12 (by decide)))
  have b3 := b3_children_time_polynomial20 P n L hL
  have b1 : 1000000000000*(P.length+1)*(n+5)^10+4*(P.length+30)+3*P.length+100≤
      (1000000000000*(P.length+1)+7*P.length+220)*(n+5)^14 := by
    have first := Nat.mul_le_mul_left (1000000000000*(P.length+1)) (power 10 (by decide))
    have rest := Nat.mul_le_mul_left (7*P.length+220) positive
    nlinarith
  have b4 := Nat.mul_le_mul_left ((P.length+1)*Ordinary19.b4InequalityConstant19) (power 11 (by decide))
  have overhead := Nat.mul_le_mul_left (P.length+10000) positive
  unfold straightTime20 straightConstant20
  nlinarith

theorem straight_closed_polynomial_eval20 {n : Nat} (G : EGraph n) (s : State n)
    (hs : s.length≤3*n) (he : G.edges.length≤n*n) (r : Choice18 n) :
    BoundedRun straightProgram20 [edgesVal G,stateVal s,choiceVal20 r,.nat n] straightBody20
      (statesVal15 (straightChildren18 G s r)) (straightConstant20 straightProgram20*(n+5)^14) := by
  obtain ⟨t,run,bound⟩ := straight_closed_eval20 G s hs he r
  exact ⟨t,run,bound.trans (straight_time_polynomial20 _ _ _ hs)⟩

end SmallDiameterColoring.D3C65.Ordinary20
