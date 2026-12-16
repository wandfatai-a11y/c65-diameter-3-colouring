import SmallDiameterColoring.C65SamplingArgmax19

namespace SmallDiameterColoring.D3C65.SamplingCost19
open Exec D3 Sampling
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

theorem choose_seed_uniform_polynomial19 (N : Nat) (hN : 1≤N) :
    chooseSeedBudget19 N N N N N≤1000000000000000*N^24 := by
  have h0 : N^0≤N^24 := Nat.pow_le_pow_right (by omega) (by decide)
  have h1 : N^1≤N^24 := Nat.pow_le_pow_right (by omega) (by decide)
  have h2 : N^2≤N^24 := Nat.pow_le_pow_right (by omega) (by decide)
  have h3 : N^3≤N^24 := Nat.pow_le_pow_right (by omega) (by decide)
  have h4 : N^4≤N^24 := Nat.pow_le_pow_right (by omega) (by decide)
  have h5 : N^5≤N^24 := Nat.pow_le_pow_right (by omega) (by decide)
  have h6 : N^6≤N^24 := Nat.pow_le_pow_right (by omega) (by decide)
  have h7 : N^7≤N^24 := Nat.pow_le_pow_right (by omega) (by decide)
  have h8 : N^8≤N^24 := Nat.pow_le_pow_right (by omega) (by decide)
  have h9 : N^9≤N^24 := Nat.pow_le_pow_right (by omega) (by decide)
  have h10 : N^10≤N^24 := Nat.pow_le_pow_right (by omega) (by decide)
  have h11 : N^11≤N^24 := Nat.pow_le_pow_right (by omega) (by decide)
  have h12 : N^12≤N^24 := Nat.pow_le_pow_right (by omega) (by decide)
  have h13 : N^13≤N^24 := Nat.pow_le_pow_right (by omega) (by decide)
  have h14 : N^14≤N^24 := Nat.pow_le_pow_right (by omega) (by decide)
  have h15 : N^15≤N^24 := Nat.pow_le_pow_right (by omega) (by decide)
  have h16 : N^16≤N^24 := Nat.pow_le_pow_right (by omega) (by decide)
  have h17 : N^17≤N^24 := Nat.pow_le_pow_right (by omega) (by decide)
  have h18 : N^18≤N^24 := Nat.pow_le_pow_right (by omega) (by decide)
  have h19 : N^19≤N^24 := Nat.pow_le_pow_right (by omega) (by decide)
  have h20 : N^20≤N^24 := Nat.pow_le_pow_right (by omega) (by decide)
  have h21 : N^21≤N^24 := Nat.pow_le_pow_right (by omega) (by decide)
  have h22 : N^22≤N^24 := Nat.pow_le_pow_right (by omega) (by decide)
  have h23 : N^23≤N^24 := Nat.pow_le_pow_right (by omega) (by decide)
  simp only [Nat.pow_zero,Nat.pow_one] at h0 h1
  simp only [chooseSeedBudget19,scoreBudget19,familyBudget19,markedRowsBudget19,markedBudget19,labelBudget19,labelMagnitude19,indexBudget19,ternariesBudget19,measureBudget19,cutoffRowBudget19,cutoffBits19,massBits19,endpointBudget19,preparationBudget19,pathsBudget19,canonicalBudget19,testBudget19,exactBudget19,radiusBudget19,orientedBudget19,rawBudget19,degreeBudget19,interiorBudget19,ternaryBudget19,edgeBudget19,seedsBudget19,pairsBudget19,rangeBudget19,pairFee19,indexBits19,bitTariff19,factorialBudget19,arithmeticBits19,SIM14.Arithmetic.scalarCeiling]
  ring_nf
  omega

theorem choose_seed_polynomial19 (n L e p j : Nat) :
    chooseSeedBudget19 n L e p j≤1000000000000000*(n+L+e+p+j+100)^24 := by
  have mono : chooseSeedBudget19 n L e p j≤
      chooseSeedBudget19 (n+L+e+p+j+100) (n+L+e+p+j+100) (n+L+e+p+j+100) (n+L+e+p+j+100) (n+L+e+p+j+100) := by
    simp only [chooseSeedBudget19,scoreBudget19,familyBudget19,markedRowsBudget19,markedBudget19,labelBudget19,labelMagnitude19,indexBudget19,ternariesBudget19,measureBudget19,cutoffRowBudget19,cutoffBits19,massBits19,endpointBudget19,preparationBudget19,pathsBudget19,canonicalBudget19,testBudget19,exactBudget19,radiusBudget19,orientedBudget19,rawBudget19,degreeBudget19,interiorBudget19,ternaryBudget19,edgeBudget19,seedsBudget19,pairsBudget19,rangeBudget19,pairFee19,indexBits19,bitTariff19,factorialBudget19,arithmeticBits19,SIM14.Arithmetic.scalarCeiling]
    gcongr <;> omega
  exact mono.trans (choose_seed_uniform_polynomial19 _ (by omega))

theorem choose_seed_total_cost19 {n p : Nat} (G : EGraph n) (s : State n) (hp : 0<p) (j : Nat) :
    (chooseSeed19 G s hp j).2≤1000000000000000*(n+s.length+G.edges.length+p+j+100)^24 :=
  (choose_seed_bound19 G s hp j).trans (choose_seed_polynomial19 n s.length G.edges.length p j)

end SmallDiameterColoring.D3C65.SamplingCost19
