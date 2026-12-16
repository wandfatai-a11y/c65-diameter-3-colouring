import SmallDiameterColoring.C65SamplingPaths19

namespace SmallDiameterColoring.D3C65.SamplingCost19
open Exec D3 SIM14 IntegerWeights18
open SmallDiameterColoring.C65.Geometry17
set_option maxHeartbeats 2000000

def weightedPaths19 {n : Nat} (G : EGraph n) (s : State n) : Costed.Run (List (Route n × Nat)) :=
  let paths := selectedPaths19 G s
  let D := factorialC19 n
  let weights := Costed.mapM (fun r => let d:=degree19 G s r.a; let w:=div19 D.1 d.1
    ((r,w.1),d.2+w.2+1)) paths.1
  (weights.1,paths.2+D.2+weights.2+2)

theorem weighted_paths_value19 {n : Nat} (G : EGraph n) (s : State n) :
    (weightedPaths19 G s).1=(selectedPaths G s).map (fun r => (r,routeNumerator18 G s r)) := by
  simp only [weightedPaths19,Costed.mapM_value,factorial_value19,degree_value19,div_value19,
    selected_paths_value19,routeNumerator18,inverseNumerator18]

theorem route_division_fee19 {n : Nat} (G : EGraph n) (s : State n) (r : Route n) :
    (div19 (factorialC19 n).1 (degree19 G s r.a).1).2≤3+bitTariff19 (arithmeticBits19 n) := by
  have cap:=denominator_binary18 n
  have small : degreeU G s r.a≤denominator18 n :=
    (IntegerWeights18.degree_bound18 G s r.a).trans (Nat.self_le_factorial n)
  have a : (denominator18 n).size≤arithmeticBits19 n := size_power_bound19 cap
  have b : (degreeU G s r.a).size≤arithmeticBits19 n := size_power_bound19 (small.trans cap)
  have c : (evalOp .div (denominator18 n) (degreeU G s r.a)).size≤arithmeticBits19 n :=
    size_power_bound19 ((Nat.div_le_self _ _).trans cap)
  have fee:=scalar_size_bound19 .div (denominator18 n) (degreeU G s r.a) _ a b c
  simp only [div19,natOp19,factorial_value19,degree_value19]
  omega

def preparationBudget19 (n L e : Nat) : Nat := pathsBudget19 n L e+factorialBudget19 n+
  n*n*(degreeBudget19 n L e+bitTariff19 (arithmeticBits19 n)+7)+3

theorem weighted_paths_bound19 {n : Nat} (G : EGraph n) (s : State n) :
    (weightedPaths19 G s).2≤preparationBudget19 n s.length G.edges.length := by
  have scan:=Costed.mapM_bound (fun r:Route n => let d:=degree19 G s r.a
      let w:=div19 (factorialC19 n).1 d.1; ((r,w.1),d.2+w.2+1)) (selectedPaths19 G s).1
    (degreeBudget19 n s.length G.edges.length+bitTariff19 (arithmeticBits19 n)+4) (by
      intro r hr
      have d:=degree_bound19 G s r.a
      have w:=route_division_fee19 G s r
      dsimp only
      omega)
  have count : (selectedPaths19 G s).1.length≤n*n := by rw [selected_paths_value19]; exact selected_length_bound G s
  have scan':=scan.trans (Nat.add_le_add_right (Nat.mul_le_mul_right _ count) 1)
  dsimp only at scan scan'
  have paths:=selected_paths_bound19 G s
  have D:=factorial_bound19 n
  unfold weightedPaths19 preparationBudget19
  dsimp only
  nlinarith

theorem weighted_route_bits19 {n : Nat} (G : EGraph n) (s : State n) (entry : Route n × Nat)
    (member : entry∈(weightedPaths19 G s).1) : entry.2.size≤arithmeticBits19 n := by
  rw [weighted_paths_value19] at member
  obtain ⟨r,hr,eq⟩:=List.mem_map.mp member
  subst entry
  exact size_power_bound19 ((numerator_le18 n (degreeU G s r.a)).trans (denominator_binary18 n))


theorem preparation_uniform_polynomial19 (N : Nat) (hN : 1≤N) :
    preparationBudget19 N N N≤1000000000*N^16 := by
  have h0 : N^0≤N^16 := Nat.pow_le_pow_right (by omega) (by decide)
  have h1 : N^1≤N^16 := Nat.pow_le_pow_right (by omega) (by decide)
  have h2 : N^2≤N^16 := Nat.pow_le_pow_right (by omega) (by decide)
  have h3 : N^3≤N^16 := Nat.pow_le_pow_right (by omega) (by decide)
  have h4 : N^4≤N^16 := Nat.pow_le_pow_right (by omega) (by decide)
  have h5 : N^5≤N^16 := Nat.pow_le_pow_right (by omega) (by decide)
  have h6 : N^6≤N^16 := Nat.pow_le_pow_right (by omega) (by decide)
  have h7 : N^7≤N^16 := Nat.pow_le_pow_right (by omega) (by decide)
  have h8 : N^8≤N^16 := Nat.pow_le_pow_right (by omega) (by decide)
  have h9 : N^9≤N^16 := Nat.pow_le_pow_right (by omega) (by decide)
  have h10 : N^10≤N^16 := Nat.pow_le_pow_right (by omega) (by decide)
  have h11 : N^11≤N^16 := Nat.pow_le_pow_right (by omega) (by decide)
  have h12 : N^12≤N^16 := Nat.pow_le_pow_right (by omega) (by decide)
  have h13 : N^13≤N^16 := Nat.pow_le_pow_right (by omega) (by decide)
  have h14 : N^14≤N^16 := Nat.pow_le_pow_right (by omega) (by decide)
  have h15 : N^15≤N^16 := Nat.pow_le_pow_right (by omega) (by decide)
  simp only [Nat.pow_zero,Nat.pow_one] at h0 h1
  simp only [preparationBudget19,pathsBudget19,canonicalBudget19,testBudget19,exactBudget19,radiusBudget19,orientedBudget19,rawBudget19,degreeBudget19,interiorBudget19,ternaryBudget19,edgeBudget19,pairsBudget19,rangeBudget19,pairFee19,indexBits19,bitTariff19,factorialBudget19,arithmeticBits19,SIM14.Arithmetic.scalarCeiling]
  ring_nf
  omega

theorem preparation_polynomial19 (n L e : Nat) :
    preparationBudget19 n L e≤1000000000*(n+L+e+10)^16 := by
  have monotone : preparationBudget19 n L e≤preparationBudget19 (n+L+e+10) (n+L+e+10) (n+L+e+10) := by
    simp only [preparationBudget19,pathsBudget19,canonicalBudget19,testBudget19,exactBudget19,radiusBudget19,orientedBudget19,rawBudget19,degreeBudget19,interiorBudget19,ternaryBudget19,edgeBudget19,pairsBudget19,rangeBudget19,pairFee19,indexBits19,bitTariff19,factorialBudget19,arithmeticBits19,SIM14.Arithmetic.scalarCeiling]
    gcongr <;> omega
  exact monotone.trans (preparation_uniform_polynomial19 _ (by omega))

end SmallDiameterColoring.D3C65.SamplingCost19
