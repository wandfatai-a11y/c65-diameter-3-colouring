import SmallDiameterColoring.C65GainSamplingWholeData21
import SmallDiameterColoring.C65SamplingWholePolynomial20
import SmallDiameterColoring.C65SamplingChooseBudget20
namespace SmallDiameterColoring.D3C65.Gain.SamplingRAM21
open Exec D3 SIM14 SIM14.Propagation SIM14.Arithmetic SIM14.Family15
open SamplingCost19 SamplingRAM20 Physical19 Physical20
open SmallDiameterColoring.C65.Geometry17
set_option maxRecDepth 12000
set_option maxHeartbeats 2000000

def gainPrefixCoefficient21 : Nat := wholeFactorConstant20*(12*(preludeConstant19+30)+1)+1000

theorem gain_prefix_polynomial21 {n p : Nat} (P : Program) (G : EGraph n) (initial : Flat19 n)
    (hp : 0<p) (j : Nat) (hi : initial.domains.length ≤ 3*n) (he : G.edges.length ≤ n*n)
    (hpN : p ≤ 2*n) (hj : j ≤ 2*n) (seed : Sampling.Seed p) :
    chooseSeedFactor20 P n initial.domains.length G.edges.length p j*(chooseSeedC20 G initial.domains hp j).2+
      1000*(P.length+1)+seedFamilyFactor20 P n initial.domains.length G.edges.length p j*
      (seedFamily20 G initial.domains hp j seed).2+sampleFactor20 P n p j*(sampleC19 initial.domains hp seed j).2+
      muTime P n*(measure19 initial.domains).2+(add19 (measure19 initial.domains).1 1).2 ≤ 
    gainPrefixCoefficient21*(P.length+1)*(n+100)^170 := by
  let Z:=(n+100)^50
  let F:=wholeFactor20 P n initial.domains.length G.edges.length p j
  have choose:=choose_seed_physical_budget20 G initial.domains hp j n (Nat.le_refl _) hi he hpN hj
  have family:=seed_family_physical_budget20 G initial.domains hp j seed n (Nat.le_refl _) hi he hpN hj
  have initialBudget:=initial_physical_polynomial19 n n initial.domains.length G.edges.length p j
    (Nat.le_refl _) hi he hpN hj
  have sample:=sample_bound19 initial.domains hp seed j
  have measure:=measure_bound19 initial.domains
  have muBound : (measure19 initial.domains).1 ≤ n := by rw [measure_value19];exact D2.mu_le_vertices _
  have add : (add19 (measure19 initial.domains).1 1).2 ≤ 3+bitTariff19 (n+3) := by
    have raw:=operation_value_fee19 .add (measure19 initial.domains).1 1 (n+2) (by omega) (by omega) (by simp only [evalOp];omega)
    simpa only [Nat.add_assoc,Nat.reduceAdd] using raw
  have padding : (n+100)^48 ≤ Z := Nat.pow_le_pow_right (by omega) (by decide)
  have init50 : initialBudget19 n initial.domains.length G.edges.length p j ≤ preludeConstant19*Z :=
    le_trans initialBudget (Nat.mul_le_mul_left _ padding)
  have family50 : (seedFamily20 G initial.domains hp j seed).2 ≤ (preludeConstant19+10)*Z :=
    le_trans family (Nat.mul_le_mul_left _ padding)
  have tail : (sampleC19 initial.domains hp seed j).2+(measure19 initial.domains).2+
      (add19 (measure19 initial.domains).1 1).2 ≤ preludeConstant19*Z := by
    have raw : (sampleC19 initial.domains hp seed j).2+(measure19 initial.domains).2+
      (add19 (measure19 initial.domains).1 1).2 ≤ initialBudget19 n initial.domains.length G.edges.length p j := by
      unfold initialBudget19
      omega
    exact le_trans raw init50
  have factors : chooseSeedFactor20 P n initial.domains.length G.edges.length p j ≤ F ∧
      seedFamilyFactor20 P n initial.domains.length G.edges.length p j ≤ F ∧
      sampleFactor20 P n p j ≤ F ∧ muTime P n ≤ F ∧ 1 ≤ F := by
    dsimp only [F]
    unfold wholeFactor20
    omega
  have before : chooseSeedFactor20 P n initial.domains.length G.edges.length p j*(chooseSeedC20 G initial.domains hp j).2+
      1000*(P.length+1)+seedFamilyFactor20 P n initial.domains.length G.edges.length p j*
      (seedFamily20 G initial.domains hp j seed).2+sampleFactor20 P n p j*(sampleC19 initial.domains hp seed j).2+
      muTime P n*(measure19 initial.domains).2+(add19 (measure19 initial.domains).1 1).2 ≤ 
      F*((12*(preludeConstant19+30)+1)*Z)+1000*(P.length+1) := by
    have c:=Nat.mul_le_mul factors.1 choose
    have b:=Nat.mul_le_mul factors.2.1 family50
    have d:=Nat.mul_le_mul_right (sampleC19 initial.domains hp seed j).2 factors.2.2.1
    have m:=Nat.mul_le_mul_right (measure19 initial.domains).2 factors.2.2.2.1
    have a:=Nat.mul_le_mul_right (add19 (measure19 initial.domains).1 1).2 factors.2.2.2.2
    have tails:=Nat.mul_le_mul_left F tail
    change _ ≤ F*(10*(preludeConstant19+30)*Z) at c
    nlinarith only [c,b,d,m,a,tails]
  have bigF:=whole_factor_physical20 P n n initial.domains.length G.edges.length p j (Nat.le_refl _) hi he hpN hj
  have product:=Nat.mul_le_mul_right ((12*(preludeConstant19+30)+1)*Z) bigF
  have one : 1 ≤ (n+100)^170 := Nat.one_le_pow _ _ (by omega)
  have small:=Nat.mul_le_mul_left (1000*(P.length+1)) one
  rw [Nat.mul_one] at small
  calc
    _ ≤ F*((12*(preludeConstant19+30)+1)*Z)+1000*(P.length+1) := before
    _ ≤ (wholeFactorConstant20*(P.length+1)*(n+100)^120)*((12*(preludeConstant19+30)+1)*Z)+1000*(P.length+1)*(n+100)^170 := Nat.add_le_add product small
    _=gainPrefixCoefficient21*(P.length+1)*(n+100)^170 := by
      dsimp only [Z]
      rw [show (170:Nat)=120+50 by decide,pow_add]
      generalize (n+100)^120=X
      generalize (n+100)^50=Y
      unfold gainPrefixCoefficient21
      ring
end SmallDiameterColoring.D3C65.Gain.SamplingRAM21
