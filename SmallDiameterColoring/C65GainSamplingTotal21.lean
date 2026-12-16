import SmallDiameterColoring.C65GainSamplingForestPolynomial21
import SmallDiameterColoring.C65GainSamplingPrefix21
import SmallDiameterColoring.C65GainSamplingWholeData21
import SmallDiameterColoring.C65GainSamplingVisits21

namespace SmallDiameterColoring.D3C65.Gain.SamplingRAM21
open Exec D3 SIM14 SIM14.Propagation SIM14.Arithmetic SIM14.Family15
open SamplingCost19 SamplingRAM20 Physical19 Physical20 Control21
open SmallDiameterColoring.C65.Geometry17
set_option maxHeartbeats 1500000
set_option maxRecDepth 12000

/-- Includes every forest address, including rejected sampled roots. -/
def sampledGainVisits21 {n p : Nat} (G : EGraph n) (initial : Flat19 n) (hp : 0<p) (j : Nat) : Nat :=
  ((sampleForestGain21 G initial hp j).map forestAddresses19).getD 0

def gainSamplerPolynomialCoefficient21 (P : Program) : Nat :=
  gainPrefixCoefficient21*(P.length+1)+gainForestPolynomialCoefficient21 P

private theorem sampler_distribute21 (a b q v : Nat) :
    a*q*v+b*q*v=(a+b)*q*v := by ring

private theorem sampler_prefix_lower21 (a b c d e : Nat) : a≤a+b+c+d+e := by omega

private theorem sampler_prefix_pad21 (a b q : Nat) : a*q≤(a+b)*q :=
  Nat.mul_le_mul_right q (Nat.le_add_right a b)

private theorem sampler_reassociate21 (a b c d e f g : Nat) :
    a+b+(c+d+e+f+g)=a+b+c+d+e+f+g := by omega

private theorem sample_gain_none_polynomial21 {n p : Nat} (P : Program) (G : EGraph n) (initial : Flat19 n)
    (hp : 0<p) (j : Nat) (hi : initial.domains.length≤3*n) (he : G.edges.length≤n*n)
    (hpN : p≤2*n) (hj : j≤2*n)
    (choice : (chooseSeedC20 G initial.domains hp j).1=none) :
    sampleForestGainPrice21 P G initial hp j≤gainSamplerPolynomialCoefficient21 P*(n+100)^170*
      (sampledGainVisits21 G initial hp j+1) := by
  generalize hQ : (n+100)^170=Q
  let seed : Sampling.Seed p:= (⟨0,hp⟩,⟨0,hp⟩)
  have prelude:=gain_prefix_polynomial21 P G initial hp j hi he hpN hj seed
  rw [hQ] at prelude
  have lower:=sampler_prefix_lower21
    (chooseSeedFactor20 P n initial.domains.length G.edges.length p j*(chooseSeedC20 G initial.domains hp j).2+1000*(P.length+1))
    (seedFamilyFactor20 P n initial.domains.length G.edges.length p j*(seedFamily20 G initial.domains hp j seed).2)
    (sampleFactor20 P n p j*(sampleC19 initial.domains hp seed j).2)
    (muTime P n*(measure19 initial.domains).2) ((add19 (measure19 initial.domains).1 1).2)
  have paid:=lower.trans prelude
  have pad:=sampler_prefix_pad21 (gainPrefixCoefficient21*(P.length+1)) (gainForestPolynomialCoefficient21 P) Q
  have result:=paid.trans pad
  simpa only [sampleForestGainPrice21,sampledGainVisits21,sampleForestGain21,choice,Option.map,Option.getD,Option.map_none,Option.getD_none,
    Nat.add_zero,Nat.zero_add,Nat.mul_one,gainSamplerPolynomialCoefficient21] using result

private theorem sample_gain_some_polynomial21 {n p : Nat} (P : Program) (G : EGraph n) (initial : Flat19 n)
    (hp : 0<p) (j : Nat) (hi : initial.domains.length≤3*n) (he : G.edges.length≤n*n)
    (hpN : p≤2*n) (hj : j≤2*n)
    (seed : Sampling.Seed p) (choice : (chooseSeedC20 G initial.domains hp j).1=some seed) :
    sampleForestGainPrice21 P G initial hp j≤gainSamplerPolynomialCoefficient21 P*(n+100)^170*
      (sampledGainVisits21 G initial hp j+1) := by
  let Q:=(n+100)^170
  let family:=seedFamily20 G initial.domains hp j seed
  let seeds:=sampleC19 initial.domains hp seed j
  let fuel:=add19 (measure19 initial.domains).1 1
  let trees:=forestGain21 initial family.1.1 seeds.1 fuel.1
  let V:=forestAddresses19 trees
  have prelude:=gain_prefix_polynomial21 P G initial hp j hi he hpN hj seed
  have sizes:=gain_retained_rows_bits21 G initial.domains hp j seed
  have forest:=forest_gain_price_aggregate21 P initial hi family.1.1 (massBits19 n) sizes.2 seeds.1
    (sample_length19 initial.domains hp seed j) fuel.1
  have unit:=gain_forest_unit_polynomial21 P n family.1.1.length (massBits19 n) sizes.1 (Nat.le_refl _)
  have low:(n+100)^121≤Q:=Nat.pow_le_pow_right (by omega) (by decide : 121≤170)
  have uniform : gainForestUnit21 P n family.1.1.length (massBits19 n)≤gainForestPolynomialCoefficient21 P*Q :=
    unit.trans (Nat.mul_le_mul_left _ low)
  have forestPaid : forestGainPrice21 P initial family.1.1 seeds.1 fuel.1≤
      gainForestPolynomialCoefficient21 P*Q*(V+1) :=
    forest.trans (Nat.mul_le_mul_right (V+1) uniform)
  have prefixPaid : chooseSeedFactor20 P n initial.domains.length G.edges.length p j*
      (chooseSeedC20 G initial.domains hp j).2+1000*(P.length+1)+
      seedFamilyFactor20 P n initial.domains.length G.edges.length p j*family.2+
      sampleFactor20 P n p j*seeds.2+muTime P n*(measure19 initial.domains).2+fuel.2≤
      gainPrefixCoefficient21*(P.length+1)*Q := prelude
  have fuelValue:fuel.1=mu initial.domains+1 := by rw [add_value19,measure_value19]
  have visits : sampledGainVisits21 G initial hp j=V := by
    simp only [sampledGainVisits21,sampleForestGain21,choice,Option.map_some,Option.getD_some]
    dsimp only [V,trees,family,seeds]
    rw [fuelValue]
    rfl
  rw [visits]
  change _≤gainSamplerPolynomialCoefficient21 P*Q*(V+1)
  have prefixPad:=Nat.mul_le_mul_left (gainPrefixCoefficient21*(P.length+1)*Q) (show 1≤V+1 by omega)
  have total:=Nat.add_le_add (prefixPaid.trans (by simpa only [Nat.mul_one] using prefixPad)) forestPaid
  calc
    sampleForestGainPrice21 P G initial hp j=
        (chooseSeedFactor20 P n initial.domains.length G.edges.length p j*
        (chooseSeedC20 G initial.domains hp j).2+1000*(P.length+1)+
        seedFamilyFactor20 P n initial.domains.length G.edges.length p j*family.2+
        sampleFactor20 P n p j*seeds.2+muTime P n*(measure19 initial.domains).2+fuel.2)+
        forestGainPrice21 P initial family.1.1 seeds.1 fuel.1 := by
      simp only [sampleForestGainPrice21,choice]
      dsimp only [family,seeds,fuel]
      exact sampler_reassociate21 _ _ _ _ _ _ _
    _≤gainPrefixCoefficient21*(P.length+1)*Q*(V+1)+gainForestPolynomialCoefficient21 P*Q*(V+1) := total
    _=gainSamplerPolynomialCoefficient21 P*Q*(V+1) := by
      change gainPrefixCoefficient21*(P.length+1)*Q*(V+1)+gainForestPolynomialCoefficient21 P*Q*(V+1)=
        (gainPrefixCoefficient21*(P.length+1)+gainForestPolynomialCoefficient21 P)*Q*(V+1)
      exact sampler_distribute21 _ _ _ _

/-- All failed seed attempts and all seed-family recomputations are in the
polynomial prefix. The remaining forest tariff is linear in the number of
actual addresses; the same polynomial coefficient is paid only once. -/
theorem sample_gain_total_polynomial21 {n p : Nat} (P : Program) (G : EGraph n) (initial : Flat19 n)
    (hp : 0<p) (j : Nat) (hi : initial.domains.length≤3*n) (he : G.edges.length≤n*n)
    (hpN : p≤2*n) (hj : j≤2*n) :
    sampleForestGainPrice21 P G initial hp j≤gainSamplerPolynomialCoefficient21 P*(n+100)^170*
      (sampledGainVisits21 G initial hp j+1) := by
  cases choice : (chooseSeedC20 G initial.domains hp j).1 with
  | none => exact sample_gain_none_polynomial21 P G initial hp j hi he hpN hj choice
  | some seed => exact sample_gain_some_polynomial21 P G initial hp j hi he hpN hj seed choice

end SmallDiameterColoring.D3C65.Gain.SamplingRAM21
