import SmallDiameterColoring.C65GainSamplingNodeUniform21
import SmallDiameterColoring.C65SamplingSeedFamily20
namespace SmallDiameterColoring.D3C65.Gain.SamplingRAM21
open Exec D3 SIM14 SIM14.Propagation SIM14.Arithmetic SIM14.Family15
open SamplingCost19 SamplingRAM20 Physical19 Physical20
open SmallDiameterColoring.C65.Geometry17
set_option maxRecDepth 12000
set_option maxHeartbeats 1000000

def gainNodeRealCoefficient21 (P : Program) : ℝ := (10:ℝ)^100*(P.length+1:ℝ)*3^60

theorem gain_node_actual_width_polynomial21 (P : Program) (n k B : Nat)
    (hk : k≤n*n) (hb : B≤(n+2)*(n+1)) :
    (growGainNodeBudget21 P n k B:ℝ)≤gainNodeRealCoefficient21 P*(n+100:ℝ)^120 := by
  have base : n+k+B+100≤3*(n+100)^2 := by nlinarith
  have br : (n+k+B+100:ℝ)≤3*(n+100:ℝ)^2 := by exact_mod_cast base
  have power:=pow_le_pow_left₀ (by positivity : (0:ℝ)≤n+k+B+100) br 60
  have paid:=mul_le_mul_of_nonneg_left power (by positivity : (0:ℝ)≤(10:ℝ)^100*(P.length+1:ℝ))
  have source:=grow_gain_node_real_polynomial21 P n k B
  calc
    _≤(10:ℝ)^100*(P.length+1:ℝ)*(n+k+B+100:ℝ)^60 := source
    _≤(10:ℝ)^100*(P.length+1:ℝ)*(3*(n+100:ℝ)^2)^60 := paid
    _=gainNodeRealCoefficient21 P*(n+100:ℝ)^120 := by simp only [gainNodeRealCoefficient21,mul_pow,←pow_mul];ring

theorem gain_retained_rows_bits21 {n p : Nat} (G : EGraph n) (initial : State n)
    (hp : 0<p) (j : Nat) (seed : Sampling.Seed p) :
    (seedFamily20 G initial hp j seed).1.1.length≤n*n ∧
    (((seedFamily20 G initial hp j seed).1.1).map Prod.snd).sum≤2^(massBits19 n) := by
  rw [seed_family_rows_value20]
  exact integer_family_size19 G initial hp j seed
end SmallDiameterColoring.D3C65.Gain.SamplingRAM21
