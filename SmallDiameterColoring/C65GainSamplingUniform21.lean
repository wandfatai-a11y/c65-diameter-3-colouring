import SmallDiameterColoring.C65GainSamplingFactor21
import Mathlib.Data.Real.Basic
namespace SmallDiameterColoring.D3C65.Gain.SamplingRAM21
open Exec D3 SIM14 SIM14.Propagation SIM14.Family15 SIM14.Arithmetic
open SamplingCost19 SamplingRAM20 Physical19 Physical20
set_option maxRecDepth 12000
set_option maxHeartbeats 1000000

/-- Real envelope for the actual natural operational tariff. The algorithm,
observer and RAM charges remain natural; only the upper-bound arithmetic is cast. -/
theorem select_gain_budget_real_polynomial21 (P : Program) (n L0 L k B : Nat) :
    (selectGainRowsBudget21 P n L0 L k B:ℝ)≤
      (10:ℝ)^50*(P.length+1:ℝ)*(n+L0+L+k+B+200:ℝ)^30 := by
  generalize hW : n+L0+L+k+B+200=W
  have realW : (n+L0+L+k+B+200:ℝ)=(W:ℝ) := by exact_mod_cast hW
  rw [realW]
  have wposNat : 1≤W := by omega
  have wpos : (1:ℝ)≤W := by exact_mod_cast wposNat
  have widthNat : n+100≤W := by omega
  have width : (n+100:ℝ)≤W := by exact_mod_cast widthNat
  have commonNat:=gain_select_factors_direct21 P n
  have common0 : (liveFactor20 P n:ℝ)+(pivotFactor20 P n:ℝ)+(targetsFactor20 P n:ℝ)≤
      (10:ℝ)^10*(P.length+1:ℝ)*(n+100:ℝ)^8 := by exact_mod_cast commonNat
  let F : ℝ := (10:ℝ)^10*(P.length+1:ℝ)*(W:ℝ)^8
  have common : (liveFactor20 P n:ℝ)+(pivotFactor20 P n:ℝ)+(targetsFactor20 P n:ℝ)≤F := by
    apply common0.trans
    dsimp only [F]
    gcongr
  have live : (liveFactor20 P n:ℝ)≤F := by have : (0:ℝ)≤pivotFactor20 P n := Nat.cast_nonneg _;have : (0:ℝ)≤targetsFactor20 P n := Nat.cast_nonneg _;linarith
  have pivot : (pivotFactor20 P n:ℝ)≤F := by have : (0:ℝ)≤liveFactor20 P n := Nat.cast_nonneg _;have : (0:ℝ)≤targetsFactor20 P n := Nat.cast_nonneg _;linarith
  have targets : (targetsFactor20 P n:ℝ)≤F := by have : (0:ℝ)≤liveFactor20 P n := Nat.cast_nonneg _;have : (0:ℝ)≤pivotFactor20 P n := Nat.cast_nonneg _;linarith
  have sourceNat:=gain_select_source_budget21 n L0 L k B
  rw [hW] at sourceNat
  have source : (liveBudget19 n L k:ℝ)+(pivotRowsBudget19 n L0 k B:ℝ)+(targetsBudget19 n L k:ℝ)≤
      (10:ℝ)^10*(W:ℝ)^10 := by exact_mod_cast sourceNat
  have p1:=mul_le_mul_of_nonneg_right live (Nat.cast_nonneg (liveBudget19 n L k))
  have p2:=mul_le_mul_of_nonneg_right pivot (Nat.cast_nonneg (pivotRowsBudget19 n L0 k B))
  have p3:=mul_le_mul_of_nonneg_right targets (Nat.cast_nonneg (targetsBudget19 n L k))
  have main : (liveFactor20 P n:ℝ)*(liveBudget19 n L k:ℝ)+
      (pivotFactor20 P n:ℝ)*(pivotRowsBudget19 n L0 k B:ℝ)+
      (targetsFactor20 P n:ℝ)*(targetsBudget19 n L k:ℝ)≤(10:ℝ)^20*(P.length+1:ℝ)*(W:ℝ)^18 := by
    calc
      _≤F*((liveBudget19 n L k:ℝ)+(pivotRowsBudget19 n L0 k B:ℝ)+(targetsBudget19 n L k:ℝ)) := by linarith
      _≤F*((10:ℝ)^10*(W:ℝ)^10) := mul_le_mul_of_nonneg_left source (by dsimp [F];positivity)
      _=(10:ℝ)^20*(P.length+1:ℝ)*(W:ℝ)^18 := by dsimp [F];ring
  have low18 : (W:ℝ)^18≤(W:ℝ)^30 := by exact_mod_cast Nat.pow_le_pow_right wposNat (by decide : 18≤30)
  have low20 : (W:ℝ)^20≤(W:ℝ)^30 := by exact_mod_cast Nat.pow_le_pow_right wposNat (by decide : 20≤30)
  have low0 : (1:ℝ)≤(W:ℝ)^30 := by exact_mod_cast Nat.one_le_pow 30 W wposNat
  have main30:=main.trans (mul_le_mul_of_nonneg_left low18 (by positivity : (0:ℝ)≤(10:ℝ)^20*(P.length+1:ℝ)))
  have color : (P.length+1:ℝ)*((10:ℝ)^45*(n+10:ℝ)^20)≤(10:ℝ)^45*(P.length+1:ℝ)*(W:ℝ)^30 := by
    have base : (n+10:ℝ)≤W := by exact_mod_cast (show n+10≤W by omega)
    have hp : (n+10:ℝ)^20≤(W:ℝ)^30 := (pow_le_pow_left₀ (by positivity) base 20).trans low20
    nlinarith only [mul_le_mul_of_nonneg_left hp (by positivity : (0:ℝ)≤(P.length+1:ℝ)*(10:ℝ)^45)]
  have extra : 10*(P.length:ℝ)+500≤500*(P.length+1:ℝ)*(W:ℝ)^30 := by
    have paid:=mul_le_mul_of_nonneg_left low0 (by positivity : (0:ℝ)≤500*(P.length+1:ℝ))
    have positive : (0:ℝ)≤P.length := Nat.cast_nonneg _
    linarith
  simp only [selectGainRowsBudget21,Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,Nat.cast_one,Nat.cast_zero]
  have coeff : (10:ℝ)^20+(10:ℝ)^45+500≤(10:ℝ)^50 := by norm_num
  have coeffPaid:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right coeff (by positivity : (0:ℝ)≤P.length+1))
    (by positivity : (0:ℝ)≤(W:ℝ)^30)
  nlinarith only [main30,color,extra,coeffPaid]

end SmallDiameterColoring.D3C65.Gain.SamplingRAM21
