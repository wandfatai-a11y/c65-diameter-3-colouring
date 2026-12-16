import SmallDiameterColoring.C65GainSamplingGuardCost21
import SmallDiameterColoring.C65GainSamplingUniform21
namespace SmallDiameterColoring.D3C65.Gain.SamplingRAM21
open Exec D3 SIM14 SIM14.Propagation SIM14.Arithmetic SIM14.Family15
open SamplingCost19 SamplingRAM20
set_option maxRecDepth 12000
set_option maxHeartbeats 1000000

attribute [local irreducible] growGainNodeBudget21 gainGuardFormula21 selectGainRowsBudget21

-- Separate applied components keep elaboration budgets local. The program and
-- the actual natural tariff are unchanged; no execution premise is introduced.
private theorem gain_node_guard_padded21 (P : Program) (n k B : Nat) :
    (gainGuardFormula21 P n (rangeTime P n):ℝ)≤
      (10:ℝ)^40*((P.length:ℝ)+1)*((n:ℝ)+k+B+100)^60 := by
  generalize hG : gainGuardFormula21 P n (rangeTime P n)=G
  generalize hM : n+k+B+100=M
  have realM : ((n:ℝ)+k+B+100)=(M:ℝ) := by exact_mod_cast hM
  rw [realM]
  have guardNat:=gain_guard_formula_polynomial21 P n
  rw [hG] at guardNat
  have guard0 : (G:ℝ)≤(10:ℝ)^40*((P.length:ℝ)+1)*((n:ℝ)+100)^20 := by exact_mod_cast guardNat
  have mposNat : 1≤M := by omega
  have low20 : (M:ℝ)^20≤(M:ℝ)^60 := by exact_mod_cast Nat.pow_le_pow_right mposNat (by decide : 20≤60)
  have first : ((n:ℝ)+100)^20≤(M:ℝ)^20 := by
    exact_mod_cast Nat.pow_le_pow_left (show n+100≤M by omega) 20
  have power : ((n:ℝ)+100)^20≤(M:ℝ)^60 := le_trans first low20
  have ten40 : (0:ℝ)≤(10:ℝ)^40 := by norm_num
  have plen0 : (0:ℝ)≤(P.length:ℝ) := Nat.cast_nonneg P.length
  have plen : (0:ℝ)≤(P.length:ℝ)+1 := add_nonneg plen0 (show (0:ℝ)≤1 by norm_num)
  have coeff : (0:ℝ)≤(10:ℝ)^40*((P.length:ℝ)+1) := mul_nonneg ten40 plen
  have upper : (10:ℝ)^40*((P.length:ℝ)+1)*((n:ℝ)+100)^20≤
      (10:ℝ)^40*((P.length:ℝ)+1)*(M:ℝ)^60 := mul_le_mul_of_nonneg_left power coeff
  exact le_trans guard0 upper

private theorem gain_node_select_padded21 (P : Program) (n k B : Nat) :
    (selectGainRowsBudget21 P n (3*n) (3*n) k B:ℝ)≤
      (10:ℝ)^80*((P.length:ℝ)+1)*((n:ℝ)+k+B+100)^60 := by
  generalize hS : selectGainRowsBudget21 P n (3*n) (3*n) k B=S
  generalize hM : n+k+B+100=M
  have realM : ((n:ℝ)+k+B+100)=(M:ℝ) := by exact_mod_cast hM
  rw [realM]
  have mposNat : 1≤M := by omega
  have low30 : (M:ℝ)^30≤(M:ℝ)^60 := by exact_mod_cast Nat.pow_le_pow_right mposNat (by decide : 30≤60)
  have selected0:=select_gain_budget_real_polynomial21 P n (3*n) (3*n) k B
  rw [hS] at selected0
  simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one] at selected0
  have selectPower : ((n:ℝ)+3*n+3*n+k+B+200)^30≤(10:ℝ)^30*(M:ℝ)^30 := by
    have natural := Nat.pow_le_pow_left (show n+3*n+3*n+k+B+200≤10*M by omega) 30
    simp only [Nat.mul_pow] at natural
    exact_mod_cast natural
  have plen0 : (0:ℝ)≤(P.length:ℝ) := Nat.cast_nonneg P.length
  have plenNonneg : (0:ℝ)≤(P.length:ℝ)+1 := add_nonneg plen0 (show (0:ℝ)≤1 by norm_num)
  have ten50Nonneg : (0:ℝ)≤(10:ℝ)^50 := pow_nonneg (show (0:ℝ)≤10 by norm_num) 50
  have coeff50Nonneg : (0:ℝ)≤(10:ℝ)^50*((P.length:ℝ)+1) := mul_nonneg ten50Nonneg plenNonneg
  have selected1 : (S:ℝ)≤(10:ℝ)^80*((P.length:ℝ)+1)*(M:ℝ)^30 := by
    have upper : (10:ℝ)^50*((P.length:ℝ)+1)*((n:ℝ)+3*n+3*n+k+B+200)^30≤
        (10:ℝ)^80*((P.length:ℝ)+1)*(M:ℝ)^30 := by
      calc
        _≤(10:ℝ)^50*((P.length:ℝ)+1)*((10:ℝ)^30*(M:ℝ)^30) := mul_le_mul_of_nonneg_left selectPower coeff50Nonneg
        _=(10:ℝ)^80*((P.length:ℝ)+1)*(M:ℝ)^30 := by ring
    simpa only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] using le_trans selected0 upper
  have ten80Nonneg : (0:ℝ)≤(10:ℝ)^80 := pow_nonneg (show (0:ℝ)≤10 by norm_num) 80
  have coeff80Nonneg : (0:ℝ)≤(10:ℝ)^80*((P.length:ℝ)+1) := mul_nonneg ten80Nonneg plenNonneg
  exact le_trans selected1 (mul_le_mul_of_nonneg_left low30 coeff80Nonneg)

private theorem gain_node_children_padded21 (P : Program) (n k B : Nat) :
    ((P.length:ℝ)+1)*((10:ℝ)^25*((n:ℝ)+10)^12+(10:ℝ)^20*((n:ℝ)+10)^12)≤
      ((10:ℝ)^25+(10:ℝ)^20)*((P.length:ℝ)+1)*((n:ℝ)+k+B+100)^60 := by
  generalize hM : n+k+B+100=M
  have realM : ((n:ℝ)+k+B+100)=(M:ℝ) := by exact_mod_cast hM
  rw [realM]
  have mposNat : 1≤M := by omega
  have low12 : (M:ℝ)^12≤(M:ℝ)^60 := by exact_mod_cast Nat.pow_le_pow_right mposNat (by decide : 12≤60)
  have first : ((n:ℝ)+10)^12≤(M:ℝ)^12 := by
    exact_mod_cast Nat.pow_le_pow_left (show n+10≤M by omega) 12
  have power : ((n:ℝ)+10)^12≤(M:ℝ)^60 := le_trans first low12
  have plen0 : (0:ℝ)≤(P.length:ℝ) := Nat.cast_nonneg P.length
  have plen : (0:ℝ)≤(P.length:ℝ)+1 := add_nonneg plen0 (by norm_num)
  have coeff0 : (0:ℝ)≤(10:ℝ)^25+(10:ℝ)^20 := by norm_num
  have coeff : (0:ℝ)≤((10:ℝ)^25+(10:ℝ)^20)*((P.length:ℝ)+1) := mul_nonneg coeff0 plen
  have paid:=mul_le_mul_of_nonneg_left power coeff
  nlinarith only [paid]

private theorem gain_node_budget_split21 (P : Program) (n k B : Nat) :
    growGainNodeBudget21 P n k B=gainGuardFormula21 P n (rangeTime P n)+
      selectGainRowsBudget21 P n (3*n) (3*n) k B+(P.length+1)*(10^25*(n+10)^12+10^20*(n+10)^12) := by
  unfold growGainNodeBudget21 gainGuardFormula21 rejectFactor20 rejectFactor exitTime20 muTime
  ring

theorem grow_gain_node_real_polynomial21 (P : Program) (n k B : Nat) :
    (growGainNodeBudget21 P n k B:ℝ)≤(10:ℝ)^100*((P.length:ℝ)+1)*((n:ℝ)+k+B+100)^60 := by
  have guard:=gain_node_guard_padded21 P n k B
  have selected:=gain_node_select_padded21 P n k B
  have children:=gain_node_children_padded21 P n k B
  rw [gain_node_budget_split21]
  simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,Nat.cast_one]
  generalize hM : n+k+B+100=M
  have realM : ((n:ℝ)+k+B+100)=(M:ℝ) := by exact_mod_cast hM
  rw [realM] at guard selected children ⊢
  have coefficient : (10:ℝ)^40+(10:ℝ)^80+((10:ℝ)^25+(10:ℝ)^20)≤(10:ℝ)^100 := by norm_num
  have plen0 : (0:ℝ)≤(P.length:ℝ) := Nat.cast_nonneg P.length
  have plen : (0:ℝ)≤(P.length:ℝ)+1 := add_nonneg plen0 (by norm_num)
  have mpos : (0:ℝ)≤(M:ℝ)^60 := pow_nonneg (Nat.cast_nonneg M) 60
  have paid:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right coefficient plen) mpos
  nlinarith only [guard,selected,children,paid]

end SmallDiameterColoring.D3C65.Gain.SamplingRAM21
