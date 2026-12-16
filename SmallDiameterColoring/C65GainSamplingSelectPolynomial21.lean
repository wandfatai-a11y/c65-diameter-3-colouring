import SmallDiameterColoring.C65GainSamplingSelectCost21

namespace SmallDiameterColoring.D3C65.Gain.SamplingRAM21
open Exec D3 SIM14 SIM14.Propagation SIM14.Family15 SIM14.Arithmetic
open SamplingCost19 SamplingRAM20 Physical19 Physical20
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000

theorem gain_select_source_budget21 (n L0 L k B : Nat) :
    liveBudget19 n L k+pivotRowsBudget19 n L0 k B+targetsBudget19 n L k≤
      10^10*(n+L0+L+k+B+200)^10 := by
  generalize hM : n+L0+L+k+B+100=M
  have hn : n≤M := by omega
  have h0 : L0≤M := by omega
  have hl : L≤M := by omega
  have hk : k≤M := by omega
  have hb : B≤M := by omega
  have larger : liveBudget19 n L k+pivotRowsBudget19 n L0 k B+targetsBudget19 n L k≤
      liveBudget19 M M M+pivotRowsBudget19 M M M M+targetsBudget19 M M M := by
    unfold liveBudget19 pivotRowsBudget19 targetsBudget19 ternariesBudget19 sourceRowsBudget19
      targetTestBudget19 ternaryBudget19 pairFee19 indexBits19 rangeBudget19 bitTariff19 scalarCeiling
    gcongr
  have diagonal : liveBudget19 M M M+pivotRowsBudget19 M M M M+targetsBudget19 M M M≤10^10*(M+100)^10 := by
    unfold liveBudget19 pivotRowsBudget19 targetsBudget19 ternariesBudget19 sourceRowsBudget19
      targetTestBudget19 ternaryBudget19 pairFee19 indexBits19 rangeBudget19 bitTariff19 scalarCeiling
    ring_nf
    omega
  have padded : M+100=n+L0+L+k+B+200 := by omega
  rw [padded] at diagonal
  exact larger.trans diagonal


end SmallDiameterColoring.D3C65.Gain.SamplingRAM21
