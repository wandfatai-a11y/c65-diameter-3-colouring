import SmallDiameterColoring.InputPairing15

namespace SmallDiameterColoring.CommonMemory14
open SIM14 SIM14.Input15

-- Paid loader trace for the promised, finite RAM-word input representation.
-- It uses precisely the allocator relation of the existing pointer machine.
theorem bounded_input_initialization15 (v : Value) (N : Nat) (hv : inputWeight15 v ≤ N) :
    let initial := initialize15 [] v
    InputBuild15 [] v initial.memory initial.root initial.cost ∧
      Represents initial.memory initial.root v ∧
      initial.cost ≤ N*(1024*(N+4)^5+N+11) ∧
      bits initial.memory ≤ N*(2*N+5)+1 := by
  let W := inputWeight15 v
  let B := 1+W
  obtain ⟨rep,growth⟩ := initialize_representation15 [] v
  have hw : WidthFits B ([] : Heap) := by intro c hc; contradiction
  have room : ([] : Heap).length+W ≤ B := by simp [B]
  have cc := initialize_cost15 [] v B hw room
  have wb := growth.widthFits hw room
  have hb := bits_le_of_width (initialize15 [] v).memory (2*B+3) (fun c hc => wb.cell_bound c hc)
  have hl := growth.length_bound
  have ab : accessBudget B ≤ overhead B := by unfold overhead; omega
  have ob := overhead_polynomial B
  have ob' : overhead B ≤ 1024*(N+4)^5 := by
    have hh : B+3 ≤ N+4 := by dsimp [B,W]; omega
    exact ob.trans (Nat.mul_le_mul_left 1024 (Nat.pow_le_pow_left hh 5))
  have cap : accessBudget B+B+10 ≤ 1024*(N+4)^5+N+11 := by
    dsimp [B,W] at *
    omega
  have cost := cc.trans (Nat.mul_le_mul (show W ≤ N from hv) cap)
  refine ⟨initialize_trace15 [] v,rep,cost,?_⟩
  have lm : (initialize15 [] v).memory.length ≤ N := (by simpa only [List.length_nil,Nat.zero_add] using hl : (initialize15 [] v).memory.length ≤ inputWeight15 v).trans hv
  have bm : 2*B+3 ≤ 2*N+5 := by dsimp [B,W]; omega
  have hm := Nat.mul_le_mul lm bm
  exact hb.trans (by omega)

def wireBudget15 (n : Nat) : Nat := inputBudget15 n+2
def wireInit15 {n : Nat} (g : Exec.EGraph n) (s : Exec.State n) : Initialized15 :=
  initialize15 [] (listVal [wireValue15 g s])
def wireInitCost15 (n : Nat) : Nat := wireBudget15 n*(1024*(wireBudget15 n+4)^5+wireBudget15 n+11)
def wireInitBits15 (n : Nat) : Nat := wireBudget15 n*(2*wireBudget15 n+5)+1

theorem wire_input_initialization15 {n : Nat} (g : Exec.EGraph n) (s : Exec.State n)
    (hs : s.length ≤ 3*n) (he : g.edges.length ≤ n*n) :
    let initial := wireInit15 g s
    InputBuild15 [] (listVal [wireValue15 g s]) initial.memory initial.root initial.cost ∧
      EnvRoot initial.memory [wireValue15 g s] initial.root ∧
      initial.cost ≤ wireInitCost15 n ∧ bits initial.memory ≤ wireInitBits15 n := by
  apply bounded_input_initialization15
  have hw := wire_input_weight15 g s hs he
  change inputWeight15 (wireValue15 g s)+1+1 ≤ inputBudget15 n+2
  omega

end SmallDiameterColoring.CommonMemory14
