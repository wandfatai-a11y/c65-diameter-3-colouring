import SmallDiameterColoring.C65GainOrdinaryQuotientRAM20
import SmallDiameterColoring.C65SolverQuotient18

namespace SmallDiameterColoring.D3C65.Gain.Physical20
open Exec SIM14 SIM14.Propagation Physical19 FiniteQuotient18
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

theorem normalize_value20 {n : Nat} (G : EGraph n) (s : State n) :
    (Exec.normalizeC G s).1=if reject (saturate G s) then none else some (saturate G s) := by
  simp only [Exec.normalizeC,(ofFnC_spec _).1,saturateC_result,emptyScanC_result,Exec.reject,List.finRange]

def problemPairValue20 (p : SmallDiameterColoring.D3C65.Solver18.Problem18) : Value :=
  .pair (edgesVal p.graph) (stateVal p.state)

def equalityTrialValue20 (p : SmallDiameterColoring.D3C65.Solver18.Problem18) (x y : Fin p.vertices) : Value :=
  match (SmallDiameterColoring.D3C65.Solver18.equalityTrial18 p x y).filter (fun b => !reject b.child.state) with
  | none => .nil
  | some b => .pair (problemPairValue20 b.child) .nil

theorem ordinary_child_trial_source20 {k : Nat} (G : EGraph (k+1)) (s : State (k+1))
    (x y : Fin (k+1)) (ne : x≠y) (nonadj : ¬G.graph.Adj x y) :
    ordinaryChildValue20 G s x y ne=equalityTrialValue20 ⟨k+1,G,s⟩ x y := by
  unfold ordinaryChildValue20 equalityTrialValue20
  rw [normalize_value20]
  simp only [SmallDiameterColoring.D3C65.Solver18.equalityTrial18,dif_pos ne,if_pos nonadj]
  cases rejected:reject (saturate (quotientGraph18 G x y ne) (quotientState18 s x y ne)) <;>
    simp [rejected,Option.filter,problemPairValue20]

/-- Literal relation to the accepted equality trial of the existing solver.
The execution constructs and propagates rejected attempts before returning nil. -/
theorem ordinary_equality_trial_execution20 {k : Nat} (G : EGraph (k+1)) (s : State (k+1))
    (x y : Fin (k+1)) (ne : x≠y) (nonadj : ¬G.graph.Adj x y)
    (hl : s.length≤3*(k+1)) (he : G.edges.length≤(k+1)*(k+1)) :
    ∃ticks,Eval ordinaryQuotientProgram20 [.nat k,.nat x.val,.nat y.val,edgesVal G,stateVal s]
      ordinaryChildBody20 (equalityTrialValue20 ⟨k+1,G,s⟩ x y) ticks ∧ ticks≤10^95*(k+11)^36 := by
  rw [←ordinary_child_trial_source20 G s x y ne nonadj]
  obtain ⟨t,run,cost⟩:=ordinary_child_execution20 G s x y ne nonadj hl he
  exact ⟨t,run,cost.trans (ordinary_child_polynomial20 G s x y ne hl he)⟩

end SmallDiameterColoring.D3C65.Gain.Physical20
