import SmallDiameterColoring.C65OrdinaryControlExpansion20
import SmallDiameterColoring.C65OrdinaryControlPreliminaryBounds20
import SmallDiameterColoring.C65OrdinaryMacroCosts20

namespace SmallDiameterColoring.D3C65.OrdinaryControl20
open Exec D3 SIM14 SIM14.Propagation SIM14.Arithmetic SIM14.Family15
open Solver18 Parameters18 Ordinary19 Ordinary20 SamplingRAM20 SamplingCost19
set_option maxRecDepth 12000
set_option maxHeartbeats 2000000

def nodeCoreCoefficient20 : Nat := macroNodeCoefficient20+nativePreliminaryCoefficient20+
  1000000000000000000000000+10000000000000+204
def nodeEventCoefficient20 : Nat :=16*nodeCoreCoefficient20

private theorem node_sum20 (U : Nat) : nodeCoreCoefficient20*U=
    macroNodeCoefficient20*U+nativePreliminaryCoefficient20*U+
    1000000000000000000000000*U+10000000000000*U+204*U := by unfold nodeCoreCoefficient20;ring
private theorem regroup_node20 (A B X Y : Nat) : A*B*X*Y=A*(B*X*Y) := by ring
private theorem regroup_node_three20 (A B X : Nat) : A*B*X=A*(B*X) := by ring
private theorem node_promote_factor20 (A B X Y : Nat) : A*B*X*(16*Y)=(16*A)*B*X*Y := by ring

theorem direct_events_positive20 (p : Problem18) : 1≤directEvents18 p := by
  unfold directEvents18
  split
  · split
    · decide
    · split
      · exact Nat.le_refl 1
      · exact Nat.le_add_right 1 _
  · exact Nat.le_add_right 1 _

private theorem event_padding20 (E : Nat) (positive : 1≤E) : (E+1)^4≤16*E^4 := by
  calc
    (E+1)^4≤(2*E)^4 := Nat.pow_le_pow_left (by omega) 4
    _=16*E^4 := by ring

attribute [local irreducible] sampleForestC20 wholeFactor20 strictPrimeBudget19 primeValue18 cutoff18
  muTime macroTime20 macroPostTime20 cutoffTime20 largeTime20 nativePreliminaryTime20

theorem node_tariff_event_bound20 {initial : Problem18} (hp : Admissible18 initial)
    (canonical : Canonical19 initial) {fuel : Nat} {p : Problem18}
    (reachable : Reachable18 initial fuel p) (P : Program) :
    nodeTariff20 P p≤nodeEventCoefficient20*(P.length+1)^2*(inputSize18 initial+100)^170*(directEvents18 p)^4 := by
  let S:=inputSize18 initial
  let E:=directEvents18 p
  let X:=(S+100)^170
  let Y:=(E+1)^4
  let U:=(P.length+1)^2*X*Y
  have sizes:=reachable_input_size_bounds18 hp reachable
  have valid:=reachable_canonical19 hp canonical reachable
  have mBound : p.measure≤S := (D2.mu_le_vertices p.state).trans sizes.1
  have xpos : 1≤X := Nat.one_le_pow _ _ (by dsimp [S];omega)
  have ypos : 1≤Y := Nat.one_le_pow _ _ (by dsimp [E];omega)
  have square : P.length+1≤(P.length+1)^2 := Nat.le_self_pow (by decide : (2:Nat)≠0) (P.length+1)
  have unitBase : (P.length+1)^2*X≤U := Nat.le_mul_of_pos_right _ ypos
  have promoted (k : Nat) (hk : k≤170) : (S+100)^k≤X := Nat.pow_le_pow_right (by dsimp [S];omega) hk
  have measureReserve : muTime P p.vertices≤forestFactor20 P p.vertices := by
    unfold forestFactor20 phaseFactor20 growFactor20 exitTime20 loopFactor
    omega
  have mu0:=measureReserve.trans (forest_factor_physical20 P p.vertices S sizes.1)
  have muPaid : muTime P p.vertices≤1000000000000000000000000*U := by
    have product:=Nat.mul_le_mul square (promoted 12 (by decide))
    exact mu0.trans ((le_of_eq (regroup_node_three20 _ _ _)).trans
      ((Nat.mul_le_mul_left 1000000000000000000000000 product).trans
        (Nat.mul_le_mul_left 1000000000000000000000000 unitBase)))
  have ppower : (p.measure+20)^18≤X :=
    (Nat.pow_le_pow_left (by omega : p.measure+20≤S+100) 18).trans (promoted 18 (by decide))
  have large0:=(sampling_parameters_time_polynomial20 P p.measure).2.2
  have largePaid : largeTime20 P p.measure≤10000000000000*U := by
    have product:=Nat.mul_le_mul square ppower
    exact large0.trans ((le_of_eq (regroup_node_three20 _ _ _)).trans
      ((Nat.mul_le_mul_left 10000000000000 product).trans (Nat.mul_le_mul_left 10000000000000 unitBase)))
  have native0:=native_preliminary_time_polynomial20 P p.vertices p.graph.edges.length valid.2
  have nPower : (p.vertices+20)^40≤X :=
    (Nat.pow_le_pow_left (by have nBound:=sizes.1;omega : p.vertices+20≤S+100) 40).trans (promoted 40 (by decide))
  have nativePaid : nativePreliminaryTime20 P p.vertices p.graph.edges.length≤nativePreliminaryCoefficient20*U := by
    have product:=Nat.mul_le_mul_left ((P.length+1)^2) nPower
    exact native0.trans ((le_of_eq (regroup_node_three20 _ _ _)).trans
      ((Nat.mul_le_mul_left nativePreliminaryCoefficient20 product).trans
        (Nat.mul_le_mul_left nativePreliminaryCoefficient20 unitBase)))
  have macroPaid : ∀large:largeCheck18 p.measure=true,Preliminary18.select18 p.graph p.state=none→
      macroTime20 P p large≤macroNodeCoefficient20*U := by
    intro large quiet
    have before:=reachable_macro_tariff20 hp reachable large quiet P
    have product:=Nat.mul_le_mul_right (X*Y) square
    have same : (P.length+1)*X*Y≤U := by
      exact (le_of_eq (Nat.mul_assoc _ _ _)).trans (product.trans (le_of_eq (Nat.mul_assoc _ _ _).symm))
    exact before.trans ((le_of_eq (regroup_node20 _ _ _ _)).trans (Nat.mul_le_mul_left macroNodeCoefficient20 same))
  have branch : (if h:largeCheck18 p.measure=true then largeNodeTime20 P p h else 0)≤
      nativePreliminaryCoefficient20*U+macroNodeCoefficient20*U+2*P.length+100 := by
    split
    · rename_i large
      unfold largeNodeTime20
      cases selected : Preliminary18.select18 p.graph p.state with
      | none =>have cost:=macroPaid large selected;simp only [selected];omega
      | some r =>simp only [selected];omega
    · omega
  have pBase : P.length+1≤U := square.trans ((Nat.le_mul_of_pos_right _ xpos).trans unitBase)
  have overhead : 4*P.length+200≤204*U := by omega
  have total : nodeTariff20 P p≤nodeCoreCoefficient20*U := by
    have sum:=node_sum20 U
    unfold nodeTariff20
    omega
  have pad:=event_padding20 E (direct_events_positive20 p)
  have padded:=Nat.mul_le_mul_left (nodeCoreCoefficient20*((P.length+1)^2)*X) pad
  have grouped : nodeCoreCoefficient20*U≤nodeEventCoefficient20*(P.length+1)^2*X*E^4 := by
    exact (le_of_eq (regroup_node20 _ _ _ _).symm).trans
      (padded.trans (le_of_eq (node_promote_factor20 _ _ _ _)))
  exact total.trans grouped

end SmallDiameterColoring.D3C65.OrdinaryControl20
