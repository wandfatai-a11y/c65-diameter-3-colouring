import SmallDiameterColoring.C65OrdinaryControlMacroCatalog20
import SmallDiameterColoring.C65SamplingEventExecution20
import SmallDiameterColoring.C65OrdinarySamplingBounds20

namespace SmallDiameterColoring.D3C65.OrdinaryControl20
open Exec D3 SIM14 SIM14.Propagation SIM14.Arithmetic SIM14.Family15
open Solver18 Parameters18 Ordinary19 Ordinary20 SamplingRAM20 SamplingCost19 Controller18
set_option maxRecDepth 12000
set_option maxHeartbeats 2000000

theorem forest_exit_length20 {n : Nat} (trees : List (PhaseTree18 n)) :
    (trees.flatMap PhaseTree18.exits).length≤forestVisits18 trees := by
  induction trees with
  | nil => simp [forestVisits18]
  | cons t ts ih =>
    have each:=tree_exits_length20 t
    simp only [List.flatMap_cons,List.length_append,forestVisits18,List.map_cons,List.sum_cons] at *
    omega

private theorem macro_post_price20 (C V L E : Nat) (hv : V≤E) (hl : L≤V) :
    10*(100000*(C+1)+4*C+100)*(V+1)^4+(15+4*C+100)*(4*L+1)+2*C+50≤
      2000000*(C+1)*(E+1)^4 := by
  have power:=Nat.pow_le_pow_left (Nat.add_le_add_right hv 1) 4
  have first:=Nat.mul_le_mul_left (10*(100000*(C+1)+4*C+100)) power
  have length : 4*L+1≤5*(E+1)^4 := by
    have padding : E+1≤(E+1)^4 := Nat.le_self_pow (by decide : (4:Nat)≠0) (E+1)
    omega
  have second:=Nat.mul_le_mul_left (15+4*C+100) length
  have one : 1≤(E+1)^4 := Nat.one_le_pow _ _ (by omega)
  have third:=Nat.mul_le_mul_left (2*C+50) one
  simp only [Nat.mul_one] at third
  nlinarith

theorem macro_post_event_bound20 (P : Program) (p : Problem18)
    (large : largeCheck18 p.measure=true) (quiet : Preliminary18.select18 p.graph p.state=none) :
    macroPostTime20 P p (ordinaryForest18 p.graph p.state)≤
      2000000*(P.length+1)*(directEvents18 p+1)^4 := by
  cases found : ordinaryForest18 p.graph p.state with
  | none =>
    have one : 1≤(directEvents18 p+1)^4 := Nat.one_le_pow _ _ (by omega)
    have pos : 1≤(P.length+1)*(directEvents18 p+1)^4 := Nat.mul_pos (by omega) (by omega)
    have bound:=Nat.mul_le_mul_left 2000000 pos
    simp only [macroPostTime20,found,Nat.mul_one,Nat.mul_assoc] at *
    omega
  | some trees =>
    have visits : forestVisits18 trees≤directEvents18 p := by
      simp only [directEvents18,large,quiet,found,↓reduceIte]
      omega
    have length:=forest_exit_length20 trees
    simpa only [macroPostTime20,found,loopFactor,treeExitsFactor20] using
      macro_post_price20 P.length (forestVisits18 trees) (trees.flatMap PhaseTree18.exits).length (directEvents18 p) visits length

def macroNodeCoefficient20 : Nat :=
  wholeFactorConstant20*(compositionConstant19+proxyOverhead20)+
    1000000000000000000000000+100000000+10000000000000+2000000+104

private theorem macro_sample_product20 (A B C Z E : Nat) :
    (A*(B+1)*Z^120)*(C*Z^50*E)=(A*C)*((B+1)*Z^170)*E := by ring

private theorem cost_unit_reorder20 (A B X Y : Nat) : A*(B+1)*X*Y=A*((B+1)*X*Y) := by ring
private theorem cost_triple_reorder20 (A B X : Nat) : A*(B+1)*X=A*((B+1)*X) := by ring
private theorem cost_unit_swap20 (B X Y : Nat) : X*((B+1)*Y)=(B+1)*X*Y := by ring
private theorem macro_node_coefficient_sum20 (U : Nat) :
    macroNodeCoefficient20*U=(wholeFactorConstant20*(compositionConstant19+proxyOverhead20))*U+
      1000000000000000000000000*U+100000000*U+10000000000000*U+2000000*U+104*U := by
  unfold macroNodeCoefficient20
  ring

attribute [local irreducible] sampleForestC20 wholeFactor20 strictPrimeBudget19
  primeValue18 cutoff18 muTime macroPostTime20 cutoffTime20

/-- One fixed outside polynomial pays the complete ordinary macro call,
including parameter computation, all trees, exit extraction and frame packing. -/
theorem reachable_macro_tariff20 {initial : Problem18} (hp : Admissible18 initial)
    {fuel : Nat} {p : Problem18} (reachable : Reachable18 initial fuel p)
    (large : largeCheck18 p.measure=true) (quiet : Preliminary18.select18 p.graph p.state=none)
    (P : Program) :
    macroTime20 P p large≤macroNodeCoefficient20*(P.length+1)*(inputSize18 initial+100)^170*(directEvents18 p+1)^4 := by
  let S:=inputSize18 initial
  let E:=directEvents18 p
  let X:=(S+100)^170
  let Y:=(E+1)^4
  let U:=(P.length+1)*X*Y
  have sizes:=reachable_input_size_bounds18 hp reachable
  have q:=quantitative18 p.measure large
  have prime:=q.primeUpper.trans (Nat.mul_le_mul_left 2 ((D2.mu_le_vertices p.state).trans sizes.1))
  have cutoff:=q.cutoffBound.trans prime
  have pp : 0<primeValue18 p.measure := lt_trans q.positive q.primeLower
  have xpos : 1≤X := Nat.one_le_pow _ _ (by dsimp [S];omega)
  have ypos : 1≤Y := Nat.one_le_pow _ _ (by dsimp [E];omega)
  have ubase : (P.length+1)*X≤U := Nat.le_mul_of_pos_right _ ypos
  have uy : (P.length+1)*Y≤U := by
    have first:=Nat.mul_le_mul_right ((P.length+1)*Y) xpos
    simp only [Nat.one_mul] at first
    exact first.trans (le_of_eq (cost_unit_swap20 P.length X Y))
  have preMeasure : p.measure≤S := (D2.mu_le_vertices p.state).trans sizes.1
  have promoted (k : Nat) (hk : k≤170) : (S+100)^k≤X := Nat.pow_le_pow_right (by dsimp [S];omega) hk
  have measureReserve : muTime P p.vertices≤forestFactor20 P p.vertices := by
    unfold forestFactor20 phaseFactor20 growFactor20 exitTime20 loopFactor
    omega
  have mu0:=measureReserve.trans ((forest_factor_physical20 P p.vertices S sizes.1).trans
    (Nat.mul_le_mul_left _ (promoted 12 (by decide))))
  have muPaid : muTime P p.vertices≤1000000000000000000000000*U := by
    apply mu0.trans
    exact (le_of_eq (cost_triple_reorder20 1000000000000000000000000 P.length X)).trans
      (Nat.mul_le_mul_left 1000000000000000000000000 ubase)
  have parameters:=sampling_parameters_time_polynomial20 P p.measure
  have paramPower : (p.measure+20)^18≤X :=
    (Nat.pow_le_pow_left (by omega : p.measure+20≤S+100) 18).trans (promoted 18 (by decide))
  have prime0 : strictPrimeBudget19 P p.measure+6≤primeTime20 P p.measure := by unfold primeTime20;omega
  have primePaid : strictPrimeBudget19 P p.measure+6≤100000000*U := by
    apply (prime0.trans parameters.1).trans
    exact (Nat.mul_le_mul_left (100000000*(P.length+1)) paramPower).trans
      ((le_of_eq (cost_triple_reorder20 100000000 P.length X)).trans (Nat.mul_le_mul_left 100000000 ubase))
  have cutoffPaid : cutoffTime20 P p.measure≤10000000000000*U := by
    apply parameters.2.1.trans
    exact (Nat.mul_le_mul_left (10000000000000*(P.length+1)) paramPower).trans
      ((le_of_eq (cost_triple_reorder20 10000000000000 P.length X)).trans (Nat.mul_le_mul_left 10000000000000 ubase))
  have factor:=whole_factor_physical20 P p.vertices S p.state.length p.graph.edges.length
    (primeValue18 p.measure) (cutoff18 p.measure) sizes.1 sizes.2.1 sizes.2.2 prime cutoff
  have proxy:=reachable_proxy_direct_events20 hp reachable large quiet
  have raw:=Nat.mul_le_mul factor proxy
  have raw' : wholeFactor20 P p.vertices p.state.length p.graph.edges.length (primeValue18 p.measure) (cutoff18 p.measure)*
      (sampleForestC20 p.graph p.state pp (cutoff18 p.measure)).2≤
      (wholeFactorConstant20*(compositionConstant19+proxyOverhead20))*((P.length+1)*X)*E := by
    exact raw.trans (le_of_eq (macro_sample_product20 _ _ _ _ _))
  have eBound : E≤Y := (Nat.le_succ E).trans (Nat.le_self_pow (by decide : (4:Nat)≠0) (E+1))
  have sampled : wholeFactor20 P p.vertices p.state.length p.graph.edges.length (primeValue18 p.measure) (cutoff18 p.measure)*
      (sampleForestC20 p.graph p.state pp (cutoff18 p.measure)).2≤
      (wholeFactorConstant20*(compositionConstant19+proxyOverhead20))*U := by
    exact raw'.trans ((Nat.mul_le_mul_left
      ((wholeFactorConstant20*(compositionConstant19+proxyOverhead20))*((P.length+1)*X)) eBound).trans
        (le_of_eq (Nat.mul_assoc _ _ _)))
  have postPaid : macroPostTime20 P p (ordinaryForest18 p.graph p.state)≤2000000*U := by
    apply (macro_post_event_bound20 P p large quiet).trans
    exact (le_of_eq (cost_triple_reorder20 2000000 P.length Y)).trans (Nat.mul_le_mul_left 2000000 uy)
  have upos : 1≤U := Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)
  have overhead : 4*P.length+100≤104*U := by
    have pbase : P.length+1≤U := (Nat.le_mul_of_pos_right _ xpos).trans ubase
    omega
  have total : macroTime20 P p large≤macroNodeCoefficient20*U := by
    have sum:=macro_node_coefficient_sum20 U
    unfold macroTime20
    omega
  exact total.trans (le_of_eq (cost_unit_reorder20 _ _ _ _).symm)

end SmallDiameterColoring.D3C65.OrdinaryControl20
