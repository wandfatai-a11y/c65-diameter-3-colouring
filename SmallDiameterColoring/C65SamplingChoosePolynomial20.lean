import SmallDiameterColoring.C65SamplingChooseBudget20

namespace SmallDiameterColoring.D3C65.SamplingRAM20
open Exec D3 SIM14 SIM14.Propagation SIM14.Family15 SIM14.Arithmetic SamplingCost19 GeometryRAM20
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000

def chooseFactorConstant20 : Nat := seedFactorConstant20+10000000

theorem choose_factor_uniform20 (P : Program) (n L e p j M : Nat) (hM : 1≤M)
    (hn : n≤M) (hL : L≤M) (he : e≤M) (hp : p≤M) (hj : j≤M) :
    chooseSeedFactor20 P n L e p j≤chooseFactorConstant20*(P.length+1)*M^60 := by
  have seed:=seed_factor_uniform20 P n L e p j M hM hn hL he hp hj
  have range:=(range_time_monotone20 P hp).trans (range_power20 P M hM)
  have one : 1≤M^5 := Nat.one_le_pow _ _ hM
  have extra : seedPoolFactor20 P p+6*P.length+250≤10000000*(P.length+1)*M^5 := by
    unfold seedPoolFactor20 seedsFactor productFactor loopFactor
    nlinarith
  have power : M^5≤M^60 := Nat.pow_le_pow_right hM (by decide)
  have extra60:=extra.trans (Nat.mul_le_mul_left (10000000*(P.length+1)) power)
  have split : chooseSeedFactor20 P n L e p j=
      seedFamilyFactor20 P n L e p j+(seedPoolFactor20 P p+6*P.length+250) := by
    unfold chooseSeedFactor20 argmaxFactor20 seedScoreFactor20
    omega
  rw [split]
  exact (Nat.add_le_add seed extra60).trans (le_of_eq (by unfold chooseFactorConstant20;ring))

theorem choose_factor_physical20 (P : Program) (n N L e p j : Nat)
    (hn : n≤N) (hl : L≤3*N) (he : e≤N*N) (hp : p≤2*N) (hj : j≤2*N) :
    chooseSeedFactor20 P n L e p j≤chooseFactorConstant20*(P.length+1)*(N+100)^120 := by
  have bounds:=scale_bounds19 N
  have nm:=hn.trans bounds.2.1
  have lm:=hl.trans bounds.2.2.1
  have em:=he.trans bounds.2.2.2.1
  have pm : p≤physicalScale19 N := hp.trans (by have:=bounds.2.2.1;omega)
  have jm : j≤physicalScale19 N := hj.trans (by have:=bounds.2.2.1;omega)
  have bound:=choose_factor_uniform20 P n L e p j (physicalScale19 N) bounds.1 nm lm em pm jm
  simpa only [physicalScale19,←Nat.pow_mul] using bound

private theorem choose_cost_product20 (Z A B C : Nat) :
    (A*C*Z^120)*(10*B*Z^50)=10*A*B*C*Z^170 := by ring

/-- The seed pool and both recomputed scores in every comparison are executed.
This is a seed-selector cost theorem, not the time bound of the whole solver. -/
theorem choose_seed_polynomial_eval20 {n p : Nat} (P : Program) (code : ChooseCode20 P)
    (G : EGraph n) (s : State n) (hs : s.length≤3*n) (heG : G.edges.length≤n*n)
    (hp : 0<p) (j N : Nat) (hn : n≤N) (hl : s.length≤3*N)
    (he : G.edges.length≤N*N) (hpN : p≤2*N) (hjN : j≤2*N) :
    BoundedRun P [edgesVal G,stateVal s,.nat n,.nat p,.nat j] chooseSeedBody20
      (optionEnc20 seedVal (chooseSeed19 G s hp j).1)
      (10*chooseFactorConstant20*(preludeConstant19+30)*(P.length+1)*(N+100)^170) := by
  obtain ⟨t,ev,bt⟩:=choose_seed_eval20 P code G s hs heG hp j
  have factor:=choose_factor_physical20 P n N s.length G.edges.length p j hn hl he hpN hjN
  have cost:=choose_seed_physical_budget20 G s hp j N hn hl he hpN hjN
  refine ⟨t,?_,Nat.le_trans bt ?_⟩
  · simpa only [choose_seed_value20] using ev
  · exact (Nat.mul_le_mul factor cost).trans (le_of_eq (choose_cost_product20 _ _ _ _))

theorem choose_seed_closed_polynomial20 {n p : Nat} (G : EGraph n) (s : State n)
    (hs : s.length≤3*n) (heG : G.edges.length≤n*n) (hp : 0<p) (j N : Nat)
    (hn : n≤N) (hl : s.length≤3*N) (he : G.edges.length≤N*N) (hpN : p≤2*N) (hjN : j≤2*N) :
    BoundedRun chooseProgram20 [edgesVal G,stateVal s,.nat n,.nat p,.nat j] chooseSeedBody20
      (optionEnc20 seedVal (chooseSeed19 G s hp j).1)
      (10*chooseFactorConstant20*(preludeConstant19+30)*(chooseProgram20.length+1)*(N+100)^170) :=
  choose_seed_polynomial_eval20 chooseProgram20 choose_code20 G s hs heG hp j N hn hl he hpN hjN

end SmallDiameterColoring.D3C65.SamplingRAM20
