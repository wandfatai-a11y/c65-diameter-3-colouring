import SmallDiameterColoring.C65SamplingWholeCatalog20
import SmallDiameterColoring.C65SamplingForestPolynomial20

namespace SmallDiameterColoring.D3C65.SamplingRAM20
open Exec SIM14 SIM14.Propagation SIM14.Arithmetic SIM14.Family15 SamplingCost19
set_option maxRecDepth 12000
set_option maxHeartbeats 1000000

def wholeFactorConstant20 : Nat :=
  chooseFactorConstant20+2*seedFactorConstant20+1000000000000000000000000+302

private theorem whole_factor_sum20 (A B K X : Nat) :
    A*(K+1)*X+B*(K+1)*X+B*(K+1)*X+1000000000000000000000000*(K+1)*X+302*(K+1)*X=
      (A+2*B+1000000000000000000000000+302)*(K+1)*X := by ring

theorem whole_factor_physical20 (P : Program) (n N L e p j : Nat)
    (hn : n≤N) (hl : L≤3*N) (he : e≤N*N) (hp : p≤2*N) (hj : j≤2*N) :
    wholeFactor20 P n L e p j≤wholeFactorConstant20*(P.length+1)*(N+100)^120 := by
  have chosen:=choose_factor_physical20 P n N L e p j hn hl he hp hj
  have family:=seed_factor_physical20 P n N L e p j hn hl he hp hj
  have sample : sampleFactor20 P n p j+muTime P n≤seedFamilyFactor20 P n L e p j := by
    unfold seedFamilyFactor20;omega
  have forest:=(forest_factor_physical20 P n N hn).trans
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega : 1≤N+100) (by decide : 12≤120)))
  have power : 1≤(N+100)^120 := Nat.one_le_pow _ _ (by omega)
  have small : 2*P.length+300≤302*(P.length+1)*(N+100)^120 := by
    apply (show 2*P.length+300≤302*(P.length+1) by omega).trans
    exact Nat.le_mul_of_pos_right _ power
  have collected : wholeFactor20 P n L e p j≤
      chooseFactorConstant20*(P.length+1)*(N+100)^120+
      seedFactorConstant20*(P.length+1)*(N+100)^120+
      seedFactorConstant20*(P.length+1)*(N+100)^120+
      1000000000000000000000000*(P.length+1)*(N+100)^120+
      302*(P.length+1)*(N+100)^120 := by
    unfold wholeFactor20
    omega
  exact collected.trans (le_of_eq (whole_factor_sum20 _ _ _ _))

theorem sample_forest_polynomial_factor_eval20 {n p : Nat} (P : Program) (code : WholeCode20 P)
    (G : EGraph n) (initial : State n) (hi : initial.length≤3*n) (heG : G.edges.length≤n*n)
    (hp : 0<p) (j N : Nat) (hn : n≤N) (hl : initial.length≤3*N)
    (he : G.edges.length≤N*N) (hpN : p≤2*N) (hjN : j≤2*N) :
    BoundedRun P [edgesVal G,stateVal initial,.nat n,.nat p,.nat j] sampleForestBody20
      (optionEnc20 (fun trees => listVal (trees.map treeVal20)) (sampleForestC19 G initial hp j).1)
      (wholeFactorConstant20*(P.length+1)*(N+100)^120*(sampleForestC20 G initial hp j).2) := by
  obtain ⟨t,ev,bt⟩:=whole_eval20 P code G initial hi heG hp j
  exact ⟨t,ev,bt.trans (Nat.mul_le_mul_right _
    (whole_factor_physical20 P n N initial.length G.edges.length p j hn hl he hpN hjN))⟩

end SmallDiameterColoring.D3C65.SamplingRAM20
