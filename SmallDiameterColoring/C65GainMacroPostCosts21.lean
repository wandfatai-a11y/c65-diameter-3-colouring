import SmallDiameterColoring.C65GainMacroPost21
import SmallDiameterColoring.C65OrdinaryControlCounts20

namespace SmallDiameterColoring.D3C65.Gain.Control21
open SIM14 SIM14.Propagation SIM14.Family15 SamplingRAM20 Controller18
set_option maxRecDepth 12000
set_option maxHeartbeats 1200000

def macroPostCoefficient21 (P : Program) : Nat :=
  10*loopFactor P (treeExitsFactor20 P)+5*loopFactor P 15+2*P.length+105

def macroPhysicalVisits21 {n : Nat} (forest : Option (List (PhaseTree18 n))) : Nat :=
  (forest.map forestVisits18).getD 0

/-- Extraction and physical child construction are charged even for large
forests; no semantic output list is supplied as an uncharged instruction. -/
theorem macro_post_fee_polynomial21 {n : Nat} (P : Program) (forest : Option (List (PhaseTree18 n))) :
    macroPostFee21 P forest≤macroPostCoefficient21 P*(macroPhysicalVisits21 forest+1)^4 := by
  cases forest with
  | none =>
    simp only [macroPostFee21,macroPhysicalVisits21,Option.map,Option.getD,
      Nat.zero_add,Nat.one_pow,Nat.mul_one]
    unfold macroPostCoefficient21
    omega
  | some trees =>
    let V:=forestVisits18 trees
    let W:=(V+1)^4
    have exits: (trees.flatMap PhaseTree18.exits).length≤V :=
      OrdinaryControl20.forest_exits_count20 trees
    have positive:1≤V+1:=by omega
    have power:V+1≤W:=Nat.le_self_pow (by decide : (4:Nat)≠0) _
    have wp:1≤W:=positive.trans power
    have count:4*(trees.flatMap PhaseTree18.exits).length+1≤5*W:=by omega
    have pack:=Nat.mul_le_mul_left (loopFactor P 15) count
    have fixed:=Nat.mul_le_mul_left (2*P.length+105) wp
    change 10*loopFactor P (treeExitsFactor20 P)*W+
      packDomainBranchesFee21 P (trees.flatMap PhaseTree18.exits).length+2*P.length+100≤
        macroPostCoefficient21 P*W
    simp only [packDomainBranchesFee21] at *
    change _≤(10*loopFactor P (treeExitsFactor20 P)+5*loopFactor P 15+2*P.length+105)*W
    have regroup:loopFactor P 15*(5*W)=5*loopFactor P 15*W:=by ring
    rw [regroup] at pack
    simp only [Nat.add_mul,Nat.mul_one] at fixed
    simp only [Nat.add_mul]
    omega

end SmallDiameterColoring.D3C65.Gain.Control21
