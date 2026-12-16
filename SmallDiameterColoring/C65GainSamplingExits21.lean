import SmallDiameterColoring.C65GainSamplingWhole21
import SmallDiameterColoring.C65SamplingForestExits20
namespace SmallDiameterColoring.D3C65.Gain.SamplingRAM21
open Exec D3 SIM14 SIM14.Propagation SIM14.Arithmetic SIM14.Family15 SIM14.Catalog20
open SamplingCost19 SamplingRAM20 Physical19 Physical20 Control21
open SmallDiameterColoring.C65.Geometry17
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000

def sampleGainExitsAfter21 : Expr := .ite (.isnil (.var 0)) .nil
  (.letE (.call 9861 [.fst (.var 0),.nil]) (.pair (.var 0) .nil))
def sampleGainExitsBody21 : Expr := .letE (.call 12005 [.var 0,.var 1,.var 2,.var 3,.var 4,.var 5]) sampleGainExitsAfter21

def sampleGainExits21 {n p : Nat} (G : EGraph n) (initial : Flat19 n) (hp : 0<p) (j : Nat) :=
  (sampleForestGain21 G initial hp j).map fun trees => trees.flatMap Controller18.PhaseTree18.exits

def gainForestExitPrice21 (P : Program) {n : Nat} : Option (List (Controller18.PhaseTree18 n))→Nat
  | none => 5
  | some trees => 10*loopFactor P (treeExitsFactor20 P)*(Controller18.forestVisits18 trees+1)^4+P.length+100

theorem gain_forest_exits_after_execution21 (P : Program)
    (h100 : lookup P 100=some appendBody) (h9860 : lookup P 9860=some treeExitsBody20)
    (h9861 : lookup P 9861=some forestExitsBody20) {n : Nat} (trees : Option (List (Controller18.PhaseTree18 n)))
    (rest : List Value) :
    BoundedRun P (optionEnc20 (fun ts=>listVal (ts.map treeVal20)) trees::rest) sampleGainExitsAfter21
      (optionEnc20 statesVal15 (trees.map fun ts=>ts.flatMap Controller18.PhaseTree18.exits)) (gainForestExitPrice21 P trees) := by
  cases trees with
  | none =>
    have test : Eval P (Value.nil::rest) (.isnil (.var 0)) (.nat 1) 2:=Eval.isnil_nil (Eval.var rfl)
    refine ⟨5,?_,le_rfl⟩
    simpa only [sampleGainExitsAfter21,optionEnc20,Option.map_none,gainForestExitPrice21,Nat.size_one,Nat.reduceAdd] using
      Eval.ite_pos (no:=.letE (.call 9861 [.fst (.var 0),.nil]) (.pair (.var 0) .nil)) (by decide : (1:Nat)≠0) test (Eval.nil _)
  | some trees =>
    let env0:=Value.pair (listVal (trees.map treeVal20)) .nil::rest
    let env1:=statesVal15 (trees.flatMap Controller18.PhaseTree18.exits)::env0
    obtain ⟨te,ee,be⟩:=forest_exits_eval20 P h100 h9860 h9861 trees
    have args : Evals P env0 [.fst (.var 0),.nil] [listVal (trees.map treeVal20),.nil] 6:=
      Evals.cons (Eval.fst (Eval.var rfl)) (Evals.cons (Eval.nil _) (Evals.nil _))
    have returned : Eval P env1 (.pair (.var 0) .nil) (.pair (statesVal15 (trees.flatMap Controller18.PhaseTree18.exits)) .nil) 3:=
      Eval.pair (Eval.var rfl) (Eval.nil _)
    have test : Eval P env0 (.isnil (.var 0)) (.nat 0) 2:=Eval.isnil_pair (Eval.var rfl)
    refine ⟨2+((6+te+P.length+1)+3+1)+1,?_,?_⟩
    · simpa only [sampleGainExitsAfter21,optionEnc20,Option.map_some,env0,env1] using
        Eval.ite_zero (yes:=.nil) test (Eval.letE (Eval.call args h9861 ee) returned)
    · unfold gainForestExitPrice21
      dsimp only
      omega

end SmallDiameterColoring.D3C65.Gain.SamplingRAM21
