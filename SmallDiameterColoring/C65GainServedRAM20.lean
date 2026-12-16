import SmallDiameterColoring.C65GainServedSource20

namespace SmallDiameterColoring.D3C65.Gain.Physical20
open Exec SIM14 SIM14.Propagation SIM14.Family15 Physical19
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

def gainServesContext20 {n : Nat} (J : Flat19 n) : Value :=
  .pair (boolVal (rejected (decode19 J))) (stateVal J.domains)

def gainServesBody20 : Expr := .ite (.fst (.var 1)) (.lit 1)
  (.letE (.call 20 [.snd (.var 1),.var 0]) (.ite (.var 0) (.lit 0) (.lit 1)))
def gainServedCountBody20 : Expr := .letE (.call 12 [.var 1,.var 0])
  (.letE (.call 9654 [.var 3,.pair (.var 0) (.var 2)]) (.call 287 [.var 0]))

-- Cache all three actual Gain children before computing the scores. The only
-- reused ordinary comparison routine is bestChecks15, which sees three numbers.
def gainChooseColorBody20 : Expr := .letE (.call 9649 [.var 0,.var 1,.var 2,.var 3])
  (.letE (.call 9655 [.var 1,.fst (.fst (.var 0)),.var 5])
    (.letE (.call 9655 [.var 2,.fst (.fst (.snd (.var 1))),.var 6])
      (.letE (.call 9655 [.var 3,.fst (.fst (.snd (.snd (.var 2)))),.var 7])
        (.call 9656 [.var 0,.var 1,.var 2,.nil,.nil,.lit 0,.var 4]))))

def gainChooseExtra20 : Program := [(287,lengthBody),(9653,gainServesBody20),
  (9654,filterLoopBody 9654 9653),(9655,gainServedCountBody20),(9656,bestChecks15),(9657,gainChooseColorBody20)]
def gainChooseProgram20 : Program := gainOtherChildrenProgram20++gainChooseExtra20
def gainServesTime20 (n : Nat) : Nat := ternaryTime15 gainChooseProgram20 n+gainChooseProgram20.length+100
def gainServedFilterTime20 (n count : Nat) : Nat := loopFactor gainChooseProgram20 (gainServesTime20 n)*(5*count+1)

theorem gain_serves_execution20 {n : Nat} (J : Flat19 n) (hl : J.domains.length≤3*n) (u : Fin n) :
    BoundedRun gainChooseProgram20 [.nat u.val,gainServesContext20 J] gainServesBody20
      (boolVal (gainServed20 J u)) (gainServesTime20 n) := by
  let code:=gainChooseProgram20
  let env:=[Value.nat u.val,gainServesContext20 J]
  have flag : Eval code env (.fst (.var 1)) (boolVal (rejected (decode19 J))) 3 := Eval.fst (Eval.var rfl)
  cases rejectedCase:rejected (decode19 J) with
  | true =>
    have test : Eval code env (.fst (.var 1)) (.nat 1) 3 := by simpa only [rejectedCase,boolVal] using flag
    refine ⟨3+2+1+1,?_,?_⟩
    · simpa only [gainServesBody20,gainServed20,rejectedCase,Bool.true_or,boolVal,ite_true,Nat.size_one] using
        Eval.ite_pos (no:=.letE (.call 20 [.snd (.var 1),.var 0]) (.ite (.var 0) (.lit 0) (.lit 1)))
          (by decide : (1:Nat)≠0) test (Eval.lit env 1)
    · unfold gainServesTime20;omega
  | false =>
    have test : Eval code env (.fst (.var 1)) (.nat 0) 3 := by simpa only [rejectedCase,boolVal] using flag
    obtain ⟨tt,ternary,tCost⟩:=ternary_body_execution15 code rfl rfl J.domains hl u
    have args : Evals code env [.snd (.var 1),.var 0] [stateVal J.domains,.nat u.val] 7 :=
      Evals.cons (Eval.snd (Eval.var rfl)) (Evals.cons (Eval.var rfl) (Evals.nil _))
    have called:=Eval.call args (show lookup code 20=some ternaryBody15 from rfl) ternary
    let env1:=boolVal (ternaryC J.domains u).1::env
    have root : Eval code env1 (.var 0) (boolVal (ternaryC J.domains u).1) 1 := Eval.var rfl
    have inverse : Eval code env1 (.ite (.var 0) (.lit 0) (.lit 1)) (boolVal (!(ternaryC J.domains u).1)) 4 := by
      cases value:(ternaryC J.domains u).1 with
      | false =>
        have cond : Eval code env1 (.var 0) (.nat 0) 1 := by simpa only [value,boolVal] using root
        simpa only [value,Bool.not_false,boolVal,ite_true,Nat.size_one] using
          Eval.ite_zero (yes:=.lit 0) cond (Eval.lit env1 1)
      | true =>
        have cond : Eval code env1 (.var 0) (.nat 1) 1 := by simpa only [value,boolVal] using root
        simpa only [value,Bool.not_true,boolVal,ite_false,Nat.size_zero,Nat.size_one] using
          Eval.ite_pos (no:=.lit 1) (by decide : (1:Nat)≠0) cond (Eval.lit env1 0)
    have run:=Eval.ite_zero (yes:=.lit 1) test (Eval.letE called inverse)
    refine ⟨3+((7+tt+code.length+1)+4+1)+1,?_,?_⟩
    · simpa only [gainServesBody20,gainServed20,rejectedCase,Bool.false_or] using run
    · unfold gainServesTime20;dsimp only [code] at *;omega

theorem gain_served_filter_execution20 {n : Nat} (J : Flat19 n) (hl : J.domains.length≤3*n)
    (targets : List (Fin n)) :
    BoundedRun gainChooseProgram20 [natsVal (targets.map Fin.val),gainServesContext20 J]
      (filterLoopBody 9654 9653) (natsVal ((gainServedTargets20 J targets).map Fin.val))
      (gainServedFilterTime20 n targets.length) := by
  let f:=fun u : Fin n => (gainServed20 J u,1)
  obtain ⟨t,run,cost⟩:=filter_loop_execution gainChooseProgram20 9654 9653 gainServesBody20 rfl rfl
    (fun u : Fin n => Value.nat u.val) f targets (gainServesContext20 J) (gainServesTime20 n)
    (fun u _ => by simpa only [f,Nat.mul_one] using gain_serves_execution20 J hl u)
  have bound:=Costed.filterM_bound f targets 1 (by intro u member;rfl)
  refine ⟨t,?_,cost.trans (Nat.mul_le_mul_left _ (by omega : (Costed.filterM f targets).2≤5*targets.length+1))⟩
  simpa only [Costed.filterM_value,f,gainServedTargets20,natsVal,List.map_map,Function.comp_def] using run

end SmallDiameterColoring.D3C65.Gain.Physical20
