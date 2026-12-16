import SmallDiameterColoring.D2Node15
import SmallDiameterColoring.InputPairing15

namespace SmallDiameterColoring.SIM14.D2Program15
open CommonMemory14 Propagation Input15 SAT

-- Entry 357 reads the promised flat RAM-word input, constructs the auxiliary
-- pair lists with procedure 118, and invokes the actual closed source program.
def inputBootBody15 : Expr :=
  .letE (.call 118 [.var 0])
    (.call 355 [.fst (.var 0),.fst (.snd (.var 0)),.fst (.snd (.snd (.var 0)))])

def outputValue15 (answer : Option (List Color)) : Value :=
  match answer with
  | none => .nil
  | some cs => .pair (listVal (cs.map colorVal15)) .nil

theorem input_boot_execution15 {n : Nat} (p : Program) (code : NodeCode15 p)
    (h13 : lookup p 13=some normalizeBody) (h115 : lookup p 115=some rowsBody15)
    (h118 : lookup p 118=some pairInputBody15)
    (h350 : lookup p 350=some nodeBody15) (h352 : lookup p 352=some executeBody15)
    (h353 : lookup p 353=some scanBody15) (h354 : lookup p 354=some articleSolveBody15)
    (h355 : lookup p 355=some articleMaterializedBody15)
    (g : Exec.EGraph n) (s : Exec.State n) (hs : s.length ≤ 3*n) (he : g.edges.length ≤ n*n) :
    BoundedRun p [wireValue15 g s] inputBootBody15
      (outputValue15 (Sampling.articleMaterializedDataC g s).1)
      ((materializedFactor15 p n (nodeFactor15 p n)+
        100*(p.length+1)*(n+5)^2)*((Sampling.articleMaterializedDataC g s).2+1)^2) := by
  obtain ⟨t,et,bt⟩ := complete_materialized_execution15 p code h13 h350 h352 h353 h354 g s hs he
  have pairRun := pair_input_execution15 p h115 g s
  have args : Evals p [wireValue15 g s] [.var 0] [wireValue15 g s] 3 :=
    Evals.cons (Eval.var rfl) (Evals.nil _)
  have first := Eval.call args h118 pairRun
  have callArgs : Evals p [graphInputValue15 g s,wireValue15 g s]
      [.fst (.var 0),.fst (.snd (.var 0)),.fst (.snd (.snd (.var 0)))]
      [edgesVal g,stateVal s,.nat n] 13 :=
    Evals.cons (Eval.fst (Eval.var rfl))
      (Evals.cons (Eval.fst (Eval.snd (Eval.var rfl)))
        (Evals.cons (Eval.fst (Eval.snd (Eval.snd (Eval.var rfl)))) (Evals.nil _)))
  have last := Eval.call callArgs h355 et
  refine ⟨_,Eval.letE first last,?_⟩
  have hp := pair_input_polynomial15 p g s hs he
  have direct : 37+2*p.length+(n^2+3*n)*(p.length+16)+2*p.length+19 ≤
      100*(p.length+1)*(n+5)^2 := by ring_nf; omega
  have one : 1 ≤ ((Sampling.articleMaterializedDataC g s).2+1)^2 :=
    Nat.one_le_pow _ _ (by omega)
  have pay := Nat.mul_le_mul_left (100*(p.length+1)*(n+5)^2) one
  simp only [Nat.add_mul] at hp direct bt pay ⊢
  omega

end SmallDiameterColoring.SIM14.D2Program15
