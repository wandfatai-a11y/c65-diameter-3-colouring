import SmallDiameterColoring.SATReductionPrograms15
import SmallDiameterColoring.CandidatesProgram15
import SmallDiameterColoring.PrimePrograms15

namespace SmallDiameterColoring.SIM14.D2Program15

-- These are finite bodies in the unchanged shared language. In isolation,
-- defining these bodies is CANDIDATE reification, not a proof of simulation.
-- Source correspondence and costs must be supplied by the integration proofs.

-- [edges,state,initial,p,n]. Full-family299 is a real procedure, never a
-- source callback or a supplied result. All branches return the child list.
def branchesBody15 : Expr :=
  .letE (.call 15 [.var 1,.var 4])
    (.letE (.call 107 [.var 0])
      (.letE (.call 24 [.var 2,.var 3,.var 0,.var 6])
        (.ite (.isnil (.var 0))
          (.letE (.call 108 [.var 5,.var 2])
            (.letE (.call 37 [.var 4,.var 5,.var 0,.var 8])
              (.ite (.isnil (.var 0))
                (.letE (.call 299 [.var 5,.var 6,.var 8,.var 9])
                  (.call 262 [.var 6,.var 7,.var 0,.var 10]))
                (.call 40 [.var 5,.var 6,.fst (.var 0),.var 9]))))
          (.call 42 [.var 3,.var 4,.fst (.var 0),.var 7]))))

-- [edges,initial,state,n]. Decision encoding: pair0 optionAnswer / pair1 list.
def nodeBody15 : Expr :=
  .letE (.call 5 [.var 0,.var 2,.var 3])
    (.letE (.call 12 [.var 0,.var 4])
      (.ite (.var 0) (.pair (.lit 0) .nil)
        (.letE (.call 15 [.var 1,.var 5])
          (.ite (.bin .eq (.var 0) (.lit 0))
            (.pair (.lit 0) (.call 182 [.var 3,.var 2,.var 6]))
            (.letE (.call 109 [.var 4,.lit Sampling.compositionM0])
              (.ite (.bin .le (.var 1) (.var 0))
                (.pair (.lit 0) (.call 190 [.var 4,.var 3,.var 7]))
                (.letE (.call 113 [.var 1])
                  (.pair (.lit 1) (.call 351 [.var 5,.var 4,.var 6,
                    .bin .add (.lit 1) (.var 0),.var 8])))))))))

-- [edges,initial,fuel,state,n]. Recursive calls have explicit argument lists.
def executeBody15 : Expr :=
  .ite (.bin .eq (.var 2) (.lit 0)) .nil
    (.letE (.call 350 [.var 0,.var 1,.var 3,.var 4])
      (.ite (.bin .eq (.fst (.var 0)) (.lit 0)) (.snd (.var 0))
        (.call 353 [.var 1,.var 2,.bin .sub (.var 3) (.lit 1),.snd (.var 0),.var 5])))

-- [edges,initial,fuel,children,n]. Short circuit occurs only after an answer.
def scanBody15 : Expr :=
  .ite (.isnil (.var 3)) .nil
    (.letE (.call 352 [.var 0,.var 1,.var 2,.fst (.var 3),.var 4])
      (.ite (.isnil (.var 0))
        (.call 353 [.var 1,.var 2,.var 3,.snd (.var 4),.var 5]) (.var 0)))

-- [edges,state,n]. The initial measure is computed AFTER normalization.
def articleSolveBody15 : Expr :=
  .letE (.call 13 [.var 0,.var 1,.var 2])
    (.ite (.isnil (.var 0)) .nil
      (.letE (.call 15 [.fst (.var 0),.var 3])
        (.call 352 [.var 2,.var 0,.bin .add (.var 0) (.lit 1),.fst (.var 1),.var 4])))

def articleMaterializedBody15 : Expr :=
  .letE (.call 354 [.var 0,.var 1,.var 2])
    (.ite (.isnil (.var 0)) .nil (.pair (.call 185 [.fst (.var 0),.var 3]) .nil))

def articleSerializedBody15 : Expr :=
  .letE (.call 355 [.var 0,.var 1,.var 2])
    (.ite (.isnil (.var 0)) .nil (.pair (.call 114 [.fst (.var 0)]) .nil))

def orchestrationEntries15 : Program :=
  [(350,nodeBody15),(351,branchesBody15),(352,executeBody15),(353,scanBody15),
   (354,articleSolveBody15),(355,articleMaterializedBody15),(356,articleSerializedBody15)]

def decisionVal15 {n : Nat} : Costed.Decision (Exec.State n) (TwoSAT.TerminalColorData n) → Value
  | .done answer => .pair (.nat 0) (SAT.terminalOptionVal15 answer)
  | .split children => .pair (.nat 1) (Family15.statesVal children)

end SmallDiameterColoring.SIM14.D2Program15
