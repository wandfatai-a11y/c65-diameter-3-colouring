import SmallDiameterColoring.C65OrdinaryControlReturned20

namespace SmallDiameterColoring.D3C65.OrdinaryControl20
open SIM14 SIM14.Family15

/-- [edges,state,n,fuel]; only finite, statically named procedures are called. -/
def solveBody20 : Expr := .ite (.bin .eq (.var 3) (.lit 0))
  (.call 9870 [.var 0,.var 1,.var 2])
  (.letE (.call 12 [.var 1,.var 2])
    (.ite (.var 0) .nil
      (.letE (.call 9505 [.var 1,.var 2,.var 3])
        (.ite (.isnil (.var 0)) (.call 9870 [.var 2,.var 3,.var 4])
          (.letE (.bin .sub (.var 5) (.lit 1)) (.call 9507 [.fst (.var 1),.var 0]))))))

/-- [physical branches,remaining fuel]. Children are tried in source order;
only a successful child is reconstructed, through a finite tagged frame. -/
def scanBody20 : Expr := .ite (.isnil (.var 0)) .nil
  (.letE (.fst (.var 0))
    (.letE (.fst (.var 0))
      (.letE (.call 9506 [listField 0 1,listField 0 2,listField 0 0,.var 3])
        (.ite (.isnil (.var 0)) (.call 9507 [.snd (.var 3),.var 4])
          (.call 9508 [.var 0,.snd (.var 2)])))))

def controllerEntries20 : Program :=[(9506,solveBody20),(9507,scanBody20)]

end SmallDiameterColoring.D3C65.OrdinaryControl20
