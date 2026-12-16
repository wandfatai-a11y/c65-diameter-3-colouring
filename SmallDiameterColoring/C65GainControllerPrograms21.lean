import SmallDiameterColoring.C65GainControlSource21

namespace SmallDiameterColoring.D3C65.Gain.Control21
open SIM14 SIM14.Family15

/-- [n,domains,ALL tables,fuel]. The fuel is a finite integer, and the only
callbacks are statically named procedures in the common language. -/
def gainSolveBody21 : Expr := .ite (.bin .eq (.var 3) (.lit 0))
  (.call 13008 [.var 0,.var 1,.var 2])
  (.letE (.call 12 [.var 1,.var 0])
    (.ite (.var 0) .nil
      (.letE (.call 13100 [.var 1,.var 2,.var 3])
        (.ite (.isnil (.var 0)) (.call 13008 [.var 2,.var 3,.var 4])
          (.letE (.bin .sub (.var 5) (.lit 1)) (.call 13107 [.fst (.var 1),.var 0]))))))

/-- The child tuple is [n,domains,tables]; the frame is separate finite data.
The scan includes rejected children and stops at the first successful answer. -/
def gainScanBody21 : Expr := .ite (.isnil (.var 0)) .nil
  (.letE (.fst (.var 0))
    (.letE (.fst (.var 0))
      (.letE (.call 13106 [frameField21 0 0,frameField21 0 1,frameField21 0 2,.var 3])
        (.ite (.isnil (.var 0)) (.call 13107 [.snd (.var 3),.var 4])
          (.call 13108 [.var 0,.snd (.var 2)])))))

/-- [successful optional answer,frame]. Applying a finite frame executes the
paid vertex-by-vertex materialized reconstruction. -/
def gainReturnedBody21 : Expr :=
  .letE (.call 13004 [.var 1,.fst (.var 0)]) (.pair (.var 0) .nil)

def gainControllerEntries21 : Program :=
  [(13106,gainSolveBody21),(13107,gainScanBody21),(13108,gainReturnedBody21)]

end SmallDiameterColoring.D3C65.Gain.Control21
