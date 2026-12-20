import Round24Loader
import Round24Emit

namespace SmallDiameterColoring.SIM24.Smoke
open SIM14 (Value)
open CommonMemory14

def untilHalt {α : Type} (step : α → Option α) : Nat → α → α
  | 0, current => current
  | n+1,current =>
    match step current with
    | none => current
    | some next => untilHalt step n next

def checkLoader (v : Value) : Bool :=
  let initial := initialize15 [] v
  let x := untilHalt Loader.step 1000 (Turing.initList Loader.machine (Loader.wire v))
  (Loader.step x).isNone &&
  x.stk 5 == Round23.Memory.heapCode initial.memory &&
  x.stk 1 == Loader.refWord initial.root &&
  (x.stk 0).isEmpty && (x.stk 3).isEmpty && (x.stk 4).isEmpty

def checkEmit (input : List Bool) (output : List Bool) : Bool :=
  let x := untilHalt Emit.step 100 (Turing.initList Emit.machine input)
  (Emit.step x).isNone && x.stk 2 == output && (x.stk 0).isEmpty && (x.stk 1).isEmpty

#guard checkLoader .nil
#guard checkLoader (.nat 0)
#guard checkLoader (.pair (.pair (.nat 15) .nil) (.pair (.nat 2) (.nat 1)))
#guard checkEmit (SIM16.BinaryInput.valueBits (Emit.answerValue none)) [false]
#guard checkEmit (SIM16.BinaryInput.valueBits (Emit.answerValue (some []))) [true]
#guard checkEmit (SIM16.BinaryInput.valueBits (Emit.answerValue (some [0,1,2]))) [true,false,false,true,false,false,true]
end SmallDiameterColoring.SIM24.Smoke
