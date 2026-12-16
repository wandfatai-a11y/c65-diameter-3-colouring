import SmallDiameterColoring.BinaryWords16
import SmallDiameterColoring.InputHeap15
import SmallDiameterColoring.BinaryFrameMachine13

namespace SmallDiameterColoring.SIM16.BinaryInput
open SIM14 Binary

-- A prefix code for the existing semantic Value. Naturals remain binary words
-- in the parser result; decoding an unbounded natural is not an instruction.
def valueBits : Value → List Bool
  | .nil => [false,false]
  | .nat n => false::true::BinaryEquality10.frame n.bits
  | .pair a b => true::(valueBits a++valueBits b)

def binaryTree : Value → Value
  | .nil => .pair .nil .nil
  | .nat n => .pair (.nat 0) (wordVal n.bits)
  | .pair a b => .pair (.nat 1) (.pair (binaryTree a) (binaryTree b))

def frameBody : Expr :=
  .ite (.fst (.var 0))
    (.letE (.call 501 [.snd (.snd (.var 0))])
      (.pair (.pair (.fst (.snd (.var 1))) (.fst (.var 0))) (.snd (.var 0))))
    (.pair .nil (.snd (.var 0)))

def pairBranch : Expr :=
  .letE (.call 500 [.snd (.var 0)])
      (.letE (.call 500 [.snd (.var 0)])
        (.pair (.pair (.lit 1) (.pair (.fst (.var 1)) (.fst (.var 0)))) (.snd (.var 0))))

def natBranch : Expr :=
  .letE (.call 501 [.snd (.snd (.var 0))])
    (.pair (.pair (.lit 0) (.fst (.var 0))) (.snd (.var 0)))

def nilBranch : Expr := .pair (.pair .nil .nil) (.snd (.snd (.var 0)))

def valueBody : Expr :=
  .ite (.fst (.var 0)) pairBranch (.ite (.fst (.snd (.var 0))) natBranch nilBranch)

def parserEntries : Program := [(500,valueBody),(501,frameBody)]

theorem frame_no_scalar : noScalar frameBody=true := rfl
theorem value_no_scalar : noScalar valueBody=true := rfl

theorem frame_execution (p : Program) (code : lookup p 501=some frameBody)
    (bits tail : List Bool) :
    Eval p [wordVal (BinaryEquality10.frame bits++tail)] frameBody
      (.pair (wordVal bits) (wordVal tail)) (7+bits.length*(p.length+21)) := by
  induction bits with
  | nil =>
    have cond : Eval p [wordVal (false::tail)] (.fst (.var 0)) (.nat 0) 2 :=
      Eval.fst (Eval.var rfl)
    have out : Eval p [wordVal (false::tail)] (.pair .nil (.snd (.var 0)))
        (.pair .nil (wordVal tail)) 4 := Eval.pair (Eval.nil _) (Eval.snd (Eval.var rfl))
    have all := Eval.ite_zero (yes :=
      .letE (.call 501 [.snd (.snd (.var 0))])
        (.pair (.pair (.fst (.snd (.var 1))) (.fst (.var 0))) (.snd (.var 0)))) cond out
    simpa only [frameBody,BinaryEquality10.frame,List.cons_append,wordVal_nil,List.length_nil,Nat.zero_mul,Nat.add_zero] using all
  | cons b bs ih =>
    let env := [wordVal (true::b::(BinaryEquality10.frame bs++tail))]
    have argv : Evals p env [.snd (.snd (.var 0))]
        [wordVal (BinaryEquality10.frame bs++tail)] 5 :=
      Evals.cons (Eval.snd (Eval.snd (Eval.var rfl))) (Evals.nil _)
    have rec := Eval.call argv code ih
    let result := Value.pair (wordVal bs) (wordVal tail)
    have out : Eval p (result::env)
        (.pair (.pair (.fst (.snd (.var 1))) (.fst (.var 0))) (.snd (.var 0)))
        (.pair (wordVal (b::bs)) (wordVal tail)) 10 :=
      Eval.pair (Eval.pair (Eval.fst (Eval.snd (Eval.var rfl))) (Eval.fst (Eval.var rfl)))
        (Eval.snd (Eval.var rfl))
    have cond : Eval p env (.fst (.var 0)) (.nat 1) 2 := Eval.fst (Eval.var rfl)
    have all := Eval.ite_pos (no := .pair .nil (.snd (.var 0)))
      (by decide : (1 : Nat)≠0) cond (Eval.letE rec out)
    convert all using 1 <;>
      (try simp only [frameBody,BinaryEquality10.frame,List.cons_append,List.length_cons,Nat.size_one]) <;> ring

def parseTime (p : Program) : Value → Nat
  | .nil => 14
  | .nat n => 29+p.length+n.bits.length*(p.length+21)
  | .pair a b => parseTime p a+parseTime p b+2*p.length+28

theorem value_execution (p : Program) (cv : lookup p 500=some valueBody)
    (cf : lookup p 501=some frameBody) (v : Value) (tail : List Bool) :
    Eval p [wordVal (valueBits v++tail)] valueBody
      (.pair (binaryTree v) (wordVal tail)) (parseTime p v) := by
  induction v generalizing tail with
  | nil =>
    let env := [wordVal (false::false::tail)]
    have first : Eval p env (.fst (.var 0)) (.nat 0) 2 := Eval.fst (Eval.var rfl)
    have second : Eval p env (.fst (.snd (.var 0))) (.nat 0) 3 :=
      Eval.fst (Eval.snd (Eval.var rfl))
    have out : Eval p env (.pair (.pair .nil .nil) (.snd (.snd (.var 0))))
        (.pair (.pair .nil .nil) (wordVal tail)) 7 :=
      Eval.pair (Eval.pair (Eval.nil _) (Eval.nil _)) (Eval.snd (Eval.snd (Eval.var rfl)))
    exact Eval.ite_zero (yes := pairBranch) first (Eval.ite_zero (yes := natBranch) second out)
  | nat n =>
    let env := [wordVal (false::true::(BinaryEquality10.frame n.bits++tail))]
    have argv : Evals p env [.snd (.snd (.var 0))]
        [wordVal (BinaryEquality10.frame n.bits++tail)] 5 :=
      Evals.cons (Eval.snd (Eval.snd (Eval.var rfl))) (Evals.nil _)
    have rec := Eval.call argv cf (frame_execution p cf n.bits tail)
    let result := Value.pair (wordVal n.bits) (wordVal tail)
    have ef : Eval p (result::env) (.fst (.var 0)) (wordVal n.bits) 2 := Eval.fst (Eval.var rfl)
    have et : Eval p (result::env) (.snd (.var 0)) (wordVal tail) 2 := Eval.snd (Eval.var rfl)
    have lit : Eval p (result::env) (.lit 0) (.nat 0) 1 := by
      simpa only [Nat.size_zero] using Eval.lit (p := p) (result::env) 0
    have out : Eval p (result::env) (.pair (.pair (.lit 0) (.fst (.var 0))) (.snd (.var 0)))
        (.pair (.pair (.nat 0) (wordVal n.bits)) (wordVal tail)) 7 :=
      Eval.pair (Eval.pair lit ef) et
    have first : Eval p env (.fst (.var 0)) (.nat 0) 2 := Eval.fst (Eval.var rfl)
    have second : Eval p env (.fst (.snd (.var 0))) (.nat 1) 3 :=
      Eval.fst (Eval.snd (Eval.var rfl))
    have all := Eval.ite_zero (yes := pairBranch) first
      (Eval.ite_pos (no := nilBranch)
        (by decide : (1 : Nat)≠0) second (Eval.letE rec out))
    convert all using 1 <;>
      (try simp only [valueBody,natBranch,valueBits,binaryTree,parseTime,List.cons_append,Nat.size_one,Nat.size_zero]) <;> ring
  | pair a b ia ib =>
    let env := [wordVal (true::(valueBits a++(valueBits b++tail)))]
    have argA : Evals p env [.snd (.var 0)]
        [wordVal (valueBits a++(valueBits b++tail))] 4 :=
      Evals.cons (Eval.snd (Eval.var rfl)) (Evals.nil _)
    have recA := Eval.call argA cv (ia (valueBits b++tail))
    let left := Value.pair (binaryTree a) (wordVal (valueBits b++tail))
    have argB : Evals p (left::env) [.snd (.var 0)] [wordVal (valueBits b++tail)] 4 :=
      Evals.cons (Eval.snd (Eval.var rfl)) (Evals.nil _)
    have recB := Eval.call argB cv (ib tail)
    let right := Value.pair (binaryTree b) (wordVal tail)
    have lit : Eval p (right::left::env) (.lit 1) (.nat 1) 2 := by
      simpa only [Nat.size_one] using Eval.lit (p := p) (right::left::env) 1
    have out : Eval p (right::left::env)
        (.pair (.pair (.lit 1) (.pair (.fst (.var 1)) (.fst (.var 0)))) (.snd (.var 0)))
        (.pair (binaryTree (.pair a b)) (wordVal tail)) 12 :=
      Eval.pair (Eval.pair lit
        (Eval.pair (Eval.fst (Eval.var rfl)) (Eval.fst (Eval.var rfl)))) (Eval.snd (Eval.var rfl))
    have first : Eval p env (.fst (.var 0)) (.nat 1) 2 := Eval.fst (Eval.var rfl)
    have all := Eval.ite_pos (no := .ite (.fst (.snd (.var 0))) natBranch nilBranch)
      (by decide : (1 : Nat)≠0) first (Eval.letE recA (Eval.letE recB out))
    convert all using 1 <;>
      (try simp only [valueBody,pairBranch,valueBits,binaryTree,parseTime,List.cons_append,List.append_assoc,Nat.size_one,env]) <;> ring

theorem parseTime_linear (p : Program) (v : Value) :
    parseTime p v ≤ (3*p.length+90)*(valueBits v).length := by
  induction v with
  | nil => simp [parseTime,valueBits]; omega
  | nat n =>
    simp only [parseTime,valueBits,List.length_cons,BinaryEquality10.frame_length]
    nlinarith
  | pair a b ia ib =>
    simp only [parseTime,valueBits,List.length_cons,List.length_append]
    nlinarith

theorem parser_code_value : lookup parserEntries 500=some valueBody := rfl
theorem parser_code_frame : lookup parserEntries 501=some frameBody := rfl

theorem closed_value_execution (v : Value) (tail : List Bool) :
    Eval parserEntries [wordVal (valueBits v++tail)] valueBody
      (.pair (binaryTree v) (wordVal tail)) (parseTime parserEntries v) :=
  value_execution parserEntries rfl rfl v tail

end SmallDiameterColoring.SIM16.BinaryInput
