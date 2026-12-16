import SmallDiameterColoring.PrimePrograms15
import SmallDiameterColoring.PropagationProgram14

namespace SmallDiameterColoring.SIM14.Output15
open Arithmetic Parameters Propagation

def colorBits15 (c : Color) : List Bool :=
  if c.val=0 then [false,false] else if c.val=1 then [false,true] else [true,false]

def serialize15 (xs : List Color) : List Bool := xs.flatMap colorBits15

def deserialize15 : List Bool → Option (List Color)
  | [] => some []
  | a::b::tail => if a && b then none else
      (deserialize15 tail).map ((if a then (2 : Color) else if b then 1 else 0)::·)
  | [_] => none

theorem deserialize_serialize15 (xs : List Color) : deserialize15 (serialize15 xs)=some xs := by
  induction xs with
  | nil => rfl
  | cons c cs ih =>
    have hh := congrArg (Option.map (List.cons c)) ih
    fin_cases c <;> simpa [serialize15,colorBits15,deserialize15] using hh

theorem serialize_injective15 : Function.Injective serialize15 := by
  intro xs ys he
  have hh := congrArg deserialize15 he
  simpa only [deserialize_serialize15,Option.some.injEq] using hh

theorem serialize_length15 (xs : List Color) : (serialize15 xs).length=2*xs.length := by
  induction xs with
  | nil => rfl
  | cons c cs ih => fin_cases c <;> simp [serialize15,colorBits15] at * <;> omega

def prefixExpr15 (a b : Bool) : Expr :=
  .pair (.lit (if a then 1 else 0)) (.pair (.lit (if b then 1 else 0)) (.var 0))

def serializeFinish15 : Expr :=
  .ite (.bin .eq (.var 1) (.lit 0)) (prefixExpr15 false false)
    (.ite (.bin .eq (.var 1) (.lit 1)) (prefixExpr15 false true) (prefixExpr15 true false))

def serializeBody15 : Expr :=
  .ite (.isnil (.var 0)) .nil
    (.letE (.fst (.var 0)) (.letE (.call 114 [.snd (.var 1)]) serializeFinish15))

private theorem prefix_execution15 (p : Program) (tail : Value) (rest : List Value) (a b : Bool) :
    Eval p (tail::rest) (prefixExpr15 a b) (.pair (boolVal a) (.pair (boolVal b) tail))
      ((if a then 1 else 0 : Nat).size+(if b then 1 else 0 : Nat).size+5) := by
  convert Eval.pair (Eval.lit (p := p) (tail::rest) (if a then 1 else 0))
    (Eval.pair (Eval.lit (p := p) (tail::rest) (if b then 1 else 0))
      (Eval.var (p := p) (rfl : (tail::rest)[0]?=some tail))) using 1 <;>
    (try simp only [prefixExpr15,boolVal]) <;> omega

theorem serialize_finish_execution15 (p : Program) (c : Color) (bits : List Bool) (rest : List Value) :
    BoundedRun p (listVal (bits.map boolVal)::.nat c.val::rest) serializeFinish15
      (listVal (((colorBits15 c)++bits).map boolVal)) 1000 := by
  let env := listVal (bits.map boolVal)::Value.nat c.val::rest
  have c0 : Eval p env (.bin .eq (.var 1) (.lit 0)) (.nat (if c.val=0 then 1 else 0))
      (3+scalarCost .eq c.val 0) := by
    simpa [evalOp] using Eval.bin BinOp.eq
      (Eval.var (p := p) (rfl : env[1]?=some (.nat c.val))) (Eval.lit env 0)
  have c1 : Eval p env (.bin .eq (.var 1) (.lit 1)) (.nat (if c.val=1 then 1 else 0))
      (4+scalarCost .eq c.val 1) := by
    simpa [evalOp] using Eval.bin BinOp.eq
      (Eval.var (p := p) (rfl : env[1]?=some (.nat c.val))) (Eval.lit env 1)
  have e00 := prefix_execution15 p (listVal (bits.map boolVal)) (.nat c.val::rest) false false
  have e01 := prefix_execution15 p (listVal (bits.map boolVal)) (.nat c.val::rest) false true
  have e10 := prefix_execution15 p (listVal (bits.map boolVal)) (.nat c.val::rest) true false
  fin_cases c
  · refine ⟨10+scalarCost .eq 0 0,?_,by norm_num [scalarCost,evalOp]⟩
    have r := Eval.ite_pos (no := Expr.ite (.bin .eq (.var 1) (.lit 1))
      (prefixExpr15 false true) (prefixExpr15 true false))
      (by decide : (1 : Nat)≠0) (by simpa using c0) e00
    convert r using 1 <;> (try simp [serializeFinish15,colorBits15,listVal,boolVal]) <;> omega
  · refine ⟨16+scalarCost .eq 1 0+scalarCost .eq 1 1,?_,by norm_num [scalarCost,evalOp]⟩
    have r := Eval.ite_zero (yes := prefixExpr15 false false) (by simpa using c0)
      (Eval.ite_pos (no := prefixExpr15 true false) (by decide : (1 : Nat)≠0) (by simpa using c1) e01)
    convert r using 1 <;> (try simp [serializeFinish15,colorBits15,listVal,boolVal]) <;> omega
  · have sizeTwo : (2 : Nat).size=2 := by simpa using Nat.size_pow (n := 1)
    refine ⟨15+scalarCost .eq 2 0+scalarCost .eq 2 1,?_,by norm_num [scalarCost,evalOp,sizeTwo]⟩
    have r := Eval.ite_zero (yes := prefixExpr15 false false) (by simpa using c0)
      (Eval.ite_zero (yes := prefixExpr15 false true) (by simpa using c1) e10)
    convert r using 1 <;> (try simp [serializeFinish15,colorBits15,listVal,boolVal]) <;> omega

theorem serialize_body_execution15 (p : Program) (hp : lookup p 114=some serializeBody15) (xs : List Color) :
    BoundedRun p [listVal (xs.map (fun c => .nat c.val))] serializeBody15
      (listVal ((serialize15 xs).map boolVal)) (5+xs.length*(p.length+1100)) := by
  induction xs with
  | nil =>
    refine ⟨5,?_,by simp⟩
    have r := Eval.ite_pos (no := Expr.letE (.fst (.var 0))
      (.letE (.call 114 [.snd (.var 1)]) serializeFinish15)) (by decide : (1 : Nat)≠0)
      (Eval.isnil_nil (Eval.var (p := p) (rfl : ([Value.nil] : List Value)[0]?=some .nil))) (Eval.nil (p := p) [.nil])
    simpa [serializeBody15,serialize15,listVal] using r
  | cons c cs ih =>
    obtain ⟨tt,et,hbt⟩ := ih
    have args : Evals p [.nat c.val,listVal ((c::cs).map (fun x => .nat x.val))]
        [.snd (.var 1)] [listVal (cs.map (fun x => .nat x.val))] 5 :=
      Evals.cons (Eval.snd (Eval.var rfl)) (Evals.nil _)
    have rec := Eval.call args hp et
    obtain ⟨tf,ef,hbf⟩ := serialize_finish_execution15 p c (serialize15 cs)
      [listVal ((c::cs).map (fun x => .nat x.val))]
    have head : Eval p [listVal ((c::cs).map (fun x => .nat x.val))]
        (.fst (.var 0)) (.nat c.val) 2 := Eval.fst (Eval.var rfl)
    have outer : Eval p [listVal ((c::cs).map (fun x => .nat x.val))] (.isnil (.var 0)) (.nat 0) 2 :=
      Eval.isnil_pair (Eval.var rfl)
    have result := Eval.ite_zero (yes := Expr.nil) outer (Eval.letE head (Eval.letE rec ef))
    refine ⟨tt+p.length+13+tf,?_,?_⟩
    · convert result using 1 <;> (try simp only [serializeBody15,serialize15,List.flatMap_cons]) <;> ring
    · simp only [List.length_cons]
      nlinarith

end SmallDiameterColoring.SIM14.Output15
