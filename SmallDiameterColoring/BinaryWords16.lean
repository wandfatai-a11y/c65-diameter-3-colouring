import SmallDiameterColoring.CommonMachine14
import SmallDiameterColoring.BinaryEqualityMachine10

namespace SmallDiameterColoring.SIM16.Binary
open SIM14

def wordVal (bits : List Bool) : Value := listVal (bits.map boolVal)
abbrev decode : List Bool → Nat := BinaryEquality10.decodeNat
def bitValue (b : Bool) : Nat := if b then 1 else 0

theorem wordVal_nil : wordVal []=.nil := rfl
theorem wordVal_cons (b : Bool) (bs : List Bool) : wordVal (b::bs)=.pair (boolVal b) (wordVal bs) := rfl
theorem decode_nil : decode []=0 := rfl
theorem decode_cons (b : Bool) (bs : List Bool) : decode (b::bs)=bitValue b+2*decode bs := by
  cases b <;> simp [decode,BinaryEquality10.decodeNat,Nat.bit,bitValue] <;> omega
theorem decode_bits (n : Nat) : decode n.bits=n := BinaryEquality10.decodeNat_bits n

def headBit : List Bool → Bool | [] => false | b::_ => b
def tailBits : List Bool → List Bool | [] => [] | _::bs => bs

def headExpr (i : Nat) : Expr := .ite (.isnil (.var i)) (.lit 0) (.fst (.var i))
def tailExpr (i : Nat) : Expr := .ite (.isnil (.var i)) .nil (.snd (.var i))

theorem ite_bool_execution {p : Program} {env : List Value} {c : Expr} {yes no : Expr}
    {b : Bool} {v : Value} {tc t : Nat}
    (hc : Eval p env c (boolVal b) tc)
    (branch : Eval p env (if b then yes else no) v t) :
    Eval p env (.ite c yes no) v (tc+t+if b then 2 else 1) := by
  cases b with
  | false => simpa only [boolVal,Bool.false_eq_true,ite_false] using Eval.ite_zero hc branch
  | true => simpa only [boolVal,ite_true,Nat.size_one,Nat.add_assoc,Nat.reduceAdd] using Eval.ite_pos (no := no) (by decide : (1 : Nat)≠0) hc branch

theorem head_execution (p : Program) (env : List Value) (i : Nat) (xs : List Bool)
    (h : env[i]?=some (wordVal xs)) :
    ∃ t, Eval p env (headExpr i) (boolVal (headBit xs)) t ∧ t ≤ 2*i+10 := by
  cases xs with
  | nil =>
    have e := Eval.ite_pos (no := Expr.fst (.var i)) (by decide : (1 : Nat)≠0)
      (Eval.isnil_nil (Eval.var (p := p) h)) (Eval.lit env 0)
    refine ⟨_,e,?_⟩
    simp only [Nat.size_zero,Nat.size_one]; omega
  | cons b bs =>
    have e := Eval.ite_zero (yes := Expr.lit 0)
      (Eval.isnil_pair (Eval.var (p := p) h)) (Eval.fst (Eval.var h))
    exact ⟨_,e,by omega⟩

theorem tail_execution (p : Program) (env : List Value) (i : Nat) (xs : List Bool)
    (h : env[i]?=some (wordVal xs)) :
    ∃ t, Eval p env (tailExpr i) (wordVal (tailBits xs)) t ∧ t ≤ 2*i+10 := by
  cases xs with
  | nil =>
    have e := Eval.ite_pos (no := Expr.snd (.var i)) (by decide : (1 : Nat)≠0)
      (Eval.isnil_nil (Eval.var (p := p) h)) (Eval.nil env)
    exact ⟨_,e,by simp only [Nat.size_one]; omega⟩
  | cons b bs =>
    have e := Eval.ite_zero (yes := Expr.nil)
      (Eval.isnil_pair (Eval.var (p := p) h)) (Eval.snd (Eval.var h))
    exact ⟨_,e,by omega⟩

-- A syntactic audit: these bodies contain no scalar arithmetic instruction.
mutual
def noScalar : Expr → Bool
  | .var _ | .lit _ | .nil => true
  | .pair a b | .letE a b => noScalar a && noScalar b
  | .fst a | .snd a | .isnil a => noScalar a
  | .bin _ _ _ => false
  | .ite a b c => noScalar a && noScalar b && noScalar c
  | .call _ es => noScalarList es
def noScalarList : List Expr → Bool
  | [] => true
  | e::es => noScalar e && noScalarList es
end

end SmallDiameterColoring.SIM16.Binary
