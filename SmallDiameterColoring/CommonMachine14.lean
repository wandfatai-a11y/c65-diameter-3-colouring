import Mathlib.Data.Nat.Size
import Mathlib.Tactic

namespace SmallDiameterColoring.SIM14

inductive Value where
  | nat (n : Nat)
  | nil
  | pair (head tail : Value)
  deriving DecidableEq, Repr

def boolVal (b : Bool) : Value := .nat (if b then 1 else 0)
def listVal (xs : List Value) : Value := xs.foldr Value.pair .nil

inductive BinOp where
  | eq | le | lt | add | sub | mul | div | mod
  deriving DecidableEq, Repr, Fintype

def evalOp : BinOp → Nat → Nat → Nat
  | .eq,a,b => if a=b then 1 else 0
  | .le,a,b => if a≤b then 1 else 0
  | .lt,a,b => if a<b then 1 else 0
  | .add,a,b => a+b
  | .sub,a,b => a-b
  | .mul,a,b => a*b
  | .div,a,b => a/b
  | .mod,a,b => a%b

-- A logarithmic-cost arithmetic RAM convention with a deliberately loose
-- school-arithmetic bit tariff. There is no arbitrary-function instruction.
def scalarCost (op : BinOp) (a b : Nat) : Nat :=
  1+(a.size+b.size+(evalOp op a b).size+1)^3

inductive Expr where
  | var (index : Nat)
  | lit (n : Nat)
  | nil
  | pair (head tail : Expr)
  | fst (value : Expr)
  | snd (value : Expr)
  | isnil (value : Expr)
  | bin (op : BinOp) (left right : Expr)
  | ite (condition yes no : Expr)
  | letE (value body : Expr)
  | call (label : Nat) (arguments : List Expr)
  deriving Repr

-- A finite association list of closed first-order procedure bodies.
abbrev Program := List (Nat × Expr)
def lookup (p : Program) (label : Nat) : Option Expr :=
  (p.find? fun entry => entry.1==label).map Prod.snd

mutual
inductive Eval (p : Program) : List Value → Expr → Value → Nat → Prop where
  | var {env : List Value} {i : Nat} {v : Value}
      (h : env[i]?=some v) : Eval p env (.var i) v (i+1)
  | lit (env : List Value) (n : Nat) : Eval p env (.lit n) (.nat n) (n.size+1)
  | nil (env : List Value) : Eval p env .nil .nil 1
  | pair {env : List Value} {a b : Expr} {v w : Value} {ta tb : Nat}
      (ha : Eval p env a v ta) (hb : Eval p env b w tb) :
      Eval p env (.pair a b) (.pair v w) (ta+tb+1)
  | fst {env : List Value} {e : Expr} {v w : Value} {t : Nat}
      (h : Eval p env e (.pair v w) t) : Eval p env (.fst e) v (t+1)
  | snd {env : List Value} {e : Expr} {v w : Value} {t : Nat}
      (h : Eval p env e (.pair v w) t) : Eval p env (.snd e) w (t+1)
  | isnil_nil {env : List Value} {e : Expr} {t : Nat}
      (h : Eval p env e .nil t) : Eval p env (.isnil e) (.nat 1) (t+1)
  | isnil_nat {env : List Value} {e : Expr} {n t : Nat}
      (h : Eval p env e (.nat n) t) : Eval p env (.isnil e) (.nat 0) (t+1)
  | isnil_pair {env : List Value} {e : Expr} {v w : Value} {t : Nat}
      (h : Eval p env e (.pair v w) t) : Eval p env (.isnil e) (.nat 0) (t+1)
  | bin {env : List Value} {a b : Expr} {x y ta tb : Nat} (op : BinOp)
      (ha : Eval p env a (.nat x) ta) (hb : Eval p env b (.nat y) tb) :
      Eval p env (.bin op a b) (.nat (evalOp op x y)) (ta+tb+scalarCost op x y)
  | ite_zero {env : List Value} {c yes no : Expr} {v : Value} {tc t : Nat}
      (hc : Eval p env c (.nat 0) tc) (hn : Eval p env no v t) :
      Eval p env (.ite c yes no) v (tc+t+1)
  | ite_pos {env : List Value} {c yes no : Expr} {v : Value} {n tc t : Nat}
      (hne : n≠0) (hc : Eval p env c (.nat n) tc) (hy : Eval p env yes v t) :
      Eval p env (.ite c yes no) v (tc+t+n.size+1)
  | letE {env : List Value} {e body : Expr} {v w : Value} {te tb : Nat}
      (he : Eval p env e v te) (hb : Eval p (v::env) body w tb) :
      Eval p env (.letE e body) w (te+tb+1)
  | call {env args : List Value} {label : Nat} {es : List Expr} {body : Expr} {v : Value} {ta tb : Nat}
      (ha : Evals p env es args ta) (code : lookup p label=some body)
      (hb : Eval p args body v tb) : Eval p env (.call label es) v (ta+tb+p.length+1)
inductive Evals (p : Program) : List Value → List Expr → List Value → Nat → Prop where
  | nil (env : List Value) : Evals p env [] [] 1
  | cons {env vs : List Value} {e : Expr} {es : List Expr} {v : Value} {te ts : Nat}
      (he : Eval p env e v te) (hs : Evals p env es vs ts) :
      Evals p env (e::es) (v::vs) (te+ts+1)
end

theorem scalarCost_pos (op : BinOp) (a b : Nat) : 0<scalarCost op a b := by
  unfold scalarCost
  omega

theorem eval_pos {p : Program} {env : List Value} {e : Expr} {v : Value} {t : Nat}
    (h : Eval p env e v t) : 0<t := by
  cases h <;> (try unfold scalarCost) <;> omega

theorem evals_pos {p : Program} {env vs : List Value} {es : List Expr} {t : Nat}
    (h : Evals p env es vs t) : 0<t := by cases h <;> omega

-- Useful only for proofs of a closed routine: body is checked by table lookup.
theorem call_of_body {p : Program} {env args : List Value} {label : Nat} {es : List Expr}
    {body : Expr} {v : Value} {ta tb : Nat} (ha : Evals p env es args ta)
    (code : lookup p label=some body) (hb : Eval p args body v tb) :
    Eval p env (.call label es) v (ta+tb+p.length+1) := Eval.call ha code hb

end SmallDiameterColoring.SIM14
