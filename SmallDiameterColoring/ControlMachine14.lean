import SmallDiameterColoring.CommonMachine14

namespace SmallDiameterColoring.SIM14

-- Saved continuations are first-order data. No field contains a function.
inductive Frame where
  | pairLeft (right : Expr) (env : List Value)
  | pairRight (left : Value)
  | fst | snd | isnil
  | binLeft (op : BinOp) (right : Expr) (env : List Value)
  | binRight (op : BinOp) (left : Nat)
  | branch (yes no : Expr) (env : List Value)
  | bind (body : Expr) (env : List Value)
  | argsHead (tail : List Expr) (env : List Value)
  | argsTail (head : Value)
  | call (label : Nat)
  deriving Repr

inductive Mode where
  | eval (env : List Value) (code : Expr)
  | ret (value : Value)
  | args (env : List Value) (code : List Expr)
  | retArgs (values : List Value)
  deriving Repr

structure Config where
  mode : Mode
  stack : List Frame
  deriving Repr

-- Costs are returned by the semantics; no accumulated observer is a register.
def step (p : Program) : Config → Option (Config × Nat)
  | ⟨.eval env (.var i),k⟩ => (env[i]?).map fun v => (⟨.ret v,k⟩,i+1)
  | ⟨.eval _ (.lit n),k⟩ => some (⟨.ret (.nat n),k⟩,n.size+1)
  | ⟨.eval _ .nil,k⟩ => some (⟨.ret .nil,k⟩,1)
  | ⟨.eval env (.pair a b),k⟩ => some (⟨.eval env a,.pairLeft b env::k⟩,1)
  | ⟨.eval env (.fst e),k⟩ => some (⟨.eval env e,.fst::k⟩,1)
  | ⟨.eval env (.snd e),k⟩ => some (⟨.eval env e,.snd::k⟩,1)
  | ⟨.eval env (.isnil e),k⟩ => some (⟨.eval env e,.isnil::k⟩,1)
  | ⟨.eval env (.bin op a b),k⟩ => some (⟨.eval env a,.binLeft op b env::k⟩,1)
  | ⟨.eval env (.ite c yes no),k⟩ => some (⟨.eval env c,.branch yes no env::k⟩,1)
  | ⟨.eval env (.letE e b),k⟩ => some (⟨.eval env e,.bind b env::k⟩,1)
  | ⟨.eval env (.call label es),k⟩ => some (⟨.args env es,.call label::k⟩,1)
  | ⟨.ret v,.pairLeft b env::k⟩ => some (⟨.eval env b,.pairRight v::k⟩,1)
  | ⟨.ret w,.pairRight v::k⟩ => some (⟨.ret (.pair v w),k⟩,1)
  | ⟨.ret (.pair v _),.fst::k⟩ => some (⟨.ret v,k⟩,1)
  | ⟨.ret (.pair _ w),.snd::k⟩ => some (⟨.ret w,k⟩,1)
  | ⟨.ret .nil,.isnil::k⟩ => some (⟨.ret (.nat 1),k⟩,1)
  | ⟨.ret (.nat _),.isnil::k⟩ => some (⟨.ret (.nat 0),k⟩,1)
  | ⟨.ret (.pair _ _),.isnil::k⟩ => some (⟨.ret (.nat 0),k⟩,1)
  | ⟨.ret (.nat x),.binLeft op b env::k⟩ => some (⟨.eval env b,.binRight op x::k⟩,1)
  | ⟨.ret (.nat y),.binRight op x::k⟩ => some (⟨.ret (.nat (evalOp op x y)),k⟩,scalarCost op x y)
  | ⟨.ret (.nat n),.branch yes no env::k⟩ => some (⟨.eval env (if n=0 then no else yes),k⟩,n.size+1)
  | ⟨.ret v,.bind body env::k⟩ => some (⟨.eval (v::env) body,k⟩,1)
  | ⟨.ret v,.argsHead es env::k⟩ => some (⟨.args env es,.argsTail v::k⟩,1)
  | ⟨.args _ [],k⟩ => some (⟨.retArgs [],k⟩,1)
  | ⟨.args env (e::es),k⟩ => some (⟨.eval env e,.argsHead es env::k⟩,1)
  | ⟨.retArgs vs,.argsTail v::k⟩ => some (⟨.retArgs (v::vs),k⟩,1)
  | ⟨.retArgs vs,.call label::k⟩ => (lookup p label).map fun body => (⟨.eval vs body,k⟩,p.length+1)
  | _ => none

inductive Runs (p : Program) : Nat → Config → Config → Prop where
  | refl (cfg : Config) : Runs p 0 cfg cfg
  | next {a b c : Config} {charge rest : Nat}
      (hs : step p a=some (b,charge)) (ht : Runs p rest b c) : Runs p (charge+rest) a c

theorem runs_trans {p : Program} {a b c : Config} {m n : Nat}
    (h : Runs p m a b) (k : Runs p n b c) : Runs p (m+n) a c := by
  induction h with
  | refl => simpa using k
  | next hs ht ih => simpa [Nat.add_assoc] using Runs.next hs (ih k)

theorem runs_one {p : Program} {a b : Config} {t : Nat}
    (h : step p a=some (b,t)) : Runs p t a b := by
  simpa using Runs.next h (Runs.refl b)

theorem step_deterministic {p : Program} {a b c : Config} {t u : Nat}
    (h : step p a=some (b,t)) (k : step p a=some (c,u)) : b=c ∧ t=u := by
  have he := Option.some.inj (h.symm.trans k)
  exact ⟨congrArg Prod.fst he,congrArg Prod.snd he⟩

theorem step_pair_right (p : Program) (v w : Value) (k : List Frame) :
    step p ⟨.ret w,.pairRight v::k⟩=some (⟨.ret (.pair v w),k⟩,1) := by
  cases w <;> rfl

theorem step_pair_left (p : Program) (v : Value) (b : Expr) (env : List Value) (k : List Frame) :
    step p ⟨.ret v,.pairLeft b env::k⟩=some (⟨.eval env b,.pairRight v::k⟩,1) := by
  cases v <;> rfl

theorem step_bind (p : Program) (v : Value) (body : Expr) (env : List Value) (k : List Frame) :
    step p ⟨.ret v,.bind body env::k⟩=some (⟨.eval (v::env) body,k⟩,1) := by
  cases v <;> rfl

theorem step_args_head (p : Program) (v : Value) (es : List Expr) (env : List Value) (k : List Frame) :
    step p ⟨.ret v,.argsHead es env::k⟩=some (⟨.args env es,.argsTail v::k⟩,1) := by
  cases v <;> rfl

theorem halted_return (p : Program) (v : Value) : step p ⟨.ret v,[]⟩=none := by
  cases v <;> rfl

-- A single step allocates at most one continuation frame. Word/reference
-- realization of these finite-arity frames belongs to CommonMemory14.
theorem step_stack {p : Program} {a b : Config} {t : Nat}
    (h : step p a=some (b,t)) : b.stack.length≤a.stack.length+1 := by
  rcases a with ⟨mode,k⟩
  cases mode with
  | eval env e =>
    cases e
    case var i =>
      obtain ⟨v,hv,he⟩ := Option.map_eq_some_iff.mp h
      cases he
      simp
    all_goals simp only [step] at h; cases h; simp
  | args env es => cases es <;> cases h <;> simp
  | retArgs vs =>
    cases k with
    | nil => simp [step] at h
    | cons f k =>
      cases f
      case call label =>
        obtain ⟨body,hb,he⟩ := Option.map_eq_some_iff.mp h
        cases he
        simp only [List.length_cons]
        omega
      all_goals (simp only [step] at h <;> cases h <;> simp only [List.length_cons] <;> omega)
  | ret v =>
    cases k with
    | nil => simp [step] at h
    | cons f k =>
      cases f <;> cases v <;> simp only [step] at h <;> cases h <;>
        simp only [List.length_cons] <;> omega

theorem step_positive {p : Program} {a b : Config} {t : Nat}
    (h : step p a=some (b,t)) : 0<t := by
  rcases a with ⟨mode,k⟩
  cases mode with
  | eval env e =>
    cases e
    case var i =>
      obtain ⟨v,hv,he⟩ := Option.map_eq_some_iff.mp h
      cases he
      omega
    all_goals simp only [step] at h; cases h; omega
  | args env es => cases es <;> cases h <;> omega
  | retArgs vs =>
    cases k with
    | nil => simp [step] at h
    | cons f k =>
      cases f
      case call label =>
        obtain ⟨body,hb,he⟩ := Option.map_eq_some_iff.mp h
        cases he
        omega
      all_goals (simp only [step] at h <;> cases h <;> omega)
  | ret v =>
    cases k with
    | nil => simp [step] at h
    | cons f k =>
      cases f <;> cases v <;> simp only [step] at h <;> cases h <;>
        (try unfold scalarCost) <;> omega

theorem runs_stack_bound {p : Program} {a b : Config} {t : Nat}
    (h : Runs p t a b) : b.stack.length≤a.stack.length+t := by
  induction h with
  | refl => omega
  | next hs ht ih =>
    have hstack := step_stack hs
    have hpos := step_positive hs
    omega

mutual
theorem eval_runs {p : Program} {env : List Value} {e : Expr} {v : Value} {t : Nat}
    (h : Eval p env e v t) (k : List Frame) :
    ∃ charge, Runs p charge ⟨.eval env e,k⟩ ⟨.ret v,k⟩ ∧ charge≤3*t := by
  cases h with
  | @var env i v hv =>
    refine ⟨i+1,runs_one ?_,by omega⟩
    simp [step,hv]
  | lit env n => exact ⟨_,runs_one rfl,by omega⟩
  | nil env => exact ⟨_,runs_one rfl,by omega⟩
  | @pair env a b v w ta tb ha hb =>
    obtain ⟨ca,ra,ba⟩ := eval_runs ha (.pairLeft b env::k)
    obtain ⟨cb,rb,bb⟩ := eval_runs hb (.pairRight v::k)
    have r := Runs.next (a := ⟨.eval env (.pair a b),k⟩) rfl
      (runs_trans ra (Runs.next (step_pair_left p v b env k)
        (runs_trans rb (runs_one (step_pair_right p v w k)))))
    exact ⟨_,r,by omega⟩
  | @fst env e v w t he =>
    obtain ⟨c,r,b⟩ := eval_runs he (.fst::k)
    have r := Runs.next (a := ⟨.eval env (.fst e),k⟩) rfl (runs_trans r (runs_one rfl))
    exact ⟨_,r,by omega⟩
  | @snd env e v w t he =>
    obtain ⟨c,r,b⟩ := eval_runs he (.snd::k)
    have r := Runs.next (a := ⟨.eval env (.snd e),k⟩) rfl (runs_trans r (runs_one rfl))
    exact ⟨_,r,by omega⟩
  | @isnil_nil env e t he =>
    obtain ⟨c,r,b⟩ := eval_runs he (.isnil::k)
    have r := Runs.next (a := ⟨.eval env (.isnil e),k⟩) rfl (runs_trans r (runs_one rfl))
    exact ⟨_,r,by omega⟩
  | @isnil_nat env e n t he =>
    obtain ⟨c,r,b⟩ := eval_runs he (.isnil::k)
    have r := Runs.next (a := ⟨.eval env (.isnil e),k⟩) rfl (runs_trans r (runs_one rfl))
    exact ⟨_,r,by omega⟩
  | @isnil_pair env e v w t he =>
    obtain ⟨c,r,b⟩ := eval_runs he (.isnil::k)
    have r := Runs.next (a := ⟨.eval env (.isnil e),k⟩) rfl (runs_trans r (runs_one rfl))
    exact ⟨_,r,by omega⟩
  | @bin env a b x y ta tb op ha hb =>
    obtain ⟨ca,ra,ba⟩ := eval_runs ha (.binLeft op b env::k)
    obtain ⟨cb,rb,bb⟩ := eval_runs hb (.binRight op x::k)
    have r := Runs.next (a := ⟨.eval env (.bin op a b),k⟩) rfl
      (runs_trans ra (Runs.next rfl (runs_trans rb (runs_one rfl))))
    have hp := scalarCost_pos op x y
    exact ⟨_,r,by omega⟩
  | @ite_zero env c yes no v tc t hc hn =>
    obtain ⟨cc,rc,bc⟩ := eval_runs hc (.branch yes no env::k)
    obtain ⟨cn,rn,bn⟩ := eval_runs hn k
    have r := Runs.next (a := ⟨.eval env (.ite c yes no),k⟩) rfl
      (runs_trans rc (Runs.next rfl rn))
    exact ⟨_,r,by simp only [Nat.size_zero]; omega⟩
  | @ite_pos env c yes no v n tc t hne hc hy =>
    obtain ⟨cc,rc,bc⟩ := eval_runs hc (.branch yes no env::k)
    obtain ⟨cy,ry,byy⟩ := eval_runs hy k
    have hs : step p ⟨.ret (.nat n),.branch yes no env::k⟩=
        some (⟨.eval env yes,k⟩,n.size+1) := by simp [step,hne]
    have r := Runs.next (a := ⟨.eval env (.ite c yes no),k⟩) rfl
      (runs_trans rc (Runs.next hs ry))
    exact ⟨_,r,by omega⟩
  | @letE env e body v w te tb he hb =>
    obtain ⟨ce,re,be⟩ := eval_runs he (.bind body env::k)
    obtain ⟨cb,rb,bb⟩ := eval_runs hb k
    have r := Runs.next (a := ⟨.eval env (.letE e body),k⟩) rfl
      (runs_trans re (Runs.next (step_bind p v body env k) rb))
    exact ⟨_,r,by omega⟩
  | @call env args label es body v ta tb ha code hb =>
    obtain ⟨ca,ra,ba⟩ := evals_runs ha (.call label::k)
    obtain ⟨cb,rb,bb⟩ := eval_runs hb k
    have hs : step p ⟨.retArgs args,.call label::k⟩=
        some (⟨.eval args body,k⟩,p.length+1) := by simp [step,code]
    have r := Runs.next (a := ⟨.eval env (.call label es),k⟩) rfl
      (runs_trans ra (Runs.next hs rb))
    exact ⟨_,r,by omega⟩
termination_by t
decreasing_by all_goals (try unfold scalarCost); all_goals omega

theorem evals_runs {p : Program} {env vs : List Value} {es : List Expr} {t : Nat}
    (h : Evals p env es vs t) (k : List Frame) :
    ∃ charge, Runs p charge ⟨.args env es,k⟩ ⟨.retArgs vs,k⟩ ∧ charge≤3*t := by
  cases h with
  | nil env => exact ⟨_,runs_one rfl,by omega⟩
  | @cons env vs e es v te ts he hs =>
    obtain ⟨ce,re,be⟩ := eval_runs he (.argsHead es env::k)
    obtain ⟨cs,rs,bs⟩ := evals_runs hs (.argsTail v::k)
    have r := Runs.next (a := ⟨.args env (e::es),k⟩) rfl
      (runs_trans re (Runs.next (step_args_head p v es env k) (runs_trans rs (runs_one rfl))))
    exact ⟨_,r,by omega⟩
termination_by t
decreasing_by all_goals omega
end

theorem closed_execution {p : Program} {env : List Value} {e : Expr} {v : Value} {t : Nat}
    (h : Eval p env e v t) :
    ∃ charge, Runs p charge ⟨.eval env e,[]⟩ ⟨.ret v,[]⟩ ∧
      step p ⟨.ret v,[]⟩=none ∧ charge≤3*t := by
  obtain ⟨charge,hr,hb⟩ := eval_runs h []
  exact ⟨charge,hr,halted_return p v,hb⟩

theorem run_prefix_cost {p : Program} {a final : Config} {total : Nat}
    (h : Runs p total a final) (hf : step p final=none) {u : Nat} {middle : Config}
    (hpref : Runs p u a middle) : u≤total := by
  induction h generalizing u middle with
  | refl cfg =>
    cases hpref with
    | refl => omega
    | next hs ht => rw [hf] at hs; contradiction
  | @next a b final charge rest hs ht ih =>
    cases hpref with
    | refl => omega
    | @next _ b' middle charge' rest' hs' ht' =>
      obtain ⟨heq,hcharge⟩ := step_deterministic hs hs'
      cases heq
      cases hcharge
      have hb := ih hf ht'
      omega

theorem closed_execution_space {p : Program} {env : List Value} {e : Expr} {v : Value} {t : Nat}
    (h : Eval p env e v t) :
    ∃ charge, Runs p charge ⟨.eval env e,[]⟩ ⟨.ret v,[]⟩ ∧
      step p ⟨.ret v,[]⟩=none ∧ charge≤3*t ∧
      ∀ {u : Nat} {middle : Config}, Runs p u ⟨.eval env e,[]⟩ middle → middle.stack.length≤3*t := by
  obtain ⟨charge,hr,hf,hb⟩ := closed_execution h
  refine ⟨charge,hr,hf,hb,?_⟩
  intro u middle hpref
  have hu := run_prefix_cost hr hf hpref
  have hs := runs_stack_bound hpref
  simp only [List.length_nil,Nat.zero_add] at hs
  omega

end SmallDiameterColoring.SIM14
