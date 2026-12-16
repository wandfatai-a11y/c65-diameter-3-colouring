import SmallDiameterColoring.HeapCost14

namespace SmallDiameterColoring.SIM14.HeapControl14

open CommonMemory14

-- Code fields are static subexpressions/list tails of the fixed program.
-- Runtime fields below contain ONLY heap references, never semantic Values.
inductive Frame where
  | pairLeft (right : Expr) (env : Nat)
  | pairRight (head : Nat)
  | fst | snd | isnil
  | binLeft (op : BinOp) (right : Expr) (env : Nat)
  | binRight (op : BinOp) (left : Nat)
  | ite (yes no : Expr) (env : Nat)
  | letE (body : Expr) (env : Nat)
  | argsHead (rest : List Expr) (env : Nat)
  | argsTail (head : Nat)
  | call (label : Nat)
  deriving Repr

inductive Mode where
  | eval (env : Nat) (expr : Expr)
  | ret (value : Nat)
  | args (env : Nat) (exprs : List Expr)
  | retArgs (args : Nat)
  deriving Repr

structure Config where
  heap : Heap
  mode : Mode
  stack : List Frame
  deriving Repr

def Frame.width : Frame → Nat
  | .pairLeft _ env | .binLeft _ _ env | .ite _ _ env | .letE _ env | .argsHead _ env => env.size
  | .pairRight p | .binRight _ p | .argsTail p => p.size
  | _ => 0

def Mode.width : Mode → Nat
  | .eval env _ | .args env _ => env.size
  | .ret ptr | .retArgs ptr => ptr.size

def Frame.bits (codeWidth : Nat) : Frame → Nat
  | .pairLeft _ env | .binLeft _ _ env | .letE _ env | .argsHead _ env => codeWidth+env.size+8
  | .ite _ _ env => 2*codeWidth+env.size+8
  | .pairRight p | .binRight _ p | .argsTail p => p.size+8
  | .call _ => codeWidth+8
  | _ => 8

def Mode.bits (codeWidth : Nat) : Mode → Nat
  | .eval env _ | .args env _ => codeWidth+env.size+8
  | .ret ptr | .retArgs ptr => ptr.size+8

def stackBits (codeWidth : Nat) (stack : List Frame) : Nat :=
  (stack.map (Frame.bits codeWidth)).sum+1

-- Deliberately pays copying the entire live stack and both register windows.
-- CodePool14 will justify codeWidth for the fixed readonly code references.
def saveCost (codeWidth : Nat) (before after : Config) : Nat :=
  before.mode.bits codeWidth+after.mode.bits codeWidth+
  stackBits codeWidth before.stack+stackBits codeWidth after.stack+
  indexTariff before.stack.length+indexTariff after.stack.length+1

def rawStep (p : Program) (cfg : Config) : Option (Config × Nat) :=
  let h := cfg.heap
  let k := cfg.stack
  match cfg.mode with
  | .eval env e => match e with
    | .var i => let q := readList h env i; q.1.map (fun ptr => (⟨h,.ret ptr,k⟩,q.2))
    | .lit n => let a := allocate h (.atom n); some (⟨a.memory,.ret a.address,k⟩,a.cost)
    | .nil => some (⟨h,.ret 0,k⟩,1)
    | .pair a b => some (⟨h,.eval env a,.pairLeft b env::k⟩,1)
    | .fst e => some (⟨h,.eval env e,.fst::k⟩,1)
    | .snd e => some (⟨h,.eval env e,.snd::k⟩,1)
    | .isnil e => some (⟨h,.eval env e,.isnil::k⟩,1)
    | .bin op a b => some (⟨h,.eval env a,.binLeft op b env::k⟩,1)
    | .ite c yes no => some (⟨h,.eval env c,.ite yes no env::k⟩,1)
    | .letE e body => some (⟨h,.eval env e,.letE body env::k⟩,1)
    | .call label es => some (⟨h,.args env es,.call label::k⟩,1)
  | .args _ [] => some (⟨h,.retArgs 0,k⟩,1)
  | .args env (e::es) => some (⟨h,.eval env e,.argsHead es env::k⟩,1)
  | .retArgs args => match k with
    | .argsTail head::rest =>
      let a := allocate h (.pair head args)
      some (⟨a.memory,.retArgs a.address,rest⟩,a.cost+1)
    | .call label::rest => (lookup p label).map (fun body => (⟨h,.eval args body,rest⟩,p.length+1))
    | _ => none
  | .ret ptr => match k with
    | [] => none
    | .pairLeft right env::rest => some (⟨h,.eval env right,.pairRight ptr::rest⟩,1)
    | .pairRight head::rest =>
      let a := allocate h (.pair head ptr)
      some (⟨a.memory,.ret a.address,rest⟩,a.cost)
    | .fst::rest => let r := read h ptr
      match r.1 with
      | some (.pair a _) => some (⟨h,.ret a,rest⟩,r.2+1)
      | _ => none
    | .snd::rest => let r := read h ptr
      match r.1 with
      | some (.pair _ b) => some (⟨h,.ret b,rest⟩,r.2+1)
      | _ => none
    | .isnil::rest =>
      if ptr=0 then let a := allocate h (.atom 1); some (⟨a.memory,.ret a.address,rest⟩,a.cost+1)
      else let a := allocate h (.atom 0); some (⟨a.memory,.ret a.address,rest⟩,indexTariff ptr+a.cost+1)
    | .binLeft op right env::rest => some (⟨h,.eval env right,.binRight op ptr::rest⟩,1)
    | .binRight op first::rest =>
      let x := read h first
      let y := read h ptr
      match x.1,y.1 with
      | some (.atom a),some (.atom b) =>
        let result := allocate h (.atom (evalOp op a b))
        some (⟨result.memory,.ret result.address,rest⟩,
          x.2+y.2+scalarCost op a b+result.cost)
      | _,_ => none
    | .ite yes no env::rest =>
      let r := read h ptr
      match r.1 with
      | some (.atom n) =>
        if n=0 then some (⟨h,.eval env no,rest⟩,r.2+1)
        else some (⟨h,.eval env yes,rest⟩,r.2+n.size+1)
      | _ => none
    | .letE body env::rest =>
      let a := allocate h (.pair ptr env)
      some (⟨a.memory,.eval a.address body,rest⟩,a.cost+1)
    | .argsHead es env::rest => some (⟨h,.args env es,.argsTail ptr::rest⟩,1)
    | _ => none

def step (p : Program) (codeWidth : Nat) (cfg : Config) : Option (Config × Nat) :=
  (rawStep p cfg).map (fun (next,cost) => (next,cost+saveCost codeWidth cfg next))

inductive RawRuns (p : Program) : Nat → Config → Config → Prop where
  | refl (a) : RawRuns p 0 a a
  | next {a b final : Config} {c t : Nat} (hs : rawStep p a=some (b,c))
      (tail : RawRuns p t b final) : RawRuns p (c+t) a final

inductive Runs (p : Program) (cw : Nat) : Nat → Config → Config → Prop where
  | refl (a) : Runs p cw 0 a a
  | next {a b final : Config} {c t : Nat} (hs : step p cw a=some (b,c))
      (tail : Runs p cw t b final) : Runs p cw (c+t) a final

theorem raw_trans {p : Program} {a b c : Config} {m n : Nat}
    (hm : RawRuns p m a b) (hn : RawRuns p n b c) : RawRuns p (m+n) a c := by
  induction hm with
  | refl => simpa using hn
  | next hs ht ih => simpa [Nat.add_assoc] using RawRuns.next hs (ih hn)

theorem raw_one {p : Program} {a b : Config} {t : Nat} (hs : rawStep p a=some (b,t)) :
    RawRuns p t a b := by simpa using RawRuns.next hs (RawRuns.refl b)

theorem runs_trans {p : Program} {cw : Nat} {a b c : Config} {m n : Nat}
    (hm : Runs p cw m a b) (hn : Runs p cw n b c) : Runs p cw (m+n) a c := by
  induction hm with
  | refl => simpa using hn
  | next hs ht ih => simpa [Nat.add_assoc] using Runs.next hs (ih hn)

theorem lift_raw {p : Program} {cw t : Nat} {a b : Config} (run : RawRuns p t a b) :
    ∃ cost, Runs p cw cost a b := by
  induction run with
  | refl => exact ⟨0,.refl _⟩
  | @next a b final c t hs ht ih =>
    obtain ⟨ct,rt⟩ := ih
    refine ⟨(c+saveCost cw a b)+ct,.next ?_ rt⟩
    simp [step,hs]

theorem allocate_positive (h : Heap) (c : Cell) : 0<(allocate h c).cost := by
  cases h <;> simp only [allocate] <;> omega

mutual
theorem heap_eval_runs {p : Program} {h h' : Heap} {env out : Nat} {e : Expr} {t : Nat}
    (ev : HeapEval p h env e h' out t) (k : List Frame) :
    ∃ charge, RawRuns p charge ⟨h,.eval env e,k⟩ ⟨h',.ret out,k⟩ ∧ charge≤3*t := by
  cases ev with
  | var run =>
    refine ⟨t,raw_one ?_,by omega⟩
    simp [rawStep,listRead_sound run]
  | lit h env n => exact ⟨_,raw_one rfl,by dsimp only; omega⟩
  | nil h env => exact ⟨_,raw_one rfl,by omega⟩
  | @pair h env a b h₁ h₂ x y ta tb ha hb =>
    have hp := allocate_positive h₂ (.pair x y)
    obtain ⟨ca,ra,ba⟩ := heap_eval_runs ha (.pairLeft b env::k)
    obtain ⟨cb,rb,bb⟩ := heap_eval_runs hb (.pairRight x::k)
    have r := RawRuns.next (a := ⟨h,.eval env (.pair a b),k⟩) rfl
      (raw_trans ra (RawRuns.next (b := ⟨h₁,.eval env b,.pairRight x::k⟩) rfl
        (raw_trans rb (raw_one (rfl : rawStep p ⟨h₂,.ret y,.pairRight x::k⟩=some
          (⟨(allocate h₂ (.pair x y)).memory,.ret (allocate h₂ (.pair x y)).address,k⟩,
            (allocate h₂ (.pair x y)).cost))))))
    try dsimp only at r
    exact ⟨_,r,by omega⟩
  | @fst h env e h' ptr out y t he hh =>
    obtain ⟨c,r,b⟩ := heap_eval_runs he (.fst::k)
    have hs : rawStep p ⟨h',.ret ptr,.fst::k⟩=some (⟨h',.ret out,k⟩,(read h' ptr).2+1) := by
      simp [rawStep,hh]
    have r := RawRuns.next (a := ⟨h,.eval env (.fst e),k⟩) rfl (raw_trans r (raw_one hs))
    try dsimp only at r
    exact ⟨_,r,by omega⟩
  | @snd h env e h' ptr x out t he hh =>
    obtain ⟨c,r,b⟩ := heap_eval_runs he (.snd::k)
    have hs : rawStep p ⟨h',.ret ptr,.snd::k⟩=some (⟨h',.ret out,k⟩,(read h' ptr).2+1) := by
      simp [rawStep,hh]
    have r := RawRuns.next (a := ⟨h,.eval env (.snd e),k⟩) rfl (raw_trans r (raw_one hs))
    try dsimp only at r
    exact ⟨_,r,by omega⟩
  | @isnil_zero h env e h₁ t he =>
    obtain ⟨c,r,b⟩ := heap_eval_runs he (.isnil::k)
    have hs : rawStep p ⟨h₁,.ret 0,.isnil::k⟩=some
        (⟨(allocate h₁ (.atom 1)).memory,.ret (allocate h₁ (.atom 1)).address,k⟩,
          (allocate h₁ (.atom 1)).cost+1) := by simp [rawStep]
    have r := RawRuns.next (a := ⟨h,.eval env (.isnil e),k⟩) rfl (raw_trans r (raw_one hs))
    try dsimp only at r
    exact ⟨_,r,by omega⟩
  | @isnil_pos h env e h₁ ptr t he hn =>
    obtain ⟨c,r,b⟩ := heap_eval_runs he (.isnil::k)
    have hs : rawStep p ⟨h₁,.ret ptr,.isnil::k⟩=some
        (⟨(allocate h₁ (.atom 0)).memory,.ret (allocate h₁ (.atom 0)).address,k⟩,
          indexTariff ptr+(allocate h₁ (.atom 0)).cost+1) := by simp [rawStep,hn]
    have r := RawRuns.next (a := ⟨h,.eval env (.isnil e),k⟩) rfl (raw_trans r (raw_one hs))
    try dsimp only at r
    exact ⟨_,r,by omega⟩
  | @bin h env a b h₁ h₂ x y px py ta tb op ha hb hx hy =>
    have hp := scalarCost_pos op x y
    obtain ⟨ca,ra,ba⟩ := heap_eval_runs ha (.binLeft op b env::k)
    obtain ⟨cb,rb,bb⟩ := heap_eval_runs hb (.binRight op px::k)
    have hs : rawStep p ⟨h₂,.ret py,.binRight op px::k⟩=some
        (⟨(allocate h₂ (.atom (evalOp op x y))).memory,
            .ret (allocate h₂ (.atom (evalOp op x y))).address,k⟩,
          (read h₂ px).2+(read h₂ py).2+scalarCost op x y+(allocate h₂ (.atom (evalOp op x y))).cost) := by
      simp [rawStep,hx,hy]
    have r := RawRuns.next (a := ⟨h,.eval env (.bin op a b),k⟩) rfl
      (raw_trans ra (RawRuns.next (b := ⟨h₁,.eval env b,.binRight op px::k⟩) rfl
        (raw_trans rb (raw_one hs))))
    try dsimp only at r
    exact ⟨_,r,by omega⟩
  | @ite_zero h env c yes no h₁ h₂ pc out tc tn hc hread hn =>
    obtain ⟨cc,rc,bc⟩ := heap_eval_runs hc (.ite yes no env::k)
    obtain ⟨cn,rn,bn⟩ := heap_eval_runs hn k
    have hs : rawStep p ⟨h₁,.ret pc,.ite yes no env::k⟩=some
        (⟨h₁,.eval env no,k⟩,(read h₁ pc).2+1) := by simp [rawStep,hread]
    have r := RawRuns.next (a := ⟨h,.eval env (.ite c yes no),k⟩) rfl
      (raw_trans rc (RawRuns.next hs rn))
    try dsimp only at r
    exact ⟨_,r,by omega⟩
  | @ite_pos h env c yes no h₁ h₂ pc n out tc ty hne hc hread hy =>
    obtain ⟨cc,rc,bc⟩ := heap_eval_runs hc (.ite yes no env::k)
    obtain ⟨cy,ry,by'⟩ := heap_eval_runs hy k
    have hs : rawStep p ⟨h₁,.ret pc,.ite yes no env::k⟩=some
        (⟨h₁,.eval env yes,k⟩,(read h₁ pc).2+n.size+1) := by simp [rawStep,hread,hne]
    have r := RawRuns.next (a := ⟨h,.eval env (.ite c yes no),k⟩) rfl
      (raw_trans rc (RawRuns.next hs ry))
    try dsimp only at r
    exact ⟨_,r,by omega⟩
  | @letE h env e body h₁ h₂ ptr out te tb he hb =>
    obtain ⟨ce,re,be⟩ := heap_eval_runs he (.letE body env::k)
    obtain ⟨cb,rb,bb⟩ := heap_eval_runs hb k
    have hs : rawStep p ⟨h₁,.ret ptr,.letE body env::k⟩=some
        (⟨(allocate h₁ (.pair ptr env)).memory,.eval (allocate h₁ (.pair ptr env)).address body,k⟩,
          (allocate h₁ (.pair ptr env)).cost+1) := rfl
    have r := RawRuns.next (a := ⟨h,.eval env (.letE e body),k⟩) rfl
      (raw_trans re (RawRuns.next hs rb))
    try dsimp only at r
    exact ⟨_,r,by omega⟩
  | @call h env es args h₁ h₂ body label out ta tb ha code hb =>
    obtain ⟨ca,ra,ba⟩ := heap_evals_runs ha (.call label::k)
    obtain ⟨cb,rb,bb⟩ := heap_eval_runs hb k
    have hs : rawStep p ⟨h₁,.retArgs args,.call label::k⟩=some
        (⟨h₁,.eval args body,k⟩,p.length+1) := by simp [rawStep,code]
    have r := RawRuns.next (a := ⟨h,.eval env (.call label es),k⟩) rfl
      (raw_trans ra (RawRuns.next hs rb))
    try dsimp only at r
    exact ⟨_,r,by omega⟩
termination_by t
decreasing_by all_goals (try dsimp only); all_goals omega

theorem heap_evals_runs {p : Program} {h h' : Heap} {env out : Nat} {es : List Expr} {t : Nat}
    (ev : HeapEvals p h env es h' out t) (k : List Frame) :
    ∃ charge, RawRuns p charge ⟨h,.args env es,k⟩ ⟨h',.retArgs out,k⟩ ∧ charge≤3*t := by
  cases ev with
  | nil h env => exact ⟨_,raw_one rfl,by omega⟩
  | @cons h env e es h₁ h₂ x xs te ts he hs =>
    obtain ⟨ce,re,be⟩ := heap_eval_runs he (.argsHead es env::k)
    obtain ⟨cs,rs,bs⟩ := heap_evals_runs hs (.argsTail x::k)
    have last : rawStep p ⟨h₂,.retArgs xs,.argsTail x::k⟩=some
        (⟨(allocate h₂ (.pair x xs)).memory,.retArgs (allocate h₂ (.pair x xs)).address,k⟩,
          (allocate h₂ (.pair x xs)).cost+1) := rfl
    have r := RawRuns.next (a := ⟨h,.args env (e::es),k⟩) rfl
      (raw_trans re (RawRuns.next (b := ⟨h₁,.args env es,.argsTail x::k⟩) rfl
        (raw_trans rs (raw_one last))))
    try dsimp only at r
    exact ⟨_,r,by omega⟩
termination_by t
decreasing_by all_goals (try dsimp only); all_goals omega
end

theorem closed_heap_execution {p : Program} {h h' : Heap} {env out : Nat} {e : Expr} {t cw : Nat}
    (ev : HeapEval p h env e h' out t) :
    ∃ charge, Runs p cw charge ⟨h,.eval env e,[]⟩ ⟨h',.ret out,[]⟩ ∧
      step p cw ⟨h',.ret out,[]⟩=none := by
  obtain ⟨raw,hr,hb⟩ := heap_eval_runs ev []
  obtain ⟨cost,run⟩ := lift_raw (cw := cw) hr
  exact ⟨cost,run,rfl⟩

end SmallDiameterColoring.SIM14.HeapControl14
