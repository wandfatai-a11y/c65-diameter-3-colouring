import Round23Trace
import Round23ArithmeticPointer

namespace SmallDiameterColoring.SIM24
open SIM14 (Eval Evals Program Expr Value listVal BinOp evalOp scalarCost scalarCost_pos lookup)
open SIM14.HeapControl14 CommonMemory14 SIM23
set_option maxHeartbeats 3000000

theorem cell_allocate_lower (h : Heap) (c : Cell) : c.bits ≤ (allocate h c).cost := by
  induction h with
  | nil => simp only [allocate]; omega
  | cons head tail ih =>
    simp only [allocate]
    omega

theorem list_read_lower {h : Heap} {root index out t : Nat}
    (r : ListRead h root index out t) : index+1 ≤ t := by
  induction r <;> omega

/- The case structure follows HeapCost14 and HeapControlMachine14. This
   extension tracks lower charges in their concrete simulations so the proof
   can compare a source Eval witness to any certified, halted RAM run. -/
mutual
theorem eval_heap_lower {p : Program} {env : List Value} {e : Expr} {v : Value} {t : Nat}
    (ev : Eval p env e v t) (h : Heap) (root : Nat) (hr : EnvRoot h env root) :
    ∃ h' out ticks, HeapEval p h root e h' out ticks ∧ Represents h' out v ∧ Growth h h' t ∧
      t≤ticks := by
  cases ev with
  | @var env i v hv =>
    obtain ⟨out,ticks,ht,hout⟩ := envRoot_lookup hr i v hv
    have low := list_read_lower ht
    exact ⟨h,out,ticks,.var ht,hout,(growth_refl h).mono (by omega),by omega⟩
  | lit env n =>
    have low := cell_allocate_lower h (.atom n)
    simp only [Cell.bits] at low
    exact ⟨_,_,_,.lit h root n,allocate_represents_atom h n,
      allocate_growth_atom h n (n.size+1) (by omega) (by omega),by omega⟩
  | nil env => exact ⟨h,0,1,.nil h root,.nil,(growth_refl h).mono (by omega),by omega⟩
  | @pair env a b v w ta tb ha hb =>
    obtain ⟨h₁,x,ca,ra,rpa,ga,ba⟩ := eval_heap_lower ha h root hr
    obtain ⟨h₂,y,cb,rb,rpb,gb,bb⟩ := eval_heap_lower hb h₁ root (hr.extend ga.extends)
    have rpa' := rpa.extend gb.extends
    have low := allocate_positive h₂ (.pair x y)
    exact ⟨_,_,_,.pair ra rb,allocate_represents_pair rpa' rpb,
      (ga.trans gb).trans (allocate_growth_pair _ _ _ rpa'.address_bound rpb.address_bound),by omega⟩
  | @fst env e v w t he =>
    obtain ⟨h₁,out,c,r,rp,g,b⟩ := eval_heap_lower he h root hr
    cases rp with
    | pair hh hl' hr' =>
      exact ⟨_,_,_,.fst r hh,hl',g.mono (by omega),by omega⟩
  | @snd env e v w t he =>
    obtain ⟨h₁,out,c,r,rp,g,b⟩ := eval_heap_lower he h root hr
    cases rp with
    | pair hh hl' hr' =>
      exact ⟨_,_,_,.snd r hh,hr',g.mono (by omega),by omega⟩
  | @isnil_nil env e t he =>
    obtain ⟨h₁,out,c,r,rp,g,b⟩ := eval_heap_lower he h root hr
    have hp := rp.nil_address
    subst out
    exact ⟨_,_,_,.isnil_zero r,allocate_represents_atom _ _,
      g.trans (allocate_growth_atom _ 1 1 (pointer_size_le_self 1) (by omega)),by omega⟩
  | @isnil_nat env e n t he =>
    obtain ⟨h₁,out,c,r,rp,g,b⟩ := eval_heap_lower he h root hr
    exact ⟨_,_,_,.isnil_pos r rp.atom_nonzero,allocate_represents_atom _ _,
      g.trans (allocate_growth_atom _ 0 1 ((pointer_size_le_self 0).trans (by omega)) (by omega)),by omega⟩
  | @isnil_pair env e v w t he =>
    obtain ⟨h₁,out,c,r,rp,g,b⟩ := eval_heap_lower he h root hr
    exact ⟨_,_,_,.isnil_pos r rp.pair_nonzero,allocate_represents_atom _ _,
      g.trans (allocate_growth_atom _ 0 1 ((pointer_size_le_self 0).trans (by omega)) (by omega)),by omega⟩
  | @bin env a b x y ta tb op ha hb =>
    have hsc := scalarCost_pos op x y
    obtain ⟨h₁,px,ca,ra,rpa,ga,ba⟩ := eval_heap_lower ha h root hr
    obtain ⟨h₂,py,cb,rb,rpb,gb,bb⟩ := eval_heap_lower hb h₁ root (hr.extend ga.extends)
    have rpa' := rpa.extend gb.extends
    have hval := scalar_result_size op x y
    cases rpa' with
    | atom hxx => cases rpb with
      | atom hyy =>
        refine ⟨_,_,_,.bin op ra rb hxx hyy,allocate_represents_atom _ _,
          (ga.trans gb).trans (allocate_growth_atom _ _ _ hval (by omega)),?_⟩
        omega
  | @ite_zero env c yes no v tc t hc hn =>
    obtain ⟨h₁,pc,cc,rc,rpc,gc,bc⟩ := eval_heap_lower hc h root hr
    obtain ⟨h₂,out,cn,rn,rpn,gn,bn⟩ := eval_heap_lower hn h₁ root (hr.extend gc.extends)
    cases rpc with
    | atom hh => exact ⟨_,_,_,.ite_zero rc hh rn,rpn,(gc.trans gn).mono (by omega),by omega⟩
  | @ite_pos env c yes no v n tc t hne hc hy =>
    obtain ⟨h₁,pc,cc,rc,rpc,gc,bc⟩ := eval_heap_lower hc h root hr
    obtain ⟨h₂,out,cy,ry,rpy,gy,by'⟩ := eval_heap_lower hy h₁ root (hr.extend gc.extends)
    cases rpc with
    | atom hh => exact ⟨_,_,_,.ite_pos hne rc hh ry,rpy,(gc.trans gy).mono (by omega),by omega⟩
  | @letE env e body v w te tb he hb =>
    obtain ⟨h₁,ptr,ce,re,rpe,ge,be⟩ := eval_heap_lower he h root hr
    have henv := hr.extend ge.extends
    have hp := allocate_represents_pair rpe henv
    have gp := allocate_growth_pair h₁ ptr root rpe.address_bound henv.address_bound
    have henv' : EnvRoot (allocate h₁ (.pair ptr root)).memory (v::env)
        (allocate h₁ (.pair ptr root)).address := hp
    obtain ⟨h₂,out,cb,rb,rpb,gb,bb⟩ := eval_heap_lower hb _ _ henv'
    exact ⟨_,_,_,.letE re rb,rpb,((ge.trans gp).trans gb).mono (by omega),by omega⟩
  | @call env args label es body v ta tb ha code hb =>
    obtain ⟨h₁,argptr,ca,ra,rpa,ga,ba⟩ := evals_heap_lower ha h root hr
    obtain ⟨h₂,out,cb,rb,rpb,gb,bb⟩ := eval_heap_lower hb h₁ argptr rpa
    exact ⟨_,_,_,.call ra code rb,rpb,(ga.trans gb).mono (by omega),by omega⟩
termination_by t
decreasing_by all_goals (try unfold scalarCost); all_goals omega

theorem evals_heap_lower {p : Program} {env vs : List Value} {es : List Expr} {t : Nat}
    (ev : Evals p env es vs t) (h : Heap) (root : Nat) (hr : EnvRoot h env root) :
    ∃ h' out ticks, HeapEvals p h root es h' out ticks ∧ Represents h' out (listVal vs) ∧ Growth h h' t ∧
      t≤ticks := by
  cases ev with
  | nil env => exact ⟨h,0,1,.nil h root,.nil,(growth_refl h).mono (by omega),by omega⟩
  | @cons env vs e es v te ts he hs =>
    obtain ⟨h₁,x,ce,re,rpe,ge,be⟩ := eval_heap_lower he h root hr
    obtain ⟨h₂,xs,cs,rs,rps,gs,bs⟩ := evals_heap_lower hs h₁ root (hr.extend ge.extends)
    have rpe' := rpe.extend gs.extends
    have low := allocate_positive h₂ (.pair x xs)
    exact ⟨_,_,_,.cons re rs,allocate_represents_pair rpe' rps,
      (ge.trans gs).trans (allocate_growth_pair _ _ _ rpe'.address_bound rps.address_bound),by omega⟩
termination_by t
decreasing_by all_goals omega
end

mutual
theorem heap_eval_runs_lower {p : Program} {h h' : Heap} {env out : Nat} {e : Expr} {t : Nat}
    (ev : HeapEval p h env e h' out t) (k : List Frame) :
    ∃ charge, RawRuns p charge ⟨h,.eval env e,k⟩ ⟨h',.ret out,k⟩ ∧ t≤charge := by
  cases ev with
  | var run =>
    refine ⟨t,raw_one ?_,by omega⟩
    simp [rawStep,listRead_sound run]
  | lit h env n => exact ⟨_,raw_one rfl,by dsimp only; omega⟩
  | nil h env => exact ⟨_,raw_one rfl,by omega⟩
  | @pair h env a b h₁ h₂ x y ta tb ha hb =>
    have hp := allocate_positive h₂ (.pair x y)
    obtain ⟨ca,ra,ba⟩ := heap_eval_runs_lower ha (.pairLeft b env::k)
    obtain ⟨cb,rb,bb⟩ := heap_eval_runs_lower hb (.pairRight x::k)
    have r := RawRuns.next (a := ⟨h,.eval env (.pair a b),k⟩) rfl
      (raw_trans ra (RawRuns.next (b := ⟨h₁,.eval env b,.pairRight x::k⟩) rfl
        (raw_trans rb (raw_one (rfl : rawStep p ⟨h₂,.ret y,.pairRight x::k⟩=some
          (⟨(allocate h₂ (.pair x y)).memory,.ret (allocate h₂ (.pair x y)).address,k⟩,
            (allocate h₂ (.pair x y)).cost))))))
    try dsimp only at r
    exact ⟨_,r,by omega⟩
  | @fst h env e h' ptr out y t he hh =>
    obtain ⟨c,r,b⟩ := heap_eval_runs_lower he (.fst::k)
    have hs : rawStep p ⟨h',.ret ptr,.fst::k⟩=some (⟨h',.ret out,k⟩,(read h' ptr).2+1) := by
      simp [rawStep,hh]
    have r := RawRuns.next (a := ⟨h,.eval env (.fst e),k⟩) rfl (raw_trans r (raw_one hs))
    try dsimp only at r
    exact ⟨_,r,by omega⟩
  | @snd h env e h' ptr x out t he hh =>
    obtain ⟨c,r,b⟩ := heap_eval_runs_lower he (.snd::k)
    have hs : rawStep p ⟨h',.ret ptr,.snd::k⟩=some (⟨h',.ret out,k⟩,(read h' ptr).2+1) := by
      simp [rawStep,hh]
    have r := RawRuns.next (a := ⟨h,.eval env (.snd e),k⟩) rfl (raw_trans r (raw_one hs))
    try dsimp only at r
    exact ⟨_,r,by omega⟩
  | @isnil_zero h env e h₁ t he =>
    obtain ⟨c,r,b⟩ := heap_eval_runs_lower he (.isnil::k)
    have hs : rawStep p ⟨h₁,.ret 0,.isnil::k⟩=some
        (⟨(allocate h₁ (.atom 1)).memory,.ret (allocate h₁ (.atom 1)).address,k⟩,
          (allocate h₁ (.atom 1)).cost+1) := by simp [rawStep]
    have r := RawRuns.next (a := ⟨h,.eval env (.isnil e),k⟩) rfl (raw_trans r (raw_one hs))
    try dsimp only at r
    exact ⟨_,r,by omega⟩
  | @isnil_pos h env e h₁ ptr t he hn =>
    obtain ⟨c,r,b⟩ := heap_eval_runs_lower he (.isnil::k)
    have hs : rawStep p ⟨h₁,.ret ptr,.isnil::k⟩=some
        (⟨(allocate h₁ (.atom 0)).memory,.ret (allocate h₁ (.atom 0)).address,k⟩,
          indexTariff ptr+(allocate h₁ (.atom 0)).cost+1) := by simp [rawStep,hn]
    have r := RawRuns.next (a := ⟨h,.eval env (.isnil e),k⟩) rfl (raw_trans r (raw_one hs))
    try dsimp only at r
    exact ⟨_,r,by omega⟩
  | @bin h env a b h₁ h₂ x y px py ta tb op ha hb hx hy =>
    have hp := scalarCost_pos op x y
    obtain ⟨ca,ra,ba⟩ := heap_eval_runs_lower ha (.binLeft op b env::k)
    obtain ⟨cb,rb,bb⟩ := heap_eval_runs_lower hb (.binRight op px::k)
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
    obtain ⟨cc,rc,bc⟩ := heap_eval_runs_lower hc (.ite yes no env::k)
    obtain ⟨cn,rn,bn⟩ := heap_eval_runs_lower hn k
    have hs : rawStep p ⟨h₁,.ret pc,.ite yes no env::k⟩=some
        (⟨h₁,.eval env no,k⟩,(read h₁ pc).2+1) := by simp [rawStep,hread]
    have r := RawRuns.next (a := ⟨h,.eval env (.ite c yes no),k⟩) rfl
      (raw_trans rc (RawRuns.next hs rn))
    try dsimp only at r
    exact ⟨_,r,by omega⟩
  | @ite_pos h env c yes no h₁ h₂ pc n out tc ty hne hc hread hy =>
    obtain ⟨cc,rc,bc⟩ := heap_eval_runs_lower hc (.ite yes no env::k)
    obtain ⟨cy,ry,by'⟩ := heap_eval_runs_lower hy k
    have hs : rawStep p ⟨h₁,.ret pc,.ite yes no env::k⟩=some
        (⟨h₁,.eval env yes,k⟩,(read h₁ pc).2+n.size+1) := by simp [rawStep,hread,hne]
    have r := RawRuns.next (a := ⟨h,.eval env (.ite c yes no),k⟩) rfl
      (raw_trans rc (RawRuns.next hs ry))
    try dsimp only at r
    exact ⟨_,r,by omega⟩
  | @letE h env e body h₁ h₂ ptr out te tb he hb =>
    obtain ⟨ce,re,be⟩ := heap_eval_runs_lower he (.letE body env::k)
    obtain ⟨cb,rb,bb⟩ := heap_eval_runs_lower hb k
    have hs : rawStep p ⟨h₁,.ret ptr,.letE body env::k⟩=some
        (⟨(allocate h₁ (.pair ptr env)).memory,.eval (allocate h₁ (.pair ptr env)).address body,k⟩,
          (allocate h₁ (.pair ptr env)).cost+1) := rfl
    have r := RawRuns.next (a := ⟨h,.eval env (.letE e body),k⟩) rfl
      (raw_trans re (RawRuns.next hs rb))
    try dsimp only at r
    exact ⟨_,r,by omega⟩
  | @call h env es args h₁ h₂ body label out ta tb ha code hb =>
    obtain ⟨ca,ra,ba⟩ := heap_evals_runs_lower ha (.call label::k)
    obtain ⟨cb,rb,bb⟩ := heap_eval_runs_lower hb k
    have hs : rawStep p ⟨h₁,.retArgs args,.call label::k⟩=some
        (⟨h₁,.eval args body,k⟩,p.length+1) := by simp [rawStep,code]
    have r := RawRuns.next (a := ⟨h,.eval env (.call label es),k⟩) rfl
      (raw_trans ra (RawRuns.next hs rb))
    try dsimp only at r
    exact ⟨_,r,by omega⟩
termination_by t
decreasing_by all_goals (try dsimp only); all_goals omega

theorem heap_evals_runs_lower {p : Program} {h h' : Heap} {env out : Nat} {es : List Expr} {t : Nat}
    (ev : HeapEvals p h env es h' out t) (k : List Frame) :
    ∃ charge, RawRuns p charge ⟨h,.args env es,k⟩ ⟨h',.retArgs out,k⟩ ∧ t≤charge := by
  cases ev with
  | nil h env => exact ⟨_,raw_one rfl,by omega⟩
  | @cons h env e es h₁ h₂ x xs te ts he hs =>
    obtain ⟨ce,re,be⟩ := heap_eval_runs_lower he (.argsHead es env::k)
    obtain ⟨cs,rs,bs⟩ := heap_evals_runs_lower hs (.argsTail x::k)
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

theorem lift_raw_lower {p : Program} {cw t : Nat} {a b : Config}
    (run : RawRuns p t a b) : ∃ charge, Runs p cw charge a b ∧ t ≤ charge := by
  induction run with
  | refl => exact ⟨0,.refl _,le_rfl⟩
  | @next a b final c t hs ht ih =>
    obtain ⟨rest,hr,bound⟩ := ih
    refine ⟨(c+saveCost cw a b)+rest,.next ?_ hr,by omega⟩
    simp [step,hs]

theorem halted_ram_charge_unique {p : Program} {cw u v : Nat} {start a b : Config}
    (h : Runs p cw u start a) (k : Runs p cw v start b)
    (haltA : step p cw a = none) (haltB : step p cw b = none) :
    a = b ∧ u = v := by
  induction h generalizing b v with
  | refl =>
    cases k with
    | refl => exact ⟨rfl,rfl⟩
    | next ks _ => rw [haltA] at ks; contradiction
  | next hs _ ih =>
    cases k with
    | refl => rw [haltB] at hs; contradiction
    | next ks kr =>
      obtain ⟨states,fees⟩ := Prod.mk.inj (Option.some.inj (hs.symm.trans ks))
      cases states
      cases fees
      obtain ⟨closed,paid⟩ := ih kr haltA haltB
      exact ⟨closed,by rw [paid]⟩

theorem eval_le_certified_charge {p : Program} {env : List Value} {entry : Expr} {out : Value}
    {t q cw root addr : Nat} {h final : Heap} (ev : Eval p env entry out t)
    (hr : EnvRoot h env root)
    (run : Runs p cw q ⟨h,.eval root entry,[]⟩ ⟨final,.ret addr,[]⟩) : t ≤ q := by
  obtain ⟨heap,address,_,built,_,_,cost⟩ := eval_heap_lower ev h root hr
  obtain ⟨_,raw,rawCost⟩ := heap_eval_runs_lower built []
  obtain ⟨_,priced,pricedCost⟩ := lift_raw_lower (cw := cw) raw
  have eq := (halted_ram_charge_unique priced run rfl rfl).2
  omega

open SIM14.Propagation SIM16.BinaryInput SIM16.Expansion in
theorem bit_pointer_of_certified_charge {p : Program} {env : List Value} {entry : Expr}
    {out : Value} {t q T cw root addr : Nat} {h final : Heap} (free : ScalarLabelsFree p)
    (ev : Eval p env entry out t) (hr : EnvRoot h env root)
    (run : Runs p cw q ⟨h,.eval root entry,[]⟩ ⟨final,.ret addr,[]⟩) (hq : q ≤ T) :
    PaidBitPointerRun p env entry out T :=
  bounded_bit_pointer_execution (arithmetic_expand_bounded free
    ⟨t,ev,(eval_le_certified_charge ev hr run).trans hq⟩)

#print axioms halted_ram_charge_unique
#print axioms eval_le_certified_charge
#print axioms bit_pointer_of_certified_charge

end SmallDiameterColoring.SIM24
