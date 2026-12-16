import SmallDiameterColoring.HeapEval14

namespace SmallDiameterColoring.CommonMemory14

open SIM14

set_option maxHeartbeats 1200000

theorem overhead_ge (B : Nat) :
    4*accessBudget B+indexTariff B+2≤overhead B := by unfold overhead; omega

theorem local_cost_absorb (W a l : Nat) (ha : a+1≤W) (hl : 1≤l) : a+l≤W*l := by
  have hm := Nat.mul_le_mul_left a hl
  have hw := Nat.mul_le_mul_right l ha
  nlinarith

theorem alloc_atom_budget {B h n} (hw : WidthFits B h) (hl : h.length+1≤B) (hn : n.size≤B) :
    (allocate h (.atom n)).cost≤accessBudget B :=
  allocate_cost_uniform B h (.atom n) hw hl (by simp only [Cell.bits]; omega)

theorem alloc_pair_budget {B h x y} (hw : WidthFits B h) (hl : h.length+1≤B)
    (hx : x≤h.length) (hy : y≤h.length) :
    (allocate h (.pair x y)).cost≤accessBudget B := by
  apply allocate_cost_uniform B h (.pair x y) hw hl
  have hsx := pointer_size_le_self x
  have hsy := pointer_size_le_self y
  simp only [Cell.bits]
  omega

mutual
theorem eval_heap_bounded {p : Program} {env : List Value} {e : Expr} {v : Value} {t : Nat}
    (ev : Eval p env e v t) (h : Heap) (root : Nat) (hr : EnvRoot h env root)
    (B : Nat) (hw : WidthFits B h) (room : h.length+t≤B) :
    ∃ h' out ticks, HeapEval p h root e h' out ticks ∧ Represents h' out v ∧ Growth h h' t ∧
      ticks≤overhead B*t := by
  have hO := overhead_ge B
  cases ev with
  | @var env i v hv =>
    obtain ⟨out,ticks,ht,hout⟩ := envRoot_lookup hr i v hv
    have hc := listRead_cost ht hw (by omega) (by omega)
    have hm := Nat.mul_le_mul_left (i+1)
      (show accessBudget B+indexTariff B+2≤overhead B by omega)
    exact ⟨h,out,ticks,.var ht,hout,(growth_refl h).mono (by omega),by nlinarith⟩
  | lit env n =>
    have hc := alloc_atom_budget hw (show h.length+1≤B by omega) (show n.size≤B by omega)
    have hm := Nat.mul_le_mul_left (overhead B) (show 1≤n.size+1 by omega)
    exact ⟨_,_,_,.lit h root n,allocate_represents_atom h n,
      allocate_growth_atom h n (n.size+1) (by omega) (by omega),by nlinarith⟩
  | nil env => exact ⟨h,0,1,.nil h root,.nil,(growth_refl h).mono (by omega),by nlinarith⟩
  | @pair env a b v w ta tb ha hb =>
    have rooma : h.length+ta≤B := by omega
    obtain ⟨h₁,x,ca,ra,rpa,ga,ba⟩ := eval_heap_bounded ha h root hr B hw rooma
    have hl₁ := ga.length_bound
    have wf₁ := ga.widthFits hw rooma
    have roomb : h₁.length+tb≤B := by omega
    obtain ⟨h₂,y,cb,rb,rpb,gb,bb⟩ := eval_heap_bounded hb h₁ root (hr.extend ga.extends) B wf₁ roomb
    have hl₂ := gb.length_bound
    have wf₂ := gb.widthFits wf₁ roomb
    have rpa' := rpa.extend gb.extends
    have hc := alloc_pair_budget wf₂ (show h₂.length+1≤B by omega) rpa'.address_bound rpb.address_bound
    exact ⟨_,_,_,.pair ra rb,allocate_represents_pair rpa' rpb,
      (ga.trans gb).trans (allocate_growth_pair _ _ _ rpa'.address_bound rpb.address_bound),by nlinarith⟩
  | @fst env e v w t he =>
    have room' : h.length+t≤B := by omega
    obtain ⟨h₁,out,c,r,rp,g,b⟩ := eval_heap_bounded he h root hr B hw room'
    have hl := g.length_bound
    have wf := g.widthFits hw room'
    have hp := rp.address_bound
    cases rp with
    | pair hh hl' hr' =>
      have hc := read_cost_uniform B h₁ out wf (by omega) hp
      exact ⟨_,_,_,.fst r hh,hl',g.mono (by omega),by nlinarith⟩
  | @snd env e v w t he =>
    have room' : h.length+t≤B := by omega
    obtain ⟨h₁,out,c,r,rp,g,b⟩ := eval_heap_bounded he h root hr B hw room'
    have hl := g.length_bound
    have wf := g.widthFits hw room'
    have hp := rp.address_bound
    cases rp with
    | pair hh hl' hr' =>
      have hc := read_cost_uniform B h₁ out wf (by omega) hp
      exact ⟨_,_,_,.snd r hh,hr',g.mono (by omega),by nlinarith⟩
  | @isnil_nil env e t he =>
    have room' : h.length+t≤B := by omega
    obtain ⟨h₁,out,c,r,rp,g,b⟩ := eval_heap_bounded he h root hr B hw room'
    have hl := g.length_bound
    have wf := g.widthFits hw room'
    have hp := rp.nil_address
    subst out
    have hc := alloc_atom_budget wf (show h₁.length+1≤B by omega)
      (show Nat.size 1≤B from (pointer_size_le_self 1).trans (by omega))
    exact ⟨_,_,_,.isnil_zero r,allocate_represents_atom _ _,
      g.trans (allocate_growth_atom _ 1 1 (pointer_size_le_self 1) (by omega)),by nlinarith⟩
  | @isnil_nat env e n t he =>
    have room' : h.length+t≤B := by omega
    obtain ⟨h₁,out,c,r,rp,g,b⟩ := eval_heap_bounded he h root hr B hw room'
    have hl := g.length_bound
    have wf := g.widthFits hw room'
    have hp := rp.address_bound
    have hi := indexTariff_mono (show out≤B by omega)
    have hc := alloc_atom_budget wf (show h₁.length+1≤B by omega)
      (show Nat.size 0≤B from (pointer_size_le_self 0).trans (by omega))
    exact ⟨_,_,_,.isnil_pos r rp.atom_nonzero,allocate_represents_atom _ _,
      g.trans (allocate_growth_atom _ 0 1 ((pointer_size_le_self 0).trans (by omega)) (by omega)),by nlinarith⟩
  | @isnil_pair env e v w t he =>
    have room' : h.length+t≤B := by omega
    obtain ⟨h₁,out,c,r,rp,g,b⟩ := eval_heap_bounded he h root hr B hw room'
    have hl := g.length_bound
    have wf := g.widthFits hw room'
    have hp := rp.address_bound
    have hi := indexTariff_mono (show out≤B by omega)
    have hc := alloc_atom_budget wf (show h₁.length+1≤B by omega)
      (show Nat.size 0≤B from (pointer_size_le_self 0).trans (by omega))
    exact ⟨_,_,_,.isnil_pos r rp.pair_nonzero,allocate_represents_atom _ _,
      g.trans (allocate_growth_atom _ 0 1 ((pointer_size_le_self 0).trans (by omega)) (by omega)),by nlinarith⟩
  | @bin env a b x y ta tb op ha hb =>
    have hsc := scalarCost_pos op x y
    have rooma : h.length+ta≤B := by omega
    obtain ⟨h₁,px,ca,ra,rpa,ga,ba⟩ := eval_heap_bounded ha h root hr B hw rooma
    have hl₁ := ga.length_bound
    have wf₁ := ga.widthFits hw rooma
    have roomb : h₁.length+tb≤B := by omega
    obtain ⟨h₂,py,cb,rb,rpb,gb,bb⟩ := eval_heap_bounded hb h₁ root (hr.extend ga.extends) B wf₁ roomb
    have hl₂ := gb.length_bound
    have wf₂ := gb.widthFits wf₁ roomb
    have rpa' := rpa.extend gb.extends
    have hcx := read_cost_uniform B h₂ px wf₂ (by omega) rpa'.address_bound
    have hcy := read_cost_uniform B h₂ py wf₂ (by omega) rpb.address_bound
    have hval := scalar_result_size op x y
    have hc := alloc_atom_budget wf₂ (show h₂.length+1≤B by omega) (show (evalOp op x y).size≤B by omega)
    have habs := local_cost_absorb (overhead B) (3*accessBudget B) (scalarCost op x y)
      (by omega) (by omega)
    cases rpa' with
    | atom hxx => cases rpb with
      | atom hyy =>
        refine ⟨_,_,_,.bin op ra rb hxx hyy,allocate_represents_atom _ _,
          (ga.trans gb).trans (allocate_growth_atom _ _ _ hval (by omega)),?_⟩
        nlinarith
  | @ite_zero env c yes no v tc t hc hn =>
    have roomc : h.length+tc≤B := by omega
    obtain ⟨h₁,pc,cc,rc,rpc,gc,bc⟩ := eval_heap_bounded hc h root hr B hw roomc
    have hl₁ := gc.length_bound
    have wf₁ := gc.widthFits hw roomc
    have roomn : h₁.length+t≤B := by omega
    obtain ⟨h₂,out,cn,rn,rpn,gn,bn⟩ := eval_heap_bounded hn h₁ root (hr.extend gc.extends) B wf₁ roomn
    have hread := read_cost_uniform B h₁ pc wf₁ (by omega) rpc.address_bound
    cases rpc with
    | atom hh => exact ⟨_,_,_,.ite_zero rc hh rn,rpn,(gc.trans gn).mono (by omega),by nlinarith⟩
  | @ite_pos env c yes no v n tc t hne hc hy =>
    have roomc : h.length+tc≤B := by omega
    obtain ⟨h₁,pc,cc,rc,rpc,gc,bc⟩ := eval_heap_bounded hc h root hr B hw roomc
    have hl₁ := gc.length_bound
    have wf₁ := gc.widthFits hw roomc
    have roomy : h₁.length+t≤B := by omega
    obtain ⟨h₂,out,cy,ry,rpy,gy,by'⟩ := eval_heap_bounded hy h₁ root (hr.extend gc.extends) B wf₁ roomy
    have hread := read_cost_uniform B h₁ pc wf₁ (by omega) rpc.address_bound
    have habs := local_cost_absorb (overhead B) (accessBudget B) (n.size+1) (by omega) (by omega)
    cases rpc with
    | atom hh => exact ⟨_,_,_,.ite_pos hne rc hh ry,rpy,(gc.trans gy).mono (by omega),by nlinarith⟩
  | @letE env e body v w te tb he hb =>
    have roome : h.length+te≤B := by omega
    obtain ⟨h₁,ptr,ce,re,rpe,ge,be⟩ := eval_heap_bounded he h root hr B hw roome
    have hl₁ := ge.length_bound
    have wf₁ := ge.widthFits hw roome
    have henv := hr.extend ge.extends
    have hp := allocate_represents_pair rpe henv
    have gp := allocate_growth_pair h₁ ptr root rpe.address_bound henv.address_bound
    have hlenp := gp.length_bound
    have wfp := gp.widthFits wf₁ (show h₁.length+1≤B by omega)
    have henv' : EnvRoot (allocate h₁ (.pair ptr root)).memory (v::env)
        (allocate h₁ (.pair ptr root)).address := hp
    have roomb : (allocate h₁ (.pair ptr root)).memory.length+tb≤B := by omega
    obtain ⟨h₂,out,cb,rb,rpb,gb,bb⟩ := eval_heap_bounded hb _ _ henv' B wfp roomb
    have halloc := alloc_pair_budget wf₁ (show h₁.length+1≤B by omega) rpe.address_bound henv.address_bound
    exact ⟨_,_,_,.letE re rb,rpb,((ge.trans gp).trans gb).mono (by omega),by nlinarith⟩
  | @call env args label es body v ta tb ha code hb =>
    have rooma : h.length+ta≤B := by omega
    obtain ⟨h₁,argptr,ca,ra,rpa,ga,ba⟩ := evals_heap_bounded ha h root hr B hw rooma
    have hl₁ := ga.length_bound
    have wf₁ := ga.widthFits hw rooma
    have roomb : h₁.length+tb≤B := by omega
    obtain ⟨h₂,out,cb,rb,rpb,gb,bb⟩ := eval_heap_bounded hb h₁ argptr rpa B wf₁ roomb
    have habs := local_cost_absorb (overhead B) 0 (p.length+1) (by omega) (by omega)
    exact ⟨_,_,_,.call ra code rb,rpb,(ga.trans gb).mono (by omega),by nlinarith⟩
termination_by t
decreasing_by all_goals (try unfold scalarCost); all_goals omega

theorem evals_heap_bounded {p : Program} {env vs : List Value} {es : List Expr} {t : Nat}
    (ev : Evals p env es vs t) (h : Heap) (root : Nat) (hr : EnvRoot h env root)
    (B : Nat) (hw : WidthFits B h) (room : h.length+t≤B) :
    ∃ h' out ticks, HeapEvals p h root es h' out ticks ∧ Represents h' out (listVal vs) ∧ Growth h h' t ∧
      ticks≤overhead B*t := by
  have hO := overhead_ge B
  cases ev with
  | nil env => exact ⟨h,0,1,.nil h root,.nil,(growth_refl h).mono (by omega),by nlinarith⟩
  | @cons env vs e es v te ts he hs =>
    have roome : h.length+te≤B := by omega
    obtain ⟨h₁,x,ce,re,rpe,ge,be⟩ := eval_heap_bounded he h root hr B hw roome
    have hl₁ := ge.length_bound
    have wf₁ := ge.widthFits hw roome
    have rooms : h₁.length+ts≤B := by omega
    obtain ⟨h₂,xs,cs,rs,rps,gs,bs⟩ := evals_heap_bounded hs h₁ root (hr.extend ge.extends) B wf₁ rooms
    have hl₂ := gs.length_bound
    have wf₂ := gs.widthFits wf₁ rooms
    have rpe' := rpe.extend gs.extends
    have halloc := alloc_pair_budget wf₂ (show h₂.length+1≤B by omega) rpe'.address_bound rps.address_bound
    exact ⟨_,_,_,.cons re rs,allocate_represents_pair rpe' rps,
      (ge.trans gs).trans (allocate_growth_pair _ _ _ rpe'.address_bound rps.address_bound),by nlinarith⟩
termination_by t
decreasing_by all_goals omega
end

theorem WidthFits.mono {B C : Nat} {h : Heap} (hw : WidthFits B h) (hBC : B≤C) :
    WidthFits C h := by
  intro c hc
  have hh := hw c hc
  cases c <;> simp only at hh ⊢
  · omega
  · exact ⟨hh.1.trans hBC,hh.2.trans hBC⟩

theorem overhead_polynomial (B : Nat) : overhead B≤1024*(B+3)^5 := by
  let K := B+3
  have hK : 1≤K := by dsimp [K]; omega
  have hs := pointer_size_le_self B
  have hI : indexTariff B≤16*K^3 := by
    unfold indexTariff
    exact Nat.mul_le_mul_left 16 (Nat.pow_le_pow_left (show B.size+2≤K by dsimp [K]; omega) _)
  have h₁ := Nat.mul_le_mul (show B+1≤K by dsimp [K]; omega)
    (show 2*B+3≤2*K by dsimp [K]; omega)
  have h₂ := Nat.mul_le_mul (show B+1≤K by dsimp [K]; omega)
    (show indexTariff B+5≤16*K^3+5 by omega)
  have hA : accessBudget B≤K*(2*K)+K*(16*K^3+5)+2*K := by
    unfold accessBudget
    have hb : 2*B+5≤2*K := by dsimp [K]; omega
    omega
  have hO : overhead B≤64*K^4+16*K^3+8*K^2+30*K+12 := by
    calc
      overhead B≤4*(K*(2*K)+K*(16*K^3+5)+2*K)+16*K^3+2*K+12 := by
        unfold overhead
        have hb : 2*B≤2*K := by dsimp [K]; omega
        omega
      _ =64*K^4+16*K^3+8*K^2+30*K+12 := by ring
  have h₄ := pow_le_pow_right₀ hK (by decide : 4≤5)
  have h₃ := pow_le_pow_right₀ hK (by decide : 3≤5)
  have h₂' := pow_le_pow_right₀ hK (by decide : 2≤5)
  have h₁' : K≤K^5 := by simpa using (pow_le_pow_right₀ hK (by decide : 1≤5))
  have h₀ : 1≤K^5 := one_le_pow₀ hK
  change overhead B≤1024*K^5
  nlinarith

-- No externally supplied width/capacity hypothesis remains: B is derived
-- from the represented input heap and the bit-cost Eval trace itself.
theorem eval_heap_polynomial {p : Program} {env : List Value} {e : Expr} {v : Value} {t : Nat}
    (ev : Eval p env e v t) (h : Heap) (root : Nat) (hr : EnvRoot h env root) :
    ∃ h' out ticks, HeapEval p h root e h' out ticks ∧ Represents h' out v ∧
      (∀ q w, Represents h q w → Represents h' q w) ∧ h'.length≤h.length+t ∧
      out.size≤(h.length+t).size ∧
      bits h'≤(bits h+t)*(2*(bits h+t)+3)+1 ∧
      ticks≤1024*(bits h+t+3)^6 := by
  let B := bits h+t
  have hn := length_le_bits h
  have hw : WidthFits B h := (widthFits_of_bits h).mono (by dsimp [B]; omega)
  have room : h.length+t≤B := by dsimp [B]; omega
  obtain ⟨h',out,ticks,run,hout,hg,hcost⟩ := eval_heap_bounded ev h root hr B hw room
  have hl := hg.length_bound
  have hf := hg.widthFits hw room
  have hlenB : h'.length≤B := by omega
  have hb := bits_le_of_width h' (2*B+3) (fun c hc => hf.cell_bound c hc)
  have hm := Nat.mul_le_mul_right (2*B+3) hlenB
  have haddr := Nat.size_le_size (hout.address_bound.trans hl)
  have ho := Nat.mul_le_mul_right t (overhead_polynomial B)
  have ht : t≤B+3 := by dsimp [B]; omega
  have hp := Nat.mul_le_mul_left (1024*(B+3)^5) ht
  have heq : 1024*(B+3)^5*(B+3)=1024*(B+3)^6 := by ring
  rw [heq] at hp
  refine ⟨h',out,ticks,run,hout,fun q w hq => hq.extend hg.extends,hl,haddr,?_,?_⟩
  · dsimp only [B] at hb hm
    omega
  · exact hcost.trans (ho.trans hp)

theorem evals_heap_polynomial {p : Program} {env vs : List Value} {es : List Expr} {t : Nat}
    (ev : Evals p env es vs t) (h : Heap) (root : Nat) (hr : EnvRoot h env root) :
    ∃ h' out ticks, HeapEvals p h root es h' out ticks ∧ Represents h' out (listVal vs) ∧
      (∀ q w, Represents h q w → Represents h' q w) ∧ h'.length≤h.length+t ∧
      ticks≤1024*(bits h+t+3)^6 := by
  let B := bits h+t
  have hn := length_le_bits h
  have hw : WidthFits B h := (widthFits_of_bits h).mono (by dsimp [B]; omega)
  have room : h.length+t≤B := by dsimp [B]; omega
  obtain ⟨h',out,ticks,run,hout,hg,hcost⟩ := evals_heap_bounded ev h root hr B hw room
  have ho := Nat.mul_le_mul_right t (overhead_polynomial B)
  have ht : t≤B+3 := by dsimp [B]; omega
  have hp := Nat.mul_le_mul_left (1024*(B+3)^5) ht
  have heq : 1024*(B+3)^5*(B+3)=1024*(B+3)^6 := by ring
  rw [heq] at hp
  exact ⟨h',out,ticks,run,hout,fun q w hq => hq.extend hg.extends,hg.length_bound,
    hcost.trans (ho.trans hp)⟩

end SmallDiameterColoring.CommonMemory14
