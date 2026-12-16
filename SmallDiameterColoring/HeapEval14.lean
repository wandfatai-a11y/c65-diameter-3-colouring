import SmallDiameterColoring.CommonMemory14

namespace SmallDiameterColoring.CommonMemory14

open SIM14

-- Environments themselves are lists stored in the SAME heap, not free host
-- arrays. Calls and let bindings will allocate their environment links.
def EnvRoot (h : Heap) (env : List Value) (p : Nat) : Prop := Represents h p (listVal env)

def readList (h : Heap) : Nat → Nat → Option Nat × Nat
  | p,0 => let r := read h p
      (match r.1 with | some (.pair a _) => some a | _ => none,r.2+1)
  | p,k+1 =>
      let r := read h p
      match r.1 with
      | some (.pair _ tail) => let q := readList h tail k; (q.1,r.2+q.2+indexTariff (k+1)+1)
      | _ => (none,r.2+indexTariff (k+1)+1)

inductive ListRead (h : Heap) : Nat → Nat → Nat → Nat → Prop where
  | here {p a b} (head : (read h p).1=some (.pair a b)) :
      ListRead h p 0 a ((read h p).2+1)
  | next {p a b k out t} (head : (read h p).1=some (.pair a b))
      (tail : ListRead h b k out t) :
      ListRead h p (k+1) out ((read h p).2+t+indexTariff (k+1)+1)

theorem listRead_sound {h p i out t} (run : ListRead h p i out t) :
    readList h p i=(some out,t) := by
  induction run with
  | here hh => simp only [readList,hh]
  | next hh ht ih => simp only [readList,hh,ih]

theorem Represents.nil_address {h p} (hr : Represents h p .nil) : p=0 := by cases hr; rfl

theorem Represents.atom_nonzero {h p n} (hr : Represents h p (.nat n)) : p≠0 := by
  cases hr with
  | atom hh => intro he; subst p; simp [read] at hh

theorem Represents.pair_nonzero {h p v w} (hr : Represents h p (.pair v w)) : p≠0 := by
  cases hr with
  | pair hh => intro he; subst p; simp [read] at hh

theorem envRoot_lookup {h : Heap} {env : List Value} {root : Nat}
    (hr : EnvRoot h env root) (i : Nat) (v : Value) (hv : env[i]?=some v) :
    ∃ out ticks, ListRead h root i out ticks ∧ Represents h out v := by
  induction env generalizing root i with
  | nil => simp at hv
  | cons head tail ih =>
    change Represents h root (.pair head (listVal tail)) at hr
    cases hr with
    | @pair root a b _ _ hh ha hb =>
      cases i with
      | zero =>
        simp only [List.getElem?_cons_zero,Option.some.injEq] at hv
        subst v
        exact ⟨a,_,.here hh,ha⟩
      | succ i =>
        obtain ⟨out,ticks,ht,hout⟩ := ih hb i (by simpa using hv)
        exact ⟨out,_,.next hh ht,hout⟩

theorem ListRead.root_bound {h p i out t} (run : ListRead h p i out t) : p≤h.length := by
  cases run with
  | here hh => exact (read_success_bounds _ _ _ hh).2
  | next hh ht => exact (read_success_bounds _ _ _ hh).2

theorem listRead_cost {h root i out t B} (run : ListRead h root i out t)
    (hw : WidthFits B h) (hl : h.length≤B) (hi : i≤B) :
    t≤(i+1)*(accessBudget B+indexTariff B+2) := by
  induction run with
  | here hh =>
    have hp := (read_success_bounds _ _ _ hh).2
    have hr := read_cost_uniform B h _ hw hl hp
    omega
  | next hh ht ih =>
    have hk := ih (by omega)
    have hp := (read_success_bounds _ _ _ hh).2
    have hr := read_cost_uniform B h _ hw hl hp
    have hs := indexTariff_mono hi
    nlinarith

mutual
inductive HeapEval (p : Program) : Heap → Nat → Expr → Heap → Nat → Nat → Prop where
  | var {h env i out t} (run : ListRead h env i out t) : HeapEval p h env (.var i) h out t
  | lit (h env n) : HeapEval p h env (.lit n)
      (allocate h (.atom n)).memory (allocate h (.atom n)).address (allocate h (.atom n)).cost
  | nil (h env) : HeapEval p h env .nil h 0 1
  | pair {h env a b h₁ h₂ x y ta tb}
      (ha : HeapEval p h env a h₁ x ta) (hb : HeapEval p h₁ env b h₂ y tb) :
      HeapEval p h env (.pair a b) (allocate h₂ (.pair x y)).memory
        (allocate h₂ (.pair x y)).address (ta+tb+(allocate h₂ (.pair x y)).cost)
  | fst {h env e h₁ p' x y t} (he : HeapEval p h env e h₁ p' t)
      (readPair : (read h₁ p').1=some (.pair x y)) :
      HeapEval p h env (.fst e) h₁ x (t+(read h₁ p').2+1)
  | snd {h env e h₁ p' x y t} (he : HeapEval p h env e h₁ p' t)
      (readPair : (read h₁ p').1=some (.pair x y)) :
      HeapEval p h env (.snd e) h₁ y (t+(read h₁ p').2+1)
  | isnil_zero {h env e h₁ t} (he : HeapEval p h env e h₁ 0 t) :
      HeapEval p h env (.isnil e) (allocate h₁ (.atom 1)).memory
        (allocate h₁ (.atom 1)).address (t+(allocate h₁ (.atom 1)).cost+1)
  | isnil_pos {h env e h₁ ptr t} (he : HeapEval p h env e h₁ ptr t) (hn : ptr≠0) :
      HeapEval p h env (.isnil e) (allocate h₁ (.atom 0)).memory
        (allocate h₁ (.atom 0)).address (t+indexTariff ptr+(allocate h₁ (.atom 0)).cost+1)
  | bin {h env a b h₁ h₂ x y px py ta tb} (op : BinOp)
      (ha : HeapEval p h env a h₁ px ta) (hb : HeapEval p h₁ env b h₂ py tb)
      (rx : (read h₂ px).1=some (.atom x)) (ry : (read h₂ py).1=some (.atom y)) :
      HeapEval p h env (.bin op a b) (allocate h₂ (.atom (evalOp op x y))).memory
        (allocate h₂ (.atom (evalOp op x y))).address
        (ta+tb+(read h₂ px).2+(read h₂ py).2+scalarCost op x y+
          (allocate h₂ (.atom (evalOp op x y))).cost)
  | ite_zero {h env c yes no h₁ h₂ pc out tc tn}
      (hc : HeapEval p h env c h₁ pc tc) (r : (read h₁ pc).1=some (.atom 0))
      (hn : HeapEval p h₁ env no h₂ out tn) :
      HeapEval p h env (.ite c yes no) h₂ out (tc+(read h₁ pc).2+tn+1)
  | ite_pos {h env c yes no h₁ h₂ pc n out tc ty} (hne : n≠0)
      (hc : HeapEval p h env c h₁ pc tc) (r : (read h₁ pc).1=some (.atom n))
      (hy : HeapEval p h₁ env yes h₂ out ty) :
      HeapEval p h env (.ite c yes no) h₂ out (tc+(read h₁ pc).2+ty+n.size+1)
  | letE {h env e body h₁ h₂ ptr out te tb}
      (he : HeapEval p h env e h₁ ptr te)
      (hb : HeapEval p (allocate h₁ (.pair ptr env)).memory
        (allocate h₁ (.pair ptr env)).address body h₂ out tb) :
      HeapEval p h env (.letE e body) h₂ out (te+(allocate h₁ (.pair ptr env)).cost+tb+1)
  | call {h env es args h₁ h₂ body label out ta tb}
      (ha : HeapEvals p h env es h₁ args ta) (code : lookup p label=some body)
      (hb : HeapEval p h₁ args body h₂ out tb) :
      HeapEval p h env (.call label es) h₂ out (ta+tb+p.length+1)
inductive HeapEvals (p : Program) : Heap → Nat → List Expr → Heap → Nat → Nat → Prop where
  | nil (h env) : HeapEvals p h env [] h 0 1
  | cons {h env e es h₁ h₂ x xs te ts}
      (he : HeapEval p h env e h₁ x te) (hs : HeapEvals p h₁ env es h₂ xs ts) :
      HeapEvals p h env (e::es) (allocate h₂ (.pair x xs)).memory
        (allocate h₂ (.pair x xs)).address (te+ts+(allocate h₂ (.pair x xs)).cost+1)
end

theorem scalar_result_size (op : BinOp) (x y : Nat) : (evalOp op x y).size≤scalarCost op x y := by
  have hp : x.size+y.size+(evalOp op x y).size+1≤(x.size+y.size+(evalOp op x y).size+1)^3 :=
    Nat.le_pow (by decide)
  unfold scalarCost
  omega

mutual
theorem eval_heap_exists {p : Program} {env : List Value} {e : Expr} {v : Value} {t : Nat}
    (ev : Eval p env e v t) (h : Heap) (root : Nat) (hr : EnvRoot h env root) :
    ∃ h' out ticks, HeapEval p h root e h' out ticks ∧ Represents h' out v ∧ Growth h h' t := by
  cases ev with
  | var hv =>
    obtain ⟨out,ticks,ht,hout⟩ := envRoot_lookup hr _ _ hv
    exact ⟨h,out,ticks,.var ht,hout,(growth_refl h).mono (by omega)⟩
  | lit env n =>
    exact ⟨_,_,_,.lit h root n,allocate_represents_atom h n,
      allocate_growth_atom h n (n.size+1) (by omega) (by omega)⟩
  | nil env => exact ⟨h,0,1,.nil h root,.nil,(growth_refl h).mono (by omega)⟩
  | pair ha hb =>
    obtain ⟨h₁,x,ta,hxa,hxr,hga⟩ := eval_heap_exists ha h root hr
    obtain ⟨h₂,y,tb,hyb,hyr,hgb⟩ := eval_heap_exists hb h₁ root (hr.extend hga.extends)
    have hx := hxr.extend hgb.extends
    exact ⟨_,_,_,.pair hxa hyb,allocate_represents_pair hx hyr,
      (hga.trans hgb).trans (allocate_growth_pair h₂ x y hx.address_bound hyr.address_bound)⟩
  | fst he =>
    obtain ⟨h₁,out,t,ht,hrep,hg⟩ := eval_heap_exists he h root hr
    cases hrep with
    | pair hh hl hr => exact ⟨_,_,_,.fst ht hh,hl,hg.mono (by omega)⟩
  | snd he =>
    obtain ⟨h₁,out,t,ht,hrep,hg⟩ := eval_heap_exists he h root hr
    cases hrep with
    | pair hh hl hr => exact ⟨_,_,_,.snd ht hh,hr,hg.mono (by omega)⟩
  | isnil_nil he =>
    obtain ⟨h₁,out,t,ht,hrep,hg⟩ := eval_heap_exists he h root hr
    have ho := hrep.nil_address
    subst out
    exact ⟨_,_,_,.isnil_zero ht,allocate_represents_atom _ _,
      hg.trans (allocate_growth_atom h₁ 1 1 (pointer_size_le_self 1) (by decide))⟩
  | isnil_nat he =>
    obtain ⟨h₁,out,t,ht,hrep,hg⟩ := eval_heap_exists he h root hr
    exact ⟨_,_,_,.isnil_pos ht hrep.atom_nonzero,allocate_represents_atom _ _,
      hg.trans (allocate_growth_atom h₁ 0 1 ((pointer_size_le_self 0).trans (by omega)) (by decide))⟩
  | isnil_pair he =>
    obtain ⟨h₁,out,t,ht,hrep,hg⟩ := eval_heap_exists he h root hr
    exact ⟨_,_,_,.isnil_pos ht hrep.pair_nonzero,allocate_represents_atom _ _,
      hg.trans (allocate_growth_atom h₁ 0 1 ((pointer_size_le_self 0).trans (by omega)) (by decide))⟩
  | @bin env a b x y ta tb op ha hb =>
    have hp := scalarCost_pos op x y
    obtain ⟨h₁,px,ta,hxa,hxr,hga⟩ := eval_heap_exists ha h root hr
    obtain ⟨h₂,py,tb,hyb,hyr,hgb⟩ := eval_heap_exists hb h₁ root (hr.extend hga.extends)
    have hx := hxr.extend hgb.extends
    cases hx with
    | atom hxx => cases hyr with
      | atom hyy =>
        exact ⟨_,_,_,.bin op hxa hyb hxx hyy,allocate_represents_atom _ _,
          (hga.trans hgb).trans (allocate_growth_atom _ _ _ (scalar_result_size _ _ _)
            (Nat.succ_le_iff.mpr hp))⟩
  | ite_zero hc hn =>
    obtain ⟨h₁,pc,tc,hc',hcRep,hgc⟩ := eval_heap_exists hc h root hr
    obtain ⟨h₂,out,tn,hn',hnRep,hgn⟩ := eval_heap_exists hn h₁ root (hr.extend hgc.extends)
    cases hcRep with
    | atom hh => exact ⟨_,_,_,.ite_zero hc' hh hn',hnRep,(hgc.trans hgn).mono (by omega)⟩
  | ite_pos hne hc hy =>
    obtain ⟨h₁,pc,tc,hc',hcRep,hgc⟩ := eval_heap_exists hc h root hr
    obtain ⟨h₂,out,ty,hy',hyRep,hgy⟩ := eval_heap_exists hy h₁ root (hr.extend hgc.extends)
    cases hcRep with
    | atom hh => exact ⟨_,_,_,.ite_pos hne hc' hh hy',hyRep,(hgc.trans hgy).mono (by omega)⟩
  | letE he hb =>
    obtain ⟨h₁,ptr,te,he',heRep,hge⟩ := eval_heap_exists he h root hr
    have henv := hr.extend hge.extends
    have hpair := allocate_represents_pair heRep henv
    have henv' : EnvRoot (allocate h₁ (.pair ptr root)).memory
        (_::_) (allocate h₁ (.pair ptr root)).address := hpair
    obtain ⟨h₂,out,tb,hb',hbRep,hgb⟩ := eval_heap_exists hb _ _ henv'
    exact ⟨_,_,_,.letE he' hb',hbRep,
      ((hge.trans (allocate_growth_pair h₁ ptr root heRep.address_bound henv.address_bound)).trans hgb).mono (by omega)⟩
  | call ha code hb =>
    obtain ⟨h₁,args,ta,ha',haRep,hga⟩ := evals_heap_exists ha h root hr
    obtain ⟨h₂,out,tb,hb',hbRep,hgb⟩ := eval_heap_exists hb h₁ args haRep
    exact ⟨_,_,_,.call ha' code hb',hbRep,(hga.trans hgb).mono (by omega)⟩
termination_by t
decreasing_by all_goals (try unfold scalarCost); all_goals omega

theorem evals_heap_exists {p : Program} {env vs : List Value} {es : List Expr} {t : Nat}
    (ev : Evals p env es vs t) (h : Heap) (root : Nat) (hr : EnvRoot h env root) :
    ∃ h' out ticks, HeapEvals p h root es h' out ticks ∧
      Represents h' out (listVal vs) ∧ Growth h h' t := by
  cases ev with
  | nil env => exact ⟨h,0,1,.nil h root,.nil,(growth_refl h).mono (by omega)⟩
  | cons he hs =>
    obtain ⟨h₁,x,te,he',heRep,hge⟩ := eval_heap_exists he h root hr
    obtain ⟨h₂,xs,ts,hs',hsRep,hgs⟩ := evals_heap_exists hs h₁ root (hr.extend hge.extends)
    have hx := heRep.extend hgs.extends
    exact ⟨_,_,_,.cons he' hs',allocate_represents_pair hx hsRep,
      (hge.trans hgs).trans (allocate_growth_pair h₂ x xs hx.address_bound hsRep.address_bound)⟩
termination_by t
decreasing_by all_goals omega
end

end SmallDiameterColoring.CommonMemory14
