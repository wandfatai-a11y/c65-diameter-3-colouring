import SmallDiameterColoring.PropagationValues14
import SmallDiameterColoring.MoveGeneration14
import SmallDiameterColoring.Cost

namespace SmallDiameterColoring.SIM14.Propagation

def memRecurse : Expr := .call 0 [.var 0,.snd (.var 1)]
def memSecond : Expr := .ite (.bin .eq (.snd (.var 0)) (.snd (.fst (.var 1)))) (.lit 1) memRecurse
def memPairNonemptyBody : Expr :=
    .ite (.bin .eq (.fst (.var 0)) (.fst (.fst (.var 1)))) memSecond memRecurse

def memPairBody : Expr := .ite (.isnil (.var 1)) (.lit 0) memPairNonemptyBody

def eqBudget (B : Nat) : Nat := 1+(2*B+2)^3
def memFactor (p : Program) (B : Nat) : Nat := p.length+2*eqBudget B+100

private theorem size_two : Nat.size 2=2 := by
  change Nat.size (Nat.bit false 1)=2
  rw [Nat.size_bit (by decide),Nat.size_one]

theorem eq_scalar_bound (a b B : Nat) (ha : a≤B) (hb : b≤B) : scalarCost .eq a b≤eqBudget B := by
  have hsa : a.size≤a := Nat.size_le.mpr (Nat.lt_two_pow_self (n := a))
  have hsb : b.size≤b := Nat.size_le.mpr (Nat.lt_two_pow_self (n := b))
  have hr : (evalOp .eq a b).size≤1 := by by_cases h : a=b <;> simp [evalOp,h]
  have hx : a.size+b.size+(evalOp .eq a b).size+1≤2*B+2 := by omega
  exact Nat.add_le_add_left (Nat.pow_le_pow_left hx 3) 1

theorem memPair_body_execution (p : Program) (hcode : lookup p 0=some memPairBody)
    (query : Nat × Nat) (xs : List (Nat × Nat)) (B : Nat)
    (hq : query.1≤B ∧ query.2≤B) (hxs : ∀ x∈xs, x.1≤B ∧ x.2≤B) :
    ∃ t, Eval p [pairVal query,pairsVal xs] memPairBody (boolVal (Exec.memC query xs).1) t ∧
      t≤memFactor p B*(Exec.memC query xs).2 := by
  induction xs with
  | nil =>
    refine ⟨6,?_,?_⟩
    · have hn : Eval p [pairVal query,pairsVal []] (.isnil (.var 1)) (.nat 1) 3 :=
        Eval.isnil_nil (Eval.var rfl)
      simpa [memPairBody,boolVal,Exec.memC,Nat.size_zero,Nat.size_one] using
        (Eval.ite_pos (no := memPairNonemptyBody) (by decide) hn (Eval.lit _ 0))
    · simp [Exec.memC,memFactor]
  | cons x xs ih =>
    have hx := hxs x (by simp)
    obtain ⟨t,ht,hbound⟩ := ih (by intro y hy; exact hxs y (by simp [hy]))
    have ha := eq_scalar_bound query.1 x.1 B hq.1 hx.1
    have hb := eq_scalar_bound query.2 x.2 B hq.2 hx.2
    have hn : Eval p [pairVal query,pairsVal (x::xs)] (.isnil (.var 1)) (.nat 0) 3 :=
      Eval.isnil_pair (Eval.var rfl)
    have he1 : Eval p [pairVal query,pairsVal (x::xs)]
        (.bin .eq (.fst (.var 0)) (.fst (.fst (.var 1))))
        (.nat (evalOp .eq query.1 x.1)) (6+scalarCost .eq query.1 x.1) :=
      Eval.bin .eq (Eval.fst (Eval.var rfl)) (Eval.fst (Eval.fst (Eval.var rfl)))
    have he2 : Eval p [pairVal query,pairsVal (x::xs)]
        (.bin .eq (.snd (.var 0)) (.snd (.fst (.var 1))))
        (.nat (evalOp .eq query.2 x.2)) (6+scalarCost .eq query.2 x.2) :=
      Eval.bin .eq (Eval.snd (Eval.var rfl)) (Eval.snd (Eval.fst (Eval.var rfl)))
    have hc : Eval p [pairVal query,pairsVal (x::xs)] (.call 0 [.var 0,.snd (.var 1)])
        (boolVal (Exec.memC query xs).1) (7+t+p.length+1) :=
      Eval.call (Evals.cons (Eval.var rfl) (Evals.cons (Eval.snd (Eval.var rfl)) (Evals.nil _))) hcode ht
    by_cases h1 : query.1=x.1
    · rw [show evalOp .eq query.1 x.1=1 by simp [evalOp,h1]] at he1
      by_cases h2 : query.2=x.2
      · rw [show evalOp .eq query.2 x.2=1 by simp [evalOp,h2]] at he2
        have hh := Eval.ite_zero (yes := .lit 0) hn (Eval.ite_pos (no := memRecurse) (by decide) he1
          (Eval.ite_pos (no := memRecurse) (by decide) he2 (Eval.lit _ 1)))
        have he : query=x := Prod.ext h1 h2
        simp only [Exec.memC,if_pos he]
        refine ⟨_,hh,?_⟩
        simp only [Nat.size_zero,Nat.size_one]
        unfold memFactor
        omega
      · rw [show evalOp .eq query.2 x.2=0 by simp [evalOp,h2]] at he2
        have hh := Eval.ite_zero (yes := .lit 0) hn (Eval.ite_pos (no := memRecurse) (by decide) he1
          (Eval.ite_zero (yes := .lit 1) he2 hc))
        have he : query≠x := by intro h; exact h2 (congrArg Prod.snd h)
        simp only [Exec.memC,if_neg he]
        refine ⟨_,hh,?_⟩
        unfold memFactor at *
        simp only [Nat.add_mul,Nat.mul_add,Nat.one_mul,Nat.mul_one] at *
        norm_num at *
        omega
    · rw [show evalOp .eq query.1 x.1=0 by simp [evalOp,h1]] at he1
      have hh := Eval.ite_zero (yes := .lit 0) hn (Eval.ite_zero (yes := memSecond) he1 hc)
      have he : query≠x := by intro h; exact h1 (congrArg Prod.fst h)
      simp only [Exec.memC,if_neg he]
      refine ⟨_,hh,?_⟩
      unfold memFactor at *
      simp only [Nat.add_mul,Nat.mul_add,Nat.one_mul,Nat.mul_one] at *
      norm_num at *
      omega

def BoundedRun (p : Program) (env : List Value) (e : Expr) (v : Value) (budget : Nat) : Prop :=
  ∃ t, Eval p env e v t ∧ t≤budget

private theorem brVar (p : Program) (env : List Value) (i : Nat) (v : Value)
    (h : env[i]?=some v) : BoundedRun p env (.var i) v (i+1) := ⟨_,Eval.var h,le_rfl⟩
private theorem brLit (p : Program) (env : List Value) (n : Nat) :
    BoundedRun p env (.lit n) (.nat n) (n.size+1) := ⟨_,Eval.lit env n,le_rfl⟩
private theorem brNil (p : Program) (env : List Value) : BoundedRun p env .nil .nil 1 :=
  ⟨_,Eval.nil env,le_rfl⟩
private theorem brPair {p : Program} {env : List Value} {a b : Expr} {v w : Value} {A B : Nat}
    (ha : BoundedRun p env a v A) (hb : BoundedRun p env b w B) :
    BoundedRun p env (.pair a b) (.pair v w) (A+B+1) := by
  obtain ⟨ta,ha,hA⟩ := ha
  obtain ⟨tb,hb,hB⟩ := hb
  exact ⟨_,Eval.pair ha hb,by omega⟩
private theorem brFst {p : Program} {env : List Value} {e : Expr} {v w : Value} {A : Nat}
    (h : BoundedRun p env e (.pair v w) A) : BoundedRun p env (.fst e) v (A+1) := by
  obtain ⟨t,h,ht⟩ := h
  exact ⟨_,Eval.fst h,by omega⟩
private theorem brSnd {p : Program} {env : List Value} {e : Expr} {v w : Value} {A : Nat}
    (h : BoundedRun p env e (.pair v w) A) : BoundedRun p env (.snd e) w (A+1) := by
  obtain ⟨t,h,ht⟩ := h
  exact ⟨_,Eval.snd h,by omega⟩
private theorem brMono {p : Program} {env : List Value} {e : Expr} {v : Value} {A B : Nat}
    (h : BoundedRun p env e v A) (hAB : A≤B) : BoundedRun p env e v B := by
  obtain ⟨t,h,ht⟩ := h
  exact ⟨t,h,ht.trans hAB⟩
private theorem brLet {p : Program} {env : List Value} {e b : Expr} {v w : Value} {A B : Nat}
    (he : BoundedRun p env e v A) (hb : BoundedRun p (v::env) b w B) :
    BoundedRun p env (.letE e b) w (A+B+1) := by
  obtain ⟨te,he,hA⟩ := he
  obtain ⟨tb,hb,hB⟩ := hb
  exact ⟨_,Eval.letE he hb,by omega⟩

def andExpr (a b : Expr) : Expr := .ite a b (.lit 0)

private theorem brAnd {p : Program} {env : List Value} {a b : Expr} {x y : Bool} {A B : Nat}
    (ha : BoundedRun p env a (boolVal x) A) (hb : BoundedRun p env b (boolVal y) B) :
    BoundedRun p env (andExpr a b) (boolVal (x&&y)) (A+B+3) := by
  obtain ⟨ta,ha,hA⟩ := ha
  obtain ⟨tb,hb,hB⟩ := hb
  cases x with
  | false =>
    refine ⟨_,Eval.ite_zero (yes := b) ha (Eval.lit env 0),?_⟩
    norm_num
    omega
  | true =>
    refine ⟨_,Eval.ite_pos (no := .lit 0) (by decide) ha hb,?_⟩
    norm_num
    omega

private theorem brNatEq {p : Program} {env : List Value} {a b : Expr} {x y A B C : Nat}
    (ha : BoundedRun p env a (.nat x) A) (hb : BoundedRun p env b (.nat y) B)
    (hc : scalarCost .eq x y≤C) :
    BoundedRun p env (.bin .eq a b) (boolVal (decide (x=y))) (A+B+C) := by
  obtain ⟨ta,ha,hA⟩ := ha
  obtain ⟨tb,hb,hB⟩ := hb
  refine ⟨ta+tb+scalarCost .eq x y,?_,by omega⟩
  simpa [evalOp,boolVal] using Eval.bin .eq ha hb

private theorem brBoolEq {p : Program} {env : List Value} {a b : Expr} {x y : Bool} {A B : Nat}
    (ha : BoundedRun p env a (boolVal x) A) (hb : BoundedRun p env b (boolVal y) B) :
    BoundedRun p env (.bin .eq a b) (boolVal (x==y)) (A+B+eqBudget 2) := by
  have hc : scalarCost .eq (if x then 1 else 0) (if y then 1 else 0)≤eqBudget 2 := by
    apply eq_scalar_bound <;> cases x <;> cases y <;> decide
  have h := brNatEq ha hb hc
  convert h using 1 <;> cases x <;> cases y <;> rfl

private theorem brMem {p : Program} (hcode : lookup p 0=some memPairBody)
    (query : Nat × Nat) (xs : List (Nat × Nat)) (B : Nat)
    (hq : query.1≤B ∧ query.2≤B) (hxs : ∀ x∈xs,x.1≤B ∧ x.2≤B)
    {env : List Value} {qe le : Expr} {Q L : Nat}
    (hqe : BoundedRun p env qe (pairVal query) Q) (hle : BoundedRun p env le (pairsVal xs) L) :
    BoundedRun p env (.call 0 [qe,le]) (boolVal (Exec.memC query xs).1)
      (Q+L+memFactor p B*(Exec.memC query xs).2+p.length+4) := by
  obtain ⟨tq,hqe,hQ⟩ := hqe
  obtain ⟨tl,hle,hL⟩ := hle
  obtain ⟨tm,hm,hM⟩ := memPair_body_execution p hcode query xs B hq hxs
  exact ⟨_,Eval.call (Evals.cons hqe (Evals.cons hle (Evals.nil env))) hcode hm,by omega⟩

def colorExpr : Expr := .fst (.snd (.var 7))
def eligibleChecks : Expr :=
  andExpr (.bin .eq (.var 4) (.bin .eq (.lit 0) colorExpr))
    (andExpr (.bin .eq (.var 3) (.bin .eq (.lit 1) colorExpr))
      (andExpr (.bin .eq (.var 2) (.bin .eq (.lit 2) colorExpr))
        (andExpr (.var 1) (.var 0))))

def eligibleBody : Expr :=
  .letE (.call 0 [.pair (.fst (.var 2)) (.lit 0),.var 1])
    (.letE (.call 0 [.pair (.fst (.var 3)) (.lit 1),.var 2])
      (.letE (.call 0 [.pair (.fst (.var 4)) (.lit 2),.var 3])
        (.letE (.call 0 [.pair (.fst (.var 5)) (.snd (.snd (.var 5))),.var 3])
          (.letE (.call 0 [.pair (.snd (.snd (.var 6))) (.fst (.snd (.var 6))),.var 5]) eligibleChecks))))

def rawEligibleC (edges state : List (Nat × Nat)) (t : Nat × Nat × Nat) : Bool × Nat :=
  let a := Exec.memC (t.1,0) state
  let b := Exec.memC (t.1,1) state
  let c := Exec.memC (t.1,2) state
  let e := Exec.memC (t.1,t.2.2) edges
  let z := Exec.memC (t.2.2,t.2.1) state
  ((a.1 == decide (0=t.2.1)) && (b.1 == decide (1=t.2.1)) &&
    (c.1 == decide (2=t.2.1)) && e.1 && z.1,20+a.2+b.2+c.2+e.2+z.2)

theorem eligible_checks_execution (p : Program) (edges state : Value)
    (u c v : Nat) (hc : c≤2) (a b d e z : Bool) :
    BoundedRun p [boolVal z,boolVal e,boolVal d,boolVal b,boolVal a,edges,state,moveVal (u,c,v)]
      eligibleChecks
      (boolVal ((a==decide (0=c))&&(b==decide (1=c))&&(d==decide (2=c))&&e&&z)) 2000 := by
  let env := [boolVal z,boolVal e,boolVal d,boolVal b,boolVal a,edges,state,moveVal (u,c,v)]
  have hcolor : BoundedRun p env colorExpr (.nat c) 10 :=
    brFst (brSnd (brVar p env 7 _ rfl))
  have he0 := brNatEq (brLit p env 0) hcolor (eq_scalar_bound 0 c 2 (by decide) hc)
  have he1 := brNatEq (brLit p env 1) hcolor (eq_scalar_bound 1 c 2 (by decide) hc)
  have he2 := brNatEq (brLit p env 2) hcolor (eq_scalar_bound 2 c 2 (by decide) hc)
  have ha := brBoolEq (brVar p env 4 _ rfl) he0
  have hb := brBoolEq (brVar p env 3 _ rfl) he1
  have hd := brBoolEq (brVar p env 2 _ rfl) he2
  have hez := brAnd (brVar p env 1 _ rfl) (brVar p env 0 _ rfl)
  have hall := brAnd ha (brAnd hb (brAnd hd hez))
  obtain ⟨t,ht,hbound⟩ := hall
  refine ⟨t,?_,?_⟩
  · simpa only [eligibleChecks,Bool.and_assoc] using ht
  · norm_num [eqBudget,size_two] at hbound
    omega

def eligibleFactor (p : Program) (B : Nat) : Nat := memFactor p B+p.length+2000

theorem eligible_body_execution (p : Program) (hcode : lookup p 0=some memPairBody)
    (edges state : List (Nat × Nat)) (u c v B : Nat) (hB : 2≤B)
    (hu : u≤B) (hc : c≤2) (hv : v≤B)
    (he : ∀x∈edges,x.1≤B ∧ x.2≤B) (hs : ∀x∈state,x.1≤B ∧ x.2≤B) :
    BoundedRun p [pairsVal edges,pairsVal state,moveVal (u,c,v)] eligibleBody
      (boolVal (rawEligibleC edges state (u,c,v)).1)
      (eligibleFactor p B*(rawEligibleC edges state (u,c,v)).2) := by
  let a := Exec.memC (u,0) state
  let b := Exec.memC (u,1) state
  let d := Exec.memC (u,2) state
  let e := Exec.memC (u,v) edges
  let z := Exec.memC (v,c) state
  let env0 := [pairsVal edges,pairsVal state,moveVal (u,c,v)]
  let env1 := boolVal a.1::env0
  let env2 := boolVal b.1::env1
  let env3 := boolVal d.1::env2
  let env4 := boolVal e.1::env3
  have h0 := brMem hcode (u,0) state B ⟨hu,by omega⟩ hs
    (brPair (brFst (brVar p env0 2 _ rfl)) (brLit p env0 0)) (brVar p env0 1 _ rfl)
  have h1 := brMem hcode (u,1) state B ⟨hu,by omega⟩ hs
    (brPair (brFst (brVar p env1 3 _ rfl)) (brLit p env1 1)) (brVar p env1 2 _ rfl)
  have h2 := brMem hcode (u,2) state B ⟨hu,by omega⟩ hs
    (brPair (brFst (brVar p env2 4 _ rfl)) (brLit p env2 2)) (brVar p env2 3 _ rfl)
  have h3 := brMem hcode (u,v) edges B ⟨hu,hv⟩ he
    (brPair (brFst (brVar p env3 5 _ rfl)) (brSnd (brSnd (brVar p env3 5 _ rfl))))
    (brVar p env3 3 _ rfl)
  have h4 := brMem hcode (v,c) state B ⟨hv,by omega⟩ hs
    (brPair (brSnd (brSnd (brVar p env4 6 _ rfl))) (brFst (brSnd (brVar p env4 6 _ rfl))))
    (brVar p env4 5 _ rfl)
  have htail := eligible_checks_execution p (pairsVal edges) (pairsVal state) u c v hc a.1 b.1 d.1 e.1 z.1
  have hall := brLet h0 (brLet h1 (brLet h2 (brLet h3 (brLet h4 htail))))
  obtain ⟨ticks,ht,hbound⟩ := hall
  refine ⟨ticks,?_,?_⟩
  · simpa only [eligibleBody,rawEligibleC,Bool.and_assoc] using ht
  · change ticks≤eligibleFactor p B*(20+a.2+b.2+d.2+e.2+z.2)
    simp only [Nat.size_zero,Nat.size_one,size_two] at hbound
    norm_num at hbound
    unfold eligibleFactor
    dsimp only [a,b,d,e,z]
    nlinarith

theorem memC_indexPair {n m : Nat} (query : Fin n × Fin m) (xs : List (Fin n × Fin m)) :
    Exec.memC (indexPair query) (xs.map indexPair)=Exec.memC query xs := by
  have hinj : Function.Injective (@indexPair n m) := by
    intro a b h
    exact Prod.ext (Fin.ext (congrArg Prod.fst h)) (Fin.ext (congrArg Prod.snd h))
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [List.map_cons,Exec.memC,hinj.eq_iff,ih]

theorem rawEligibleC_source {n : Nat} (g : Exec.EGraph n) (s : Exec.State n) (t : Exec.Move n) :
    rawEligibleC (g.edges.map indexPair) (s.map indexPair) (indexMove t)=Exec.eligibleC g s t := by
  have h0 := memC_indexPair (t.1,(0 : Color)) s
  have h1 := memC_indexPair (t.1,(1 : Color)) s
  have h2 := memC_indexPair (t.1,(2 : Color)) s
  have he := memC_indexPair (t.1,t.2.2) g.edges
  have hz := memC_indexPair (t.2.2,t.2.1) s
  have hc0 : decide ((0 : Color)=t.2.1)=decide (0=t.2.1.val) := by simp [Fin.ext_iff]
  have hc1 : decide ((1 : Color)=t.2.1)=decide (1=t.2.1.val) := by simp [Fin.ext_iff]
  have hc2 : decide ((2 : Color)=t.2.1)=decide (2=t.2.1.val) := by simp [Fin.ext_iff]
  unfold rawEligibleC Exec.eligibleC
  simp only [indexMove,indexPair] at h0 h1 h2 he hz ⊢
  norm_num at h0 h1 h2
  rw [h0,h1,h2,he,hz,hc0,hc1,hc2]

theorem eligible_source_execution {n : Nat} (p : Program) (hcode : lookup p 0=some memPairBody)
    (g : Exec.EGraph n) (s : Exec.State n) (t : Exec.Move n) :
    BoundedRun p [edgesVal g,stateVal s,moveVal (indexMove t)] eligibleBody
      (boolVal (Exec.eligibleC g s t).1) (eligibleFactor p (n+3)*(Exec.eligibleC g s t).2) := by
  have he : ∀x∈g.edges.map indexPair,x.1≤n+3 ∧ x.2≤n+3 := by
    intro x hx
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hx
    have h1 := a.1.isLt
    have h2 := a.2.isLt
    simp only [indexPair]
    omega
  have hs : ∀x∈s.map indexPair,x.1≤n+3 ∧ x.2≤n+3 := by
    intro x hx
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hx
    have h1 := a.1.isLt
    have h2 := a.2.isLt
    simp only [indexPair]
    omega
  have hu := t.1.isLt
  have hc := t.2.1.isLt
  have hv := t.2.2.isLt
  have h := eligible_body_execution p hcode (g.edges.map indexPair) (s.map indexPair)
    t.1.val t.2.1.val t.2.2.val (n+3) (by omega) (by omega) (by omega) (by omega) he hs
  rw [show (t.1.val,t.2.1.val,t.2.2.val)=indexMove t from rfl,rawEligibleC_source] at h
  exact h

def foundVal : Option (Nat × Nat × Nat) → Value
  | none => .nil
  | some t => .pair (moveVal t) .nil

def findRecurse : Expr := .call 2 [.var 0,.var 1,.snd (.var 2)]
def findNonemptyBody : Expr := .ite (.call 1 [.var 0,.var 1,.fst (.var 2)])
  (.pair (.fst (.var 2)) .nil) findRecurse
def findBody : Expr := .ite (.isnil (.var 2)) .nil findNonemptyBody

def rawFindC (edges state : List (Nat × Nat)) : List (Nat × Nat × Nat) → Option (Nat × Nat × Nat) × Nat
  | [] => (none,1)
  | t::ts => let test := rawEligibleC edges state t
    if test.1 then (some t,test.2+1)
    else let rest := rawFindC edges state ts; (rest.1,test.2+1+rest.2)

def findFactor (p : Program) (B : Nat) : Nat := eligibleFactor p B+2*p.length+100

theorem find_body_execution (p : Program) (h0 : lookup p 0=some memPairBody)
    (h1 : lookup p 1=some eligibleBody) (h2 : lookup p 2=some findBody)
    (edges state : List (Nat × Nat)) (moves : List (Nat × Nat × Nat)) (B : Nat) (hB : 2≤B)
    (he : ∀x∈edges,x.1≤B ∧ x.2≤B) (hs : ∀x∈state,x.1≤B ∧ x.2≤B)
    (hm : ∀t∈moves,t.1≤B ∧ t.2.1≤2 ∧ t.2.2≤B) :
    BoundedRun p [pairsVal edges,pairsVal state,movesVal moves] findBody
      (foundVal (rawFindC edges state moves).1) (findFactor p B*(rawFindC edges state moves).2) := by
  induction moves with
  | nil =>
    have hn : Eval p [pairsVal edges,pairsVal state,movesVal []] (.isnil (.var 2)) (.nat 1) 4 :=
      Eval.isnil_nil (Eval.var rfl)
    refine ⟨7,?_,?_⟩
    · simpa [findBody,rawFindC,foundVal,Nat.size_one] using
        Eval.ite_pos (no := findNonemptyBody) (by decide) hn (Eval.nil _)
    · simp [rawFindC,findFactor,eligibleFactor,memFactor]
  | cons t ts ih =>
    obtain ⟨hu,hc,hv⟩ := hm t (by simp)
    obtain ⟨tr,hr,hR⟩ := ih (by intro q hq; exact hm q (by simp [hq]))
    obtain ⟨te,hTest,hE⟩ := eligible_body_execution p h0 edges state t.1 t.2.1 t.2.2 B hB hu hc hv he hs
    let env := [pairsVal edges,pairsVal state,movesVal (t::ts)]
    have hArgs : Evals p env [.var 0,.var 1,.fst (.var 2)]
        [pairsVal edges,pairsVal state,moveVal t] 11 :=
      Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl)
        (Evals.cons (Eval.fst (Eval.var rfl)) (Evals.nil env)))
    have hCall : Eval p env (.call 1 [.var 0,.var 1,.fst (.var 2)])
        (boolVal (rawEligibleC edges state t).1) (11+te+p.length+1) := Eval.call hArgs h1 hTest
    have hRec : Eval p env findRecurse (foundVal (rawFindC edges state ts).1) (11+tr+p.length+1) :=
      Eval.call (Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl)
        (Evals.cons (Eval.snd (Eval.var rfl)) (Evals.nil env)))) h2 hr
    have hn : Eval p env (.isnil (.var 2)) (.nat 0) 4 := Eval.isnil_pair (Eval.var rfl)
    cases htest : (rawEligibleC edges state t).1 with
    | false =>
      simp only [htest,boolVal,Bool.false_eq_true,ite_false] at hCall
      have hall := Eval.ite_zero (yes := .nil) hn
        (Eval.ite_zero (yes := .pair (.fst (.var 2)) .nil) hCall hRec)
      refine ⟨4+(11+te+p.length+1+(11+tr+p.length+1)+1)+1,?_,?_⟩
      · simpa only [findBody,findNonemptyBody,rawFindC,htest,Bool.false_eq_true,ite_false] using hall
      · simp only [rawFindC,htest,Bool.false_eq_true,ite_false]
        unfold findFactor at *
        nlinarith
    | true =>
      simp only [htest,boolVal,ite_true] at hCall
      have hFound : Eval p env (.pair (.fst (.var 2)) .nil) (foundVal (some t)) 6 :=
        Eval.pair (Eval.fst (Eval.var rfl)) (Eval.nil env)
      have hall := Eval.ite_zero (yes := .nil) hn (Eval.ite_pos (no := findRecurse) (by decide) hCall hFound)
      refine ⟨4+(11+te+p.length+1+6+Nat.size 1+1)+1,?_,?_⟩
      · simpa only [findBody,findNonemptyBody,rawFindC,htest,ite_true] using hall
      · simp only [rawFindC,htest,ite_true]
        simp only [Nat.size_one]
        unfold findFactor
        nlinarith

theorem rawFindC_source {n : Nat} (g : Exec.EGraph n) (s : Exec.State n) (ts : List (Exec.Move n)) :
    rawFindC (g.edges.map indexPair) (s.map indexPair) (ts.map indexMove)=
      ((Exec.findC g s ts).1.map indexMove,(Exec.findC g s ts).2) := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    simp only [List.map_cons,rawFindC,Exec.findC,rawEligibleC_source]
    cases ht : (Exec.eligibleC g s t).1 <;> simp [ht,ih]

theorem find_source_execution {n : Nat} (p : Program) (h0 : lookup p 0=some memPairBody)
    (h1 : lookup p 1=some eligibleBody) (h2 : lookup p 2=some findBody)
    (g : Exec.EGraph n) (s : Exec.State n) (ts : List (Exec.Move n)) :
    BoundedRun p [edgesVal g,stateVal s,sourceMovesVal ts] findBody
      (foundVal ((Exec.findC g s ts).1.map indexMove))
      (findFactor p (n+3)*(Exec.findC g s ts).2) := by
  have he : ∀x∈g.edges.map indexPair,x.1≤n+3 ∧ x.2≤n+3 := by
    intro x hx
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hx
    have h1 := a.1.isLt
    have h2 := a.2.isLt
    simp only [indexPair]
    omega
  have hs : ∀x∈s.map indexPair,x.1≤n+3 ∧ x.2≤n+3 := by
    intro x hx
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hx
    have h1 := a.1.isLt
    have h2 := a.2.isLt
    simp only [indexPair]
    omega
  have hm : ∀t∈ts.map indexMove,t.1≤n+3 ∧ t.2.1≤2 ∧ t.2.2≤n+3 := by
    intro t ht
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp ht
    have h1 := a.1.isLt
    have h2 := a.2.1.isLt
    have h3 := a.2.2.isLt
    simp only [indexMove]
    omega
  have h := find_body_execution p h0 h1 h2 (g.edges.map indexPair) (s.map indexPair)
    (ts.map indexMove) (n+3) (by omega) he hs hm
  rw [rawFindC_source] at h
  exact h

def rawEraseC (query : Nat × Nat) : List (Nat × Nat) → List (Nat × Nat) × Nat
  | [] => ([],1)
  | x::xs => let r := rawEraseC query xs; (if x=query then r.1 else x::r.1,r.2+1)

def eraseCheck : Expr := .call 0 [.var 1,.pair (.fst (.var 2)) .nil]
def eraseAfter : Expr := .ite eraseCheck (.var 0) (.pair (.fst (.var 2)) (.var 0))
def eraseNonempty : Expr := .letE (.call 3 [.var 0,.snd (.var 1)]) eraseAfter
def eraseBody : Expr := .ite (.isnil (.var 1)) .nil eraseNonempty
def eraseFactor (p : Program) (B : Nat) : Nat := 2*memFactor p B+2*p.length+100

theorem erase_body_execution (p : Program) (h0 : lookup p 0=some memPairBody)
    (h3 : lookup p 3=some eraseBody) (query : Nat × Nat) (state : List (Nat × Nat)) (B : Nat)
    (hq : query.1≤B ∧ query.2≤B) (hs : ∀x∈state,x.1≤B ∧ x.2≤B) :
    BoundedRun p [pairVal query,pairsVal state] eraseBody (pairsVal (rawEraseC query state).1)
      (eraseFactor p B*(rawEraseC query state).2) := by
  induction state with
  | nil =>
    have hn : Eval p [pairVal query,pairsVal []] (.isnil (.var 1)) (.nat 1) 3 :=
      Eval.isnil_nil (Eval.var rfl)
    refine ⟨6,?_,?_⟩
    · simpa [eraseBody,rawEraseC,Nat.size_one] using
        Eval.ite_pos (no := eraseNonempty) (by decide) hn (Eval.nil _)
    · simp [rawEraseC,eraseFactor,memFactor]
  | cons x xs ih =>
    have hx := hs x (by simp)
    obtain ⟨tr,hr,hR⟩ := ih (by intro y hy; exact hs y (by simp [hy]))
    let env0 := [pairVal query,pairsVal (x::xs)]
    let env1 := pairsVal (rawEraseC query xs).1::env0
    have hTail : Eval p env0 (.call 3 [.var 0,.snd (.var 1)])
        (pairsVal (rawEraseC query xs).1) (7+tr+p.length+1) :=
      Eval.call (Evals.cons (Eval.var rfl) (Evals.cons (Eval.snd (Eval.var rfl)) (Evals.nil _))) h3 hr
    have hsingle : ∀y∈[x],y.1≤B ∧ y.2≤B := by
      intro y hy
      simp only [List.mem_singleton] at hy
      subst y
      exact hx
    obtain ⟨tm,hCheck,hM⟩ := brMem h0 query [x] B hq hsingle
      (brVar p env1 1 _ rfl) (brPair (brFst (brVar p env1 2 _ rfl)) (brNil p env1))
    have hm : (Exec.memC query [x]).2≤2 := by simpa using Exec.memC_bound query [x]
    have hTm : tm≤2*memFactor p B+p.length+12 := by nlinarith
    have hn : Eval p env0 (.isnil (.var 1)) (.nat 0) 3 := Eval.isnil_pair (Eval.var rfl)
    by_cases heq : x=query
    · have hb : (Exec.memC query [x]).1=true := by simp [Exec.memC_result,heq]
      simp only [hb,boolVal,ite_true] at hCheck
      have hpost := Eval.ite_pos (no := .pair (.fst (.var 2)) (.var 0)) (by decide) hCheck
        (Eval.var (env := env1) (i := 0) rfl)
      have hall := Eval.ite_zero (yes := .nil) hn (Eval.letE hTail hpost)
      refine ⟨3+(7+tr+p.length+1+(tm+(0+1)+Nat.size 1+1)+1)+1,?_,?_⟩
      · simpa only [eraseBody,eraseNonempty,eraseAfter,eraseCheck,rawEraseC,env0,heq,ite_true] using hall
      · change _≤eraseFactor p B*((rawEraseC query xs).2+1)
        simp only [Nat.size_one]
        unfold eraseFactor at *
        nlinarith
    · have hb : (Exec.memC query [x]).1=false := by simp [Exec.memC_result,Ne.symm heq]
      simp only [hb,boolVal,Bool.false_eq_true,ite_false] at hCheck
      have hcons : Eval p env1 (.pair (.fst (.var 2)) (.var 0))
          (pairsVal (x::(rawEraseC query xs).1)) 6 :=
        Eval.pair (Eval.fst (Eval.var rfl)) (Eval.var rfl)
      have hpost := Eval.ite_zero (yes := .var 0) hCheck hcons
      have hall := Eval.ite_zero (yes := .nil) hn (Eval.letE hTail hpost)
      refine ⟨3+(7+tr+p.length+1+(tm+6+1)+1)+1,?_,?_⟩
      · simpa only [eraseBody,eraseNonempty,eraseAfter,eraseCheck,rawEraseC,heq,ite_false] using hall
      · change _≤eraseFactor p B*((rawEraseC query xs).2+1)
        unfold eraseFactor at *
        nlinarith

theorem rawEraseC_source {n : Nat} (s : Exec.State n) (v : Fin n) (c : Color) :
    rawEraseC (indexPair (v,c)) (s.map indexPair)=((Exec.eraseC v c s).1.map indexPair,(Exec.eraseC v c s).2) := by
  have hinj : Function.Injective (@indexPair n 3) := by
    intro a b h
    exact Prod.ext (Fin.ext (congrArg Prod.fst h)) (Fin.ext (congrArg Prod.snd h))
  induction s with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons,rawEraseC,Exec.eraseC,hinj.eq_iff,ih]
    by_cases h : x=(v,c) <;> simp [h]

theorem erase_source_execution {n : Nat} (p : Program) (h0 : lookup p 0=some memPairBody)
    (h3 : lookup p 3=some eraseBody) (s : Exec.State n) (v : Fin n) (c : Color) :
    BoundedRun p [pairVal (indexPair (v,c)),stateVal s] eraseBody (stateVal (Exec.eraseC v c s).1)
      (eraseFactor p (n+3)*(Exec.eraseC v c s).2) := by
  have hs : ∀x∈s.map indexPair,x.1≤n+3 ∧ x.2≤n+3 := by
    intro x hx
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hx
    have h1 := a.1.isLt
    have h2 := a.2.isLt
    simp only [indexPair]
    omega
  have hv := v.isLt
  have hc := c.isLt
  have h := erase_body_execution p h0 h3 (indexPair (v,c)) (s.map indexPair) (n+3)
    (by simp only [indexPair]; omega) hs
  rw [rawEraseC_source] at h
  exact h

def saturateNext : Expr :=
  .letE (.call 3 [.pair (.snd (.snd (.fst (.var 0)))) (.fst (.snd (.fst (.var 0)))),.var 3])
    (.call 5 [.var 3,.var 0,.var 5])
def saturateAfterFind : Expr := .ite (.isnil (.var 0)) (.var 3) saturateNext
def saturateBody : Expr := .letE (.call 4 [.var 2])
  (.letE (.call 2 [.var 1,.var 2,.var 0]) saturateAfterFind)

def saturateFactor (p : Program) (n : Nat) : Nat :=
  movesTime p n+findFactor p (n+3)+eraseFactor p (n+3)+10*p.length+200

set_option maxHeartbeats 2000000 in
theorem saturate_source_execution {n : Nat} (p : Program)
    (h0 : lookup p 0=some memPairBody) (h1 : lookup p 1=some eligibleBody)
    (h2 : lookup p 2=some findBody) (h3 : lookup p 3=some eraseBody)
    (h4 : lookup p 4=some movesBody) (h5 : lookup p 5=some saturateBody)
    (h7 : lookup p 7=some moveTargetsBody) (h8 : lookup p 8=some moveColorsBody)
    (h9 : lookup p 9=some moveOriginsBody)
    (h100 : lookup p 100=some Arithmetic.appendBody) (h101 : lookup p 101=some Arithmetic.rangeBody)
    (g : Exec.EGraph n) (s : Exec.State n) :
    BoundedRun p [edgesVal g,stateVal s,.nat n] saturateBody (stateVal (Exec.saturateC g s).1)
      (saturateFactor p n*(Exec.saturateC g s).2) := by
  have hgBody : Eval p [.nat n] movesBody (sourceMovesVal (Exec.movesC n).1) (movesTime p n) := by
    rw [Exec.movesC_result]
    unfold sourceMovesVal
    rw [source_moves_index]
    exact moves_body_execution p h7 h8 h9 h100 h101 n
  let env0 := [edgesVal g,stateVal s,.nat n]
  let env1 := sourceMovesVal (Exec.movesC n).1::env0
  have hgCall : Eval p env0 (.call 4 [.var 2]) (sourceMovesVal (Exec.movesC n).1)
      (5+movesTime p n+p.length+1) :=
    Eval.call (Evals.cons (Eval.var rfl) (Evals.nil env0)) h4 hgBody
  obtain ⟨tf,hf,hF⟩ := find_source_execution p h0 h1 h2 g s (Exec.movesC n).1
  have hfArgs : Evals p env1 [.var 1,.var 2,.var 0]
      [edgesVal g,stateVal s,sourceMovesVal (Exec.movesC n).1] 10 :=
    Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl) (Evals.nil env1)))
  have hfCall : Eval p env1 (.call 2 [.var 1,.var 2,.var 0])
      (foundVal ((Exec.findC g s (Exec.movesC n).1).1.map indexMove)) (10+tf+p.length+1) :=
    Eval.call hfArgs h2 hf
  have hGen : 1≤(Exec.movesC n).2 := by simp only [Exec.movesC]; omega
  have hgenPay : movesTime p n+4*p.length+56≤saturateFactor p n*(Exec.movesC n).2 := by
    have hbase : movesTime p n+4*p.length+56≤saturateFactor p n := by unfold saturateFactor; omega
    exact hbase.trans (by simpa using Nat.mul_le_mul_left (saturateFactor p n) hGen)
  have hfPay : tf≤saturateFactor p n*(Exec.findC g s (Exec.movesC n).1).2 :=
    hF.trans (Nat.mul_le_mul_right _ (by unfold saturateFactor; omega))
  cases hq : (Exec.findC g s (Exec.movesC n).1).1 with
  | none =>
    simp only [hq,Option.map_none,foundVal] at hfCall
    let env2 := Value.nil::env1
    have hn : Eval p env2 (.isnil (.var 0)) (.nat 1) 2 := Eval.isnil_nil (Eval.var rfl)
    have hReturn : Eval p env2 (.var 3) (stateVal s) 4 := Eval.var rfl
    have hpost := Eval.ite_pos (no := saturateNext) (by decide) hn hReturn
    have hall := Eval.letE hgCall (Eval.letE hfCall hpost)
    have hsource : Exec.saturateC g s=(s,(Exec.movesC n).2+(Exec.findC g s (Exec.movesC n).1).2) := by
      rw [Exec.saturateC]
      split
      · rfl
      · rename_i t he
        exact Option.noConfusion (hq.symm.trans he)
    simp only [hsource]
    refine ⟨5+movesTime p n+p.length+1+(10+tf+p.length+1+(2+4+Nat.size 1+1)+1)+1,?_,?_⟩
    · simpa only [saturateBody,saturateAfterFind] using hall
    · simp only [Nat.size_one]
      nlinarith
  | some t =>
    have hpick : Exec.pick g s=some t := by
      simpa only [Exec.pick,Exec.findC_result,Exec.movesC_result] using hq
    have ht := Exec.pick_some g s t hpick
    have hdec : (Exec.eraseC t.2.2 t.2.1 s).1.length<s.length := by
      rw [(Exec.eraseC_spec _ _ _).1]
      exact Exec.erase_decreases s t.2.2 t.2.1 ht.2.2
    obtain ⟨tr,hr,hR⟩ := saturate_source_execution p h0 h1 h2 h3 h4 h5 h7 h8 h9 h100 h101
      g (Exec.eraseC t.2.2 t.2.1 s).1
    obtain ⟨td,hd,hD⟩ := erase_source_execution p h0 h3 s t.2.2 t.2.1
    simp only [hq,Option.map_some,foundVal] at hfCall
    let env2 := Value.pair (moveVal (indexMove t)) Value.nil::env1
    let env3 := stateVal (Exec.eraseC t.2.2 t.2.1 s).1::env2
    have hdQuery : Eval p env2
        (.pair (.snd (.snd (.fst (.var 0)))) (.fst (.snd (.fst (.var 0)))))
        (pairVal (indexPair (t.2.2,t.2.1))) 9 :=
      Eval.pair (Eval.snd (Eval.snd (Eval.fst (Eval.var rfl))))
        (Eval.fst (Eval.snd (Eval.fst (Eval.var rfl))))
    have hdCall : Eval p env2
        (.call 3 [.pair (.snd (.snd (.fst (.var 0)))) (.fst (.snd (.fst (.var 0)))),.var 3])
        (stateVal (Exec.eraseC t.2.2 t.2.1 s).1) (16+td+p.length+1) :=
      Eval.call (Evals.cons hdQuery (Evals.cons (Eval.var rfl) (Evals.nil env2))) h3 hd
    have hrCall : Eval p env3 (.call 5 [.var 3,.var 0,.var 5])
        (stateVal (Exec.saturateC g (Exec.eraseC t.2.2 t.2.1 s).1).1) (15+tr+p.length+1) :=
      Eval.call (Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl)
        (Evals.cons (Eval.var rfl) (Evals.nil env3)))) h5 hr
    have hn : Eval p env2 (.isnil (.var 0)) (.nat 0) 2 := Eval.isnil_pair (Eval.var rfl)
    have hpost := Eval.ite_zero (yes := .var 3) hn (Eval.letE hdCall hrCall)
    have hall := Eval.letE hgCall (Eval.letE hfCall hpost)
    have hsource : Exec.saturateC g s=
        ((Exec.saturateC g (Exec.eraseC t.2.2 t.2.1 s).1).1,
          (Exec.movesC n).2+(Exec.findC g s (Exec.movesC n).1).2+(Exec.eraseC t.2.2 t.2.1 s).2+1+
            (Exec.saturateC g (Exec.eraseC t.2.2 t.2.1 s).1).2) := by
      rw [Exec.saturateC]
      split
      · rename_i he
        exact Option.noConfusion (hq.symm.trans he)
      · rename_i t' he
        have heq : t'=t := Option.some.inj (he.symm.trans hq)
        subst t'
        rfl
    have hdPay : td≤saturateFactor p n*(Exec.eraseC t.2.2 t.2.1 s).2 :=
      hD.trans (Nat.mul_le_mul_right _ (by unfold saturateFactor; omega))
    simp only [hsource]
    refine ⟨5+movesTime p n+p.length+1+(10+tf+p.length+1+
      (2+(16+td+p.length+1+(15+tr+p.length+1)+1)+1)+1)+1,?_,?_⟩
    · simpa only [saturateBody,saturateAfterFind,saturateNext] using hall
    · nlinarith
termination_by s.length
decreasing_by assumption

theorem saturateFactor_polynomial (p : Program) (n : Nat) :
    saturateFactor p n≤100000*(p.length+1)*(n+5)^5 := by
  have hm := movesTime_bound p n
  unfold saturateFactor findFactor eligibleFactor eraseFactor memFactor eqBudget
  unfold Arithmetic.scalarCeiling at hm
  ring_nf at hm ⊢
  omega

theorem source_propagation_polynomial (n : Nat) : Exec.polynomial n≤1000*(n+5)^5 := by
  unfold Exec.polynomial Exec.roundBudget Exec.generation
  ring_nf
  omega

theorem saturate_operational_polynomial {n : Nat} (p : Program)
    (h0 : lookup p 0=some memPairBody) (h1 : lookup p 1=some eligibleBody)
    (h2 : lookup p 2=some findBody) (h3 : lookup p 3=some eraseBody)
    (h4 : lookup p 4=some movesBody) (h5 : lookup p 5=some saturateBody)
    (h7 : lookup p 7=some moveTargetsBody) (h8 : lookup p 8=some moveColorsBody)
    (h9 : lookup p 9=some moveOriginsBody)
    (h100 : lookup p 100=some Arithmetic.appendBody) (h101 : lookup p 101=some Arithmetic.rangeBody)
    (g : Exec.EGraph n) (s : Exec.State n) (hs : s.length≤3*n) (he : g.edges.length≤n*n) :
    ∃ ticks, Eval p [edgesVal g,stateVal s,.nat n] saturateBody (stateVal (Exec.saturate g s)) ticks ∧
      ticks≤100000000*(p.length+1)*(n+5)^10 ∧
      Exec.Saturated g (Exec.saturate g s) ∧
      (∀ f, Valid g.graph (Exec.sem (Exec.saturate g s)) f ↔ Valid g.graph (Exec.sem s) f) := by
  obtain ⟨ticks,ht,hT⟩ := saturate_source_execution p h0 h1 h2 h3 h4 h5 h7 h8 h9 h100 h101 g s
  refine ⟨ticks,?_,?_,(Exec.saturate_spec g s).1,(Exec.saturate_spec g s).2.2.2⟩
  · simpa only [Exec.saturateC_result] using ht
  · calc
      ticks≤saturateFactor p n*(Exec.saturateC g s).2 := hT
      _≤(100000*(p.length+1)*(n+5)^5)*(1000*(n+5)^5) :=
        Nat.mul_le_mul (saturateFactor_polynomial p n)
          ((Exec.polynomial_bound g s hs he).trans (source_propagation_polynomial n))
      _=100000000*(p.length+1)*(n+5)^10 := by ring

end SmallDiameterColoring.SIM14.Propagation
