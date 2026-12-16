import SmallDiameterColoring.PhysicalUnionProgram15

namespace SmallDiameterColoring.SIM14.Family15

open Propagation Arithmetic

def idxBody : Expr := .ite (.isnil (.var 1)) (.lit 0)
  (.ite (.bin .eq (.var 0) (.fst (.var 1))) (.lit 0)
    (.bin .add (.call 277 [.var 0,.snd (.var 1)]) (.lit 1)))

def idxTime (p : Program) {n : Nat} (u : Fin n) : List (Fin n) → Nat
  | [] => 6
  | v::vs => if u=v then 11+scalarCost .eq u.val v.val
      else idxTime p u vs+p.length+19+scalarCost .eq u.val v.val+
        scalarCost .add (Sampling.idxOfC u vs).1 1

theorem idx_value_le {n : Nat} (u : Fin n) (xs : List (Fin n)) : (Sampling.idxOfC u xs).1≤xs.length := by
  induction xs with
  | nil => simp [Sampling.idxOfC]
  | cons v vs ih => by_cases h : u=v <;> simp [Sampling.idxOfC,h] <;> omega

theorem idx_body_execution (p : Program) (h277 : lookup p 277=some idxBody)
    {n : Nat} (u : Fin n) (xs : List (Fin n)) :
    Eval p [.nat u.val,vertexListVal xs] idxBody (.nat (Sampling.idxOfC u xs).1) (idxTime p u xs) := by
  induction xs with
  | nil =>
    have hn : Eval p [.nat u.val,vertexListVal ([] : List (Fin n))] (.isnil (.var 1)) (.nat 1) 3 :=
      Eval.isnil_nil (Eval.var rfl)
    have hall := Eval.ite_pos (no := .ite (.bin .eq (.var 0) (.fst (.var 1))) (.lit 0)
      (.bin .add (.call 277 [.var 0,.snd (.var 1)]) (.lit 1)))
      (by decide : (1:Nat)≠0) hn (Eval.lit (p := p) _ 0)
    simpa [idxBody,idxTime,Sampling.idxOfC,Nat.size_one] using hall
  | cons v vs ih =>
    let env := [Value.nat u.val,vertexListVal (v::vs)]
    have hn : Eval p env (.isnil (.var 1)) (.nat 0) 3 := Eval.isnil_pair (Eval.var rfl)
    have heq : Eval p env (.bin .eq (.var 0) (.fst (.var 1))) (.nat (evalOp .eq u.val v.val))
        (4+scalarCost .eq u.val v.val) := Eval.bin .eq (Eval.var rfl) (Eval.fst (Eval.var rfl))
    by_cases hh : u=v
    · rw [show evalOp .eq u.val v.val=1 by simp [evalOp,hh]] at heq
      have finish := Eval.ite_pos (no := .bin .add (.call 277 [.var 0,.snd (.var 1)]) (.lit 1))
        (by decide : (1:Nat)≠0) heq (Eval.lit (p := p) env 0)
      have hall := Eval.ite_zero (yes := .lit 0) hn finish
      convert hall using 1 <;> simp [idxBody,idxTime,Sampling.idxOfC,hh,env,Nat.size_one] <;> omega
    · have hne : u.val≠v.val := by intro he; exact hh (Fin.ext he)
      rw [show evalOp .eq u.val v.val=0 by simp [evalOp,hne]] at heq
      have args : Evals p env [.var 0,.snd (.var 1)] [.nat u.val,vertexListVal vs] 7 :=
        Evals.cons (Eval.var rfl) (Evals.cons (Eval.snd (Eval.var rfl)) (Evals.nil _))
      have rec := Eval.call args h277 ih
      have add := Eval.bin BinOp.add rec (Eval.lit (p := p) env 1)
      have finish := Eval.ite_zero (yes := .lit 0) heq add
      have hall := Eval.ite_zero (yes := .lit 0) hn finish
      convert hall using 1 <;> simp [idxBody,idxTime,Sampling.idxOfC,hh,env,evalOp,Nat.size_one] <;> ring

def idxFactor (p : Program) (n length : Nat) := p.length+50+2*scalarCeiling (n+length)

theorem idxTime_source_bound (p : Program) {n : Nat} (u : Fin n) (xs : List (Fin n)) :
    idxTime p u xs ≤ idxFactor p n xs.length*(Sampling.idxOfC u xs).2 := by
  induction xs with
  | nil => simp [idxTime,Sampling.idxOfC,idxFactor]; omega
  | cons v vs ih =>
    have he : scalarCost .eq u.val v.val≤scalarCeiling (n+(v::vs).length) := by
      apply scalarCost_bound BinOp.eq u.val v.val (n+(v::vs).length+2)
      · omega
      · omega
      · simp only [evalOp]; split <;> omega
    have hi := idx_value_le u vs
    have ha : scalarCost .add (Sampling.idxOfC u vs).1 1≤scalarCeiling (n+(v::vs).length) := by
      apply scalarCost_bound BinOp.add (Sampling.idxOfC u vs).1 1 (n+(v::vs).length+2) <;> (try simp only [evalOp]) <;> simp only [List.length_cons] <;> omega
    have hm : idxFactor p n vs.length ≤ idxFactor p n (v::vs).length := by
      unfold idxFactor
      have h := scalarCeiling_mono (n+vs.length) (n+(v::vs).length) (by simp)
      omega
    have ih' := ih.trans (Nat.mul_le_mul_right (Sampling.idxOfC u vs).2 hm)
    by_cases hh : u=v
    · subst u
      simp only [idxTime,Sampling.idxOfC,if_pos,if_true]
      unfold idxFactor; omega
    · simp only [idxTime,Sampling.idxOfC,hh,if_false]
      unfold idxFactor at *
      nlinarith

def listField (i j : Nat) : Expr :=
  .fst ((List.replicate j ()).foldl (fun e _ => .snd e) (.var i))

def affineFinish : Expr := .bin .lt
  (.bin .mod (.bin .add (.bin .mul (listField 2 2) (.bin .mod (.var 0) (listField 2 1))) (listField 2 3)) (listField 2 1))
  (listField 2 4)
def affineTestBody : Expr := .letE (.call 277 [.var 0,listField 1 0]) affineFinish
def sampleScanBody : Expr := filterLoopBody 278 279
def sampleBody : Expr := .call 278 [.var 1,exprList [.var 0,.var 2,.fst (.var 3),.snd (.var 3),.var 4]]

def affineTest {n : Nat} (labels : List (Fin n)) (p : Nat) (hp : 0<p) (seed : Sampling.Seed p) (cut : Nat)
    (v : Fin n) : Costed.Run Bool :=
  let q := Sampling.idxOfC v labels
  (decide ((Sampling.affine hp seed ⟨q.1%p,Nat.mod_lt _ hp⟩).val<cut),q.2+7)

def thresholdCost (p cut : Nat) := 1+(p+cut.size+3)^3
def affineFactor (P : Program) (n labels p cut : Nat) :=
  idxFactor P n labels+4*scalarCeiling (labels+p*p+p+3)+thresholdCost p cut+P.length+100
def sampleFactor (P : Program) (n labels p cut : Nat) := loopFactor P (affineFactor P n labels p cut)+P.length+31

theorem threshold_cost_bound (x p cut : Nat) (hx : x≤p) : scalarCost .lt x cut≤thresholdCost p cut := by
  have hs : x.size≤x := Nat.size_le.mpr (Nat.lt_two_pow_self (n := x))
  have hr : (evalOp .lt x cut).size≤1 := by by_cases h : x<cut <;> simp [evalOp,h]
  have ht : x.size+cut.size+(evalOp .lt x cut).size+1≤p+cut.size+3 := by omega
  unfold scalarCost thresholdCost
  exact Nat.add_le_add_left (Nat.pow_le_pow_left ht 3) 1

theorem affine_test_body_execution (P : Program) (h277 : lookup P 277=some idxBody)
    {n : Nat} (labels : List (Fin n)) (p : Nat) (hp : 0<p) (seed : Sampling.Seed p) (cut : Nat) (v : Fin n) :
    BoundedRun P [.nat v.val,listVal [vertexListVal labels,.nat p,.nat seed.1.val,.nat seed.2.val,.nat cut]]
      affineTestBody (boolVal (affineTest labels p hp seed cut v).1)
      (affineFactor P n labels.length p cut*(affineTest labels p hp seed cut v).2) := by
  let q := (Sampling.idxOfC v labels).1
  let x := q%p
  let y := seed.1.val*x
  let z := y+seed.2.val
  let env0 := [Value.nat v.val,listVal [vertexListVal labels,.nat p,.nat seed.1.val,.nat seed.2.val,.nat cut]]
  let env1 := Value.nat q::env0
  have hi := idx_body_execution P h277 v labels
  have args : Evals P env0 [.var 0,listField 1 0] [.nat v.val,vertexListVal labels] 7 :=
    Evals.cons (Eval.var rfl) (Evals.cons (Eval.fst (Eval.var rfl)) (Evals.nil _))
  have runI := Eval.call args h277 hi
  have op1 : Eval P env1 (.bin .mod (.var 0) (listField 2 1)) (.nat x) (6+scalarCost .mod q p) := by
    simpa only [evalOp] using Eval.bin BinOp.mod (Eval.var (p := P) (env := env1) (i := 0) rfl)
      (Eval.fst (Eval.snd (Eval.var (p := P) (env := env1) (i := 2) rfl)))
  have op2 := Eval.bin BinOp.mul (Eval.fst (Eval.snd (Eval.snd (Eval.var (p := P) (env := env1) (i := 2) rfl)))) op1
  simp only [evalOp] at op2
  have op3 := Eval.bin BinOp.add op2 (Eval.fst (Eval.snd (Eval.snd (Eval.snd (Eval.var (p := P) (env := env1) (i := 2) rfl)))))
  simp only [evalOp] at op3
  have op4 := Eval.bin BinOp.mod op3 (Eval.fst (Eval.snd (Eval.var (p := P) (env := env1) (i := 2) rfl)))
  simp only [evalOp] at op4
  have op5 := Eval.bin BinOp.lt op4
    (Eval.fst (Eval.snd (Eval.snd (Eval.snd (Eval.snd (Eval.var (p := P) (env := env1) (i := 2) rfl))))))
  have hout : .nat (evalOp .lt (z%p) cut)=boolVal (decide (z%p<cut)) := by simp [evalOp,boolVal]
  change Eval P env1 _ (.nat (evalOp .lt (z%p) cut)) _ at op5
  rw [hout] at op5
  have hall := Eval.letE runI op5
  have hq := idx_value_le v labels
  have hx : x<p := Nat.mod_lt _ hp
  have hy : y≤p*p := Nat.mul_le_mul (Nat.le_of_lt seed.1.isLt) (Nat.le_of_lt hx)
  have hz : z≤p*p+p := by dsimp [z]; have hd := seed.2.isLt; omega
  have hmod : z%p<p := Nat.mod_lt _ hp
  have h1 : scalarCost .mod q p≤scalarCeiling (labels.length+p*p+p+3) := by
    apply scalarCost_bound BinOp.mod q p (labels.length+p*p+p+5) <;> (try simp only [evalOp]) <;> omega
  have h2 : scalarCost .mul seed.1.val x≤scalarCeiling (labels.length+p*p+p+3) := by
    apply scalarCost_bound BinOp.mul seed.1.val x (labels.length+p*p+p+5)
    · have hb := seed.1.isLt; omega
    · omega
    · change y≤_; omega
  have h3 : scalarCost .add y seed.2.val≤scalarCeiling (labels.length+p*p+p+3) := by
    apply scalarCost_bound BinOp.add y seed.2.val (labels.length+p*p+p+5)
    · omega
    · have hd := seed.2.isLt; omega
    · change z≤_; omega
  have h4 : scalarCost .mod z p≤scalarCeiling (labels.length+p*p+p+3) := by
    apply scalarCost_bound BinOp.mod z p (labels.length+p*p+p+5) <;> (try simp only [evalOp]) <;> omega
  have h5 := threshold_cost_bound (z%p) p cut (Nat.le_of_lt hmod)
  have hI := idxTime_source_bound P v labels
  refine ⟨7+idxTime P v labels+P.length+1+
    (32+scalarCost .mod q p+scalarCost .mul seed.1.val x+scalarCost .add y seed.2.val+
      scalarCost .mod z p+scalarCost .lt (z%p) cut)+1,?_,?_⟩
  · convert hall using 1 <;> simp [affineTestBody,affineFinish,listField,affineTest,Sampling.affine,env0,env1,q,x,y,z] <;> ring
  · unfold affineFactor affineTest
    nlinarith

theorem sample_source {n : Nat} (labels vertices : List (Fin n)) (p : Nat) (hp : 0<p)
    (seed : Sampling.Seed p) (cut : Nat) :
    Sampling.sampleC labels vertices p hp seed cut=Costed.filterM (affineTest labels p hp seed cut) vertices := rfl

theorem sample_body_execution (P : Program) (h277 : lookup P 277=some idxBody)
    (h278 : lookup P 278=some sampleScanBody) (h279 : lookup P 279=some affineTestBody)
    {n : Nat} (labels vertices : List (Fin n)) (p : Nat) (hp : 0<p) (seed : Sampling.Seed p) (cut : Nat) :
    BoundedRun P [vertexListVal labels,vertexListVal vertices,.nat p,.pair (.nat seed.1.val) (.nat seed.2.val),.nat cut]
      sampleBody (vertexListVal (Sampling.sampleC labels vertices p hp seed cut).1)
      (sampleFactor P n labels.length p cut*(Sampling.sampleC labels vertices p hp seed cut).2) := by
  let ctx := listVal [vertexListVal labels,.nat p,.nat seed.1.val,.nat seed.2.val,.nat cut]
  obtain ⟨t,ht,hT⟩ := filter_loop_execution P 278 279 affineTestBody h278 h279
    (fun v : Fin n => Value.nat v.val) (affineTest labels p hp seed cut) vertices ctx
    (affineFactor P n labels.length p cut) (by intro v hv; exact affine_test_body_execution P h277 labels p hp seed cut v)
  let env := [vertexListVal labels,vertexListVal vertices,Value.nat p,Value.pair (.nat seed.1.val) (.nat seed.2.val),Value.nat cut]
  have args : Evals P env [.var 1,exprList [.var 0,.var 2,.fst (.var 3),.snd (.var 3),.var 4]]
      [vertexListVal vertices,ctx] 30 :=
    Evals.cons (Eval.var rfl) (Evals.cons (Eval.pair (Eval.var rfl) (Eval.pair (Eval.var rfl)
      (Eval.pair (Eval.fst (Eval.var rfl)) (Eval.pair (Eval.snd (Eval.var rfl))
        (Eval.pair (Eval.var rfl) (Eval.nil _)))))) (Evals.nil _))
  have hall := Eval.call args h278 ht
  refine ⟨30+t+P.length+1,?_,?_⟩
  · simpa only [sampleBody,sample_source,vertexListVal,ctx,env] using hall
  · have hpos : 1≤(Sampling.sampleC labels vertices p hp seed cut).2 := by
      rw [sample_source]
      cases vertices <;> simp only [Costed.filterM,Costed.filterMapM] <;> omega
    have hOver := Nat.mul_le_mul_left (P.length+31) hpos
    unfold sampleFactor
    rw [sample_source] at *
    nlinarith

end SmallDiameterColoring.SIM14.Family15
