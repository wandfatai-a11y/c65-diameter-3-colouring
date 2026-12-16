import SmallDiameterColoring.CandidatesProgram15
import SmallDiameterColoring.FamilyConstructionCost09

namespace SmallDiameterColoring.SIM14.Family15

open Propagation Arithmetic

def vertexListVal {n : Nat} (xs : List (Fin n)) : Value := listVal (xs.map fun v => .nat v.val)

def memberBody : Expr := .ite (.isnil (.var 1)) (.lit 0)
  (.ite (.bin .eq (.var 0) (.fst (.var 1))) (.lit 1) (.call 273 [.var 0,.snd (.var 1)]))

def memberTime (p : Program) {n : Nat} (u : Fin n) : List (Fin n) → Nat
  | [] => 6
  | v::vs => if u=v then 12+scalarCost .eq u.val v.val
      else memberTime p u vs+p.length+17+scalarCost .eq u.val v.val

def memberFactor (p : Program) (n : Nat) := p.length+30+scalarCeiling n

theorem member_body_execution (p : Program) (h273 : lookup p 273=some memberBody)
    {n : Nat} (u : Fin n) (xs : List (Fin n)) :
    Eval p [.nat u.val,vertexListVal xs] memberBody (boolVal (Exec.memC u xs).1) (memberTime p u xs) := by
  induction xs with
  | nil =>
    have hn : Eval p [.nat u.val,vertexListVal ([] : List (Fin n))] (.isnil (.var 1)) (.nat 1) 3 :=
      Eval.isnil_nil (Eval.var rfl)
    have hall := Eval.ite_pos (no := .ite (.bin .eq (.var 0) (.fst (.var 1))) (.lit 1)
      (.call 273 [.var 0,.snd (.var 1)])) (by decide : (1:Nat)≠0) hn (Eval.lit (p := p) _ 0)
    simpa [memberBody,memberTime,Exec.memC,boolVal,Nat.size_one] using hall
  | cons v vs ih =>
    let env := [Value.nat u.val,vertexListVal (v::vs)]
    have hn : Eval p env (.isnil (.var 1)) (.nat 0) 3 := Eval.isnil_pair (Eval.var rfl)
    have heq : Eval p env (.bin .eq (.var 0) (.fst (.var 1))) (.nat (evalOp .eq u.val v.val))
        (4+scalarCost .eq u.val v.val) := Eval.bin .eq (Eval.var rfl) (Eval.fst (Eval.var rfl))
    by_cases hh : u=v
    · have he : evalOp .eq u.val v.val=1 := by simp [evalOp,hh]
      rw [he] at heq
      have finish := Eval.ite_pos (no := .call 273 [.var 0,.snd (.var 1)])
        (by decide : (1:Nat)≠0) heq (Eval.lit (p := p) env 1)
      have hall := Eval.ite_zero (yes := .lit 0) hn finish
      convert hall using 1 <;> simp [memberBody,memberTime,Exec.memC,hh,boolVal,Nat.size_one,env] <;> omega
    · have hne : u.val≠v.val := by intro he; exact hh (Fin.ext he)
      rw [show evalOp .eq u.val v.val=0 by simp [evalOp,hne]] at heq
      have args : Evals p env [.var 0,.snd (.var 1)] [.nat u.val,vertexListVal vs] 7 :=
        Evals.cons (Eval.var rfl) (Evals.cons (Eval.snd (Eval.var rfl)) (Evals.nil _))
      have rec := Eval.call args h273 ih
      have finish := Eval.ite_zero (yes := .lit 1) heq rec
      have hall := Eval.ite_zero (yes := .lit 0) hn finish
      convert hall using 1 <;> simp [memberBody,memberTime,Exec.memC,hh,boolVal,env] <;> ring

theorem memberTime_source_bound (p : Program) {n : Nat} (u : Fin n) (xs : List (Fin n)) :
    memberTime p u xs≤memberFactor p n*(Exec.memC u xs).2 := by
  induction xs with
  | nil => simp [memberTime,Exec.memC,memberFactor]; omega
  | cons v vs ih =>
    have he : scalarCost .eq u.val v.val≤scalarCeiling n := by
      apply scalarCost_bound BinOp.eq u.val v.val (n+2)
      · omega
      · omega
      · simp only [evalOp]; split <;> omega
    by_cases hh : u=v
    · subst u
      simp only [memberTime,Exec.memC,if_pos,if_true,Nat.mul_one]
      unfold memberFactor; omega
    · simp only [memberTime,Exec.memC,hh,if_false]
      unfold memberFactor at *
      nlinarith

def unionMemberFinish : Expr := .ite (.var 1) (.lit 1) (.var 0)
def unionMemberBody : Expr := .letE (.call 273 [.var 0,.fst (.var 1)])
  (.letE (.call 273 [.var 1,.snd (.var 2)]) unionMemberFinish)
def unionScanBody : Expr := filterLoopBody 274 275
def physicalUnionBody : Expr := .letE (.call 101 [.var 2])
  (.call 274 [.var 0,.pair (.var 1) (.var 2)])

def unionTest {n : Nat} (left right : List (Fin n)) (v : Fin n) : Costed.Run Bool :=
  let l := Exec.memC v left
  let r := Exec.memC v right
  (l.1||r.1,l.2+r.2+1)

def unionMemberFactor (p : Program) (n : Nat) := memberFactor p n+2*p.length+26
def unionFactor (p : Program) (n : Nat) := rangeTime p n+loopFactor p (unionMemberFactor p n)+2*p.length+18

theorem union_member_execution (p : Program) (h273 : lookup p 273=some memberBody)
    {n : Nat} (left right : List (Fin n)) (v : Fin n) :
    BoundedRun p [.nat v.val,.pair (vertexListVal left) (vertexListVal right)] unionMemberBody
      (boolVal (unionTest left right v).1) (unionMemberFactor p n*(unionTest left right v).2) := by
  have hl := member_body_execution p h273 v left
  have hr := member_body_execution p h273 v right
  let env0 := [Value.nat v.val,Value.pair (vertexListVal left) (vertexListVal right)]
  let env1 := boolVal (Exec.memC v left).1::env0
  let env2 := boolVal (Exec.memC v right).1::env1
  have argsL : Evals p env0 [.var 0,.fst (.var 1)] [.nat v.val,vertexListVal left] 7 :=
    Evals.cons (Eval.var rfl) (Evals.cons (Eval.fst (Eval.var rfl)) (Evals.nil _))
  have runL := Eval.call argsL h273 hl
  have argsR : Evals p env1 [.var 1,.snd (.var 2)] [.nat v.val,vertexListVal right] 9 :=
    Evals.cons (Eval.var rfl) (Evals.cons (Eval.snd (Eval.var rfl)) (Evals.nil _))
  have runR := Eval.call argsR h273 hr
  have finish : BoundedRun p env2 unionMemberFinish
      (boolVal ((Exec.memC v left).1||(Exec.memC v right).1)) 6 := by
    cases hleft : (Exec.memC v left).1 with
    | false =>
      have hf : Eval p env2 (.var 1) (.nat 0) 2 := by simpa [env2,env1,hleft,boolVal] using (Eval.var (p := p) (env := env2) (i := 1) rfl)
      have h := Eval.ite_zero (yes := .lit 1) hf (Eval.var (p := p) (env := env2) (i := 0) rfl)
      refine ⟨4,?_,by omega⟩
      simpa only [unionMemberFinish,hleft,Bool.false_or,env2,env1] using h
    | true =>
      have hf : Eval p env2 (.var 1) (.nat 1) 2 := by simpa [env2,env1,hleft,boolVal] using (Eval.var (p := p) (env := env2) (i := 1) rfl)
      have h := Eval.ite_pos (no := .var 0) (by decide : (1:Nat)≠0) hf (Eval.lit (p := p) env2 1)
      refine ⟨6,?_,le_rfl⟩
      simpa only [unionMemberFinish,hleft,Bool.true_or,boolVal,ite_true,Nat.size_one] using h
  obtain ⟨tf,hf,hF⟩ := finish
  have hall := Eval.letE runL (Eval.letE runR hf)
  refine ⟨7+memberTime p v left+p.length+1+(9+memberTime p v right+p.length+1+tf+1)+1,?_,?_⟩
  · simpa only [unionMemberBody,unionTest,env0,env1,env2] using hall
  · have hL := memberTime_source_bound p v left
    have hR := memberTime_source_bound p v right
    unfold unionMemberFactor unionTest
    nlinarith

theorem physical_union_source (left right : List (Fin n)) :
    Sampling.physicalUnionC left right=
      ((Costed.filterM (unionTest left right) (List.finRange n)).1,
       n+1+(Costed.filterM (unionTest left right) (List.finRange n)).2+1) := by
  simp only [Sampling.physicalUnionC,(Exec.ofFnC_spec _).1,(Exec.ofFnC_spec _).2,unionTest]
  rfl

theorem physical_union_body_execution (p : Program) (h100 : lookup p 100=some appendBody)
    (h101 : lookup p 101=some rangeBody) (h273 : lookup p 273=some memberBody)
    (h274 : lookup p 274=some unionScanBody) (h275 : lookup p 275=some unionMemberBody)
    {n : Nat} (left right : List (Fin n)) :
    BoundedRun p [vertexListVal left,vertexListVal right,.nat n] physicalUnionBody
      (vertexListVal (Sampling.physicalUnionC left right).1)
      (unionFactor p n*(Sampling.physicalUnionC left right).2) := by
  obtain ⟨tf,hf,hF⟩ := filter_loop_execution p 274 275 unionMemberBody h274 h275
    (fun v : Fin n => Value.nat v.val) (unionTest left right) (List.finRange n)
    (.pair (vertexListVal left) (vertexListVal right)) (unionMemberFactor p n)
    (by intro v hv; exact union_member_execution p h273 left right v)
  have hv : listVal ((List.finRange n).map fun v => Value.nat v.val)=natsVal (List.range n) := by
    have h := congrArg natsVal (List.map_coe_finRange n)
    simpa only [natsVal,List.map_map,Function.comp_def] using h
  rw [hv] at hf
  let env0 := [vertexListVal left,vertexListVal right,.nat n]
  let env1 := natsVal (List.range n)::env0
  have argsR : Evals p env0 [.var 2] [.nat n] 5 := Evals.cons (Eval.var rfl) (Evals.nil _)
  have runR := Eval.call argsR h101 (range_body_execution p h100 h101 n)
  have argsF : Evals p env1 [.var 0,.pair (.var 1) (.var 2)]
      [natsVal (List.range n),.pair (vertexListVal left) (vertexListVal right)] 10 :=
    Evals.cons (Eval.var rfl) (Evals.cons (Eval.pair (Eval.var rfl) (Eval.var rfl)) (Evals.nil _))
  have runF := Eval.call argsF h274 hf
  have hall := Eval.letE runR runF
  refine ⟨5+rangeTime p n+p.length+1+(10+tf+p.length+1)+1,?_,?_⟩
  · simpa only [physicalUnionBody,physical_union_source,vertexListVal,env0,env1] using hall
  · have hsource := physical_union_source left right
    rw [hsource]
    unfold unionFactor
    nlinarith

theorem unionFactor_polynomial (p : Program) (n : Nat) :
    unionFactor p n≤1000000*(p.length+1)*(n+5)^5 := by
  have hr := rangeTime_bound p n
  unfold unionFactor unionMemberFactor memberFactor loopFactor
  unfold scalarCeiling at hr ⊢
  ring_nf at hr ⊢
  omega

end SmallDiameterColoring.SIM14.Family15
