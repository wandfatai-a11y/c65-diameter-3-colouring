import SmallDiameterColoring.C65GainShadowRAM20

namespace SmallDiameterColoring.D3C65.Gain.Physical20
open Exec SIM14 SIM14.Propagation SIM14.Catalog20 Physical19
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

def preferredTotalBody20 : Expr :=
  .letE (.call 9602 [.var 0,.var 1,.var 2])
    (.ite (.isnil (.var 0)) (tripleExpr20 (0,1,2)) (.fst (.var 0)))

def gainSupportProgram20 : Program := shadowProgram20++[(9607,preferredTotalBody20)]

theorem preferred_total_execution20 {n : Nat} (s : Flat19 n)
    (bound : ∀x∈s.tables,x.1≤3*n+3 ∧ x.2≤3*n+3) (u v : Fin n) :
    ∃ticks,Eval gainSupportProgram20 [.nat u.val,.nat v.val,pairsVal s.tables] preferredTotalBody20
      (tripleValue20 (tripleOf20 (Phase18.preferred18 (decode19 s) u v))) ticks ∧
      ticks≤3000000000*(n+3)^3*(s.tables.length+1) := by
  let p:=gainSupportProgram20
  let extra:=[(9604,shadowHeadBody20),(9605,shadowScanBody20),(9606,shadowBody20),(9607,preferredTotalBody20)]
  have codeEq : supportProgram20++extra=p := by simp only [p,gainSupportProgram20,shadowProgram20,shadowExtra20,extra,List.append_assoc,List.cons_append,List.nil_append]
  obtain ⟨ta,found,aCost⟩:=preferred_execution20 s bound u v
  obtain ⟨tf,find,fCost⟩:=eval_append20 extra found
  rw [codeEq] at find fCost
  let env0:=[Value.nat u.val,.nat v.val,pairsVal s.tables]
  let env1:=matchingValue20 (matching20 s u v)::env0
  have args : Evals p env0 [.var 0,.var 1,.var 2] [.nat u.val,.nat v.val,pairsVal s.tables] 10 :=
    Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl) (Evals.nil _)))
  have call:=Eval.call args (show lookup p 9602=some preferredBody20 from rfl) find
  have rest : ∃tr,Eval p env1 (.ite (.isnil (.var 0)) (tripleExpr20 (0,1,2)) (.fst (.var 0)))
      (tripleValue20 (preferredWords20 s u v)) tr ∧ tr≤12 := by
    cases h:matching20 s u v with
    | none =>
      have test : Eval p env1 (.isnil (.var 0)) (.nat 1) 2 := by
        simpa only [env1,h,matchingValue20] using Eval.isnil_nil (Eval.var (p:=p) (env:=[Value.nil]++env0) (i:=0) rfl)
      have literal:=triple_literal_execution20 p env1 (0,1,2)
      have size2 : (2:Nat).size=2 := by change Nat.size (Nat.bit false 1)=2;rw [Nat.size_bit (by decide),Nat.size_one]
      have timeId : tripleTime20 (0,1,2)=8 := by
        change (0:Nat).size+(1:Nat).size+(2:Nat).size+5=8
        rw [Nat.size_zero,Nat.size_one,size2]
      have run:=Eval.ite_pos (no:=.fst (.var 0)) (by decide : (1:Nat)≠0) test literal
      refine ⟨12,?_,le_rfl⟩
      simpa only [preferredWords20,h,Option.getD_none,timeId,Nat.size_one] using run
    | some t =>
      have test : Eval p env1 (.isnil (.var 0)) (.nat 0) 2 := by
        simpa only [env1,h,matchingValue20] using Eval.isnil_pair (Eval.var (p:=p) (env:=[Value.pair (tripleValue20 t) .nil]++env0) (i:=0) rfl)
      have returned : Eval p env1 (.fst (.var 0)) (tripleValue20 t) 2 := by
        simpa only [env1,h,matchingValue20] using Eval.fst (Eval.var (p:=p) (env:=[Value.pair (tripleValue20 t) .nil]++env0) (i:=0) rfl)
      refine ⟨5,?_,by omega⟩
      simpa only [preferredWords20,h,Option.getD_some] using Eval.ite_zero (yes:=tripleExpr20 (0,1,2)) test returned
  obtain ⟨tr,rest,rCost⟩:=rest
  have run:=Eval.letE call rest
  refine ⟨10+tf+p.length+1+tr+1,?_,?_⟩
  · simpa only [preferredTotalBody20,preferred_source20] using run
  · have plen : p.length=25:=rfl
    rw [plen] at fCost ⊢
    have paid:=fCost.trans (Nat.mul_le_mul_left 26 aCost)
    have power : 1≤(n+3)^3:=Nat.one_le_pow _ _ (by omega)
    have unit:=Nat.mul_le_mul_right (s.tables.length+1) power
    simp only [Nat.one_mul] at unit
    nlinarith

end SmallDiameterColoring.D3C65.Gain.Physical20
