import SmallDiameterColoring.C65SamplingForest19
import SmallDiameterColoring.C65SamplingBudgetComposition19

namespace SmallDiameterColoring.D3C65.SamplingRAM20
open Exec D3 SIM14 SIM14.Propagation SIM14.Arithmetic SIM14.Family15 SamplingCost19
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

theorem pair_counter_dominates20 {n m : Nat} (q : Fin n × Fin m) (xs : List (Fin n × Fin m)) :
    (memC q xs).2≤(pairMem19 q xs).2 := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [memC,pairMem19,pair_eq_value19]
    by_cases h:q=x <;> simp only [h,decide_true,decide_false] <;> simp only [Bool.false_eq_true,not_false_eq_true,ite_false,ite_true]
    · omega
    · omega

theorem pair_counter_positive20 {n m : Nat} (q : Fin n × Fin m) (xs : List (Fin n × Fin m)) :
    1≤(pairMem19 q xs).2 := by
  cases xs with
  | nil => rfl
  | cons x xs => simp only [pairMem19]; split <;> omega

theorem color_query20 {n : Nat} (P : Program) (h0:lookup P 0=some memPairBody)
    (s : State n) (u : Fin n) (c : Color) (env : List Value) (i j : Nat)
    (hu:env[i]?=some (.nat u.val)) (hs:env[j]?=some (stateVal s)) :
    BoundedRun P env (.call 0 [.pair (.var i) (.lit c.val),.var j])
      (boolVal (pairMem19 (u,c) s).1)
      (memFactor P (n+6)*(pairMem19 (u,c) s).2+P.length+i+j+20) := by
  obtain ⟨t,ht,hT⟩:=stateQuery_execution P h0 (s.map indexPair) u.val c.val (n+6)
    (by have:=u.isLt;omega) (by have:=c.isLt;omega)
    (by intro x hx;obtain ⟨v,hv,rfl⟩:=List.mem_map.mp hx;have:=v.1.isLt;have:=v.2.isLt;dsimp [indexPair];omega)
    env i j hu hs
  change Eval P env _ (boolVal (memC (indexPair (u,c)) (s.map indexPair)).1) t at ht
  rw [memC_indexPair] at ht
  rw [show (u.val,c.val)=indexPair (u,c) from rfl,memC_indexPair] at hT
  have same : (memC (u,c) s).1=(pairMem19 (u,c) s).1 := by
    apply Bool.eq_iff_iff.mpr
    simp only [memC_result,pair_mem_value19,decide_eq_true_eq]
  rw [same] at ht
  have scalar:c.val.size≤2 := by fin_cases c <;> norm_num
  have paid:=Nat.mul_le_mul_left (memFactor P (n+6)) (pair_counter_dominates20 (u,c) s)
  refine ⟨t,?_,by omega⟩
  exact ht

theorem and_eval20 {P : Program} {env : List Value} {a b : Expr} {x y : Bool} {A B : Nat}
    (ha:BoundedRun P env a (boolVal x) A) (hb:BoundedRun P env b (boolVal y) B) :
    BoundedRun P env (andExpr a b) (boolVal (x&&y)) (A+B+3) := by
  obtain ⟨ta,ha,hA⟩:=ha
  obtain ⟨tb,hb,hB⟩:=hb
  cases x with
  | false => exact ⟨_,Eval.ite_zero (yes:=b) ha (Eval.lit env 0),by simp;omega⟩
  | true => exact ⟨_,Eval.ite_pos (no:=.lit 0) (by decide) ha hb,by simp;omega⟩

def ternaryFactor20 (P : Program) (n : Nat) : Nat := memFactor P (n+6)+P.length+100

theorem ternary_eval20 {n : Nat} (P : Program) (h0:lookup P 0=some memPairBody)
    (s : State n) (u : Fin n) :
    BoundedRun P [stateVal s,.nat u.val] Ordinary19.ternaryBody19
      (boolVal (ternary19 s u).1) (ternaryFactor20 P n*(ternary19 s u).2) := by
  let a:=(pairMem19 (u,(0:Color)) s).1
  let b:=(pairMem19 (u,(1:Color)) s).1
  let c:=(pairMem19 (u,(2:Color)) s).1
  let env0:=[stateVal s,.nat u.val]
  let envA:=boolVal a::env0
  let envB:=boolVal b::envA
  let envC:=boolVal c::envB
  obtain ⟨ta,ha,hA⟩:=color_query20 P h0 s u 0 env0 1 0 rfl rfl
  obtain ⟨tb,hb,hB⟩:=color_query20 P h0 s u 1 envA 2 1 rfl rfl
  obtain ⟨tc,hc,hC⟩:=color_query20 P h0 s u 2 envB 3 2 rfl rfl
  have va:BoundedRun P envC (.var 2) (boolVal a) 3 := ⟨_,Eval.var rfl,le_rfl⟩
  have vb:BoundedRun P envC (.var 1) (boolVal b) 2 := ⟨_,Eval.var rfl,le_rfl⟩
  have vc:BoundedRun P envC (.var 0) (boolVal c) 1 := ⟨_,Eval.var rfl,le_rfl⟩
  obtain ⟨td,hd,hD⟩:=and_eval20 va (and_eval20 vb vc)
  refine ⟨ta+(tb+(tc+td+1)+1)+1,?_,?_⟩
  · simpa only [Ordinary19.ternaryBody19,ternary19,a,b,c,Bool.and_assoc] using Eval.letE ha (Eval.letE hb (Eval.letE hc hd))
  · unfold ternaryFactor20 ternary19
    dsimp only
    nlinarith

def ternaryAdapter20 : Expr := .call 9400 [.var 1,.var 0]
def ternaryScan20 : Expr := filterLoopBody 9402 9401
def ternariesBody20 : Expr := .letE (.call 101 [.var 1]) (.call 9402 [.var 0,.var 1])
def adapterFactor20 (P : Program) (n : Nat) : Nat := ternaryFactor20 P n+P.length+10
def ternariesFactor20 (P : Program) (n : Nat) : Nat :=
  rangeTime P n+loopFactor P (adapterFactor20 P n)+2*P.length+20

theorem ternary_adapter_eval20 {n : Nat} (P : Program) (h0:lookup P 0=some memPairBody)
    (h9400:lookup P 9400=some Ordinary19.ternaryBody19) (s : State n) (v : Fin n) :
    BoundedRun P [.nat v.val,stateVal s] ternaryAdapter20 (boolVal (ternary19 s v).1)
      (adapterFactor20 P n*(ternary19 s v).2) := by
  obtain ⟨t,ht,hT⟩:=ternary_eval20 P h0 s v
  have args:Evals P [.nat v.val,stateVal s] [.var 1,.var 0] [stateVal s,.nat v.val] 6 :=
    Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl) (Evals.nil _))
  have positive:1≤(ternary19 s v).2 := by unfold ternary19;dsimp only;omega
  refine ⟨6+t+P.length+1,Eval.call args h9400 ht,?_⟩
  unfold adapterFactor20
  nlinarith

theorem ternaries_eval20 {n : Nat} (P : Program) (h0:lookup P 0=some memPairBody)
    (h100:lookup P 100=some appendBody) (h101:lookup P 101=some rangeBody)
    (h9400:lookup P 9400=some Ordinary19.ternaryBody19) (h9401:lookup P 9401=some ternaryAdapter20)
    (h9402:lookup P 9402=some ternaryScan20) (s : State n) :
    BoundedRun P [stateVal s,.nat n] ternariesBody20
      (vertexListVal (ternaries19 s).1) (ternariesFactor20 P n*(ternaries19 s).2) := by
  let vs:=List.finRange n
  obtain ⟨tf,hf,hF⟩:=filter_loop_execution P 9402 9401 ternaryAdapter20 h9402 h9401
    (fun v:Fin n => Value.nat v.val) (ternary19 s) vs (stateVal s) (adapterFactor20 P n)
    (by intro v hv;exact ternary_adapter_eval20 P h0 h9400 s v)
  have range:=range_body_execution P h100 h101 n
  have eq:vs.map (fun v => Value.nat v.val)=(List.range n).map Value.nat := by
    simpa only [List.map_map,Function.comp_def] using congrArg (List.map Value.nat) (List.map_coe_finRange n)
  rw [←eq] at range
  have ar:Evals P [stateVal s,.nat n] [.var 1] [.nat n] 4 := Evals.cons (Eval.var rfl) (Evals.nil _)
  have runRange:=Eval.call ar h101 range
  have af:Evals P [vertexListVal vs,stateVal s,.nat n] [.var 0,.var 1] [vertexListVal vs,stateVal s] 6 :=
    Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl) (Evals.nil _))
  have runFilter:=Eval.call af h9402 hf
  refine ⟨rangeTime P n+tf+2*P.length+13,?_,?_⟩
  · convert Eval.letE runRange runFilter using 1 <;> (try simp only [ternariesBody20,ternaries19,rangeFin19,vertexListVal,vs]) <;> first | rfl | ring
  · have factor:loopFactor P (adapterFactor20 P n)≤ternariesFactor20 P n := by unfold ternariesFactor20;omega
    have scan:=hF.trans (Nat.mul_le_mul_right (Costed.filterM (ternary19 s) vs).2 factor)
    have fixed:rangeTime P n+2*P.length+13≤ternariesFactor20 P n := by unfold ternariesFactor20;omega
    change _≤ternariesFactor20 P n*(rangeTime D2Program15.d2Program15 n+(Costed.filterM (ternary19 s) vs).2+1)
    nlinarith

end SmallDiameterColoring.D3C65.SamplingRAM20
