import SmallDiameterColoring.C65SamplingLive20

namespace SmallDiameterColoring.D3C65.SamplingRAM20
open Exec D3 SIM14 SIM14.Propagation SIM14.Family15 SamplingCost19
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

def optionEnc20 (enc : α→Value) : Option α→Value
  | none => .nil
  | some x => .pair (enc x) .nil

/-- A compile-time procedure template. The score callee is a fixed code label;
    the concrete pivot instance below supplies its closed sourceRows procedure. -/
def argmaxBody20 (self callee : Nat) : Expr :=
  .ite (.isnil (.var 1)) (.var 0)
    (.ite (.isnil (.var 0))
      (.call self [.pair (.fst (.var 1)) .nil,.snd (.var 1),.var 2])
      (.letE (.call callee [.fst (.var 1),.var 2])
        (.letE (.call callee [.fst (.var 1),.var 3])
          (.ite (.bin .lt (.var 0) (.var 1))
            (.call self [.pair (.fst (.var 3)) .nil,.snd (.var 3),.var 4])
            (.call self [.var 2,.snd (.var 3),.var 4])))))

def argmaxFactor20 (P : Program) (F : Nat) : Nat := F+3*P.length+100

theorem argmax_eval20 (P : Program) (self callee : Nat) (body : Expr)
    (hself:lookup P self=some (argmaxBody20 self callee)) (hcallee:lookup P callee=some body)
    (enc:α→Value) (score:α→Costed.Run Nat) (ctx:Value) (F:Nat)
    (point:∀x,BoundedRun P [enc x,ctx] body (.nat (score x).1) (F*(score x).2))
    (best:Option α) (xs:List α) :
    BoundedRun P [optionEnc20 enc best,listVal (xs.map enc),ctx] (argmaxBody20 self callee)
      (optionEnc20 enc (argmaxScan19 score best xs).1)
      (argmaxFactor20 P F*(argmaxScan19 score best xs).2) := by
  induction xs generalizing best with
  | nil =>
    have test:Eval P [optionEnc20 enc best,listVal ([]:List Value),ctx] (.isnil (.var 1)) (.nat 1) 3 :=
      Eval.isnil_nil (Eval.var rfl)
    refine ⟨6,?_,?_⟩
    · simpa only [argmaxBody20,argmaxScan19,List.map_nil,Nat.size_one,Nat.reduceAdd] using Eval.ite_pos
        (no:=.ite (.isnil (.var 0)) (.call self [.pair (.fst (.var 1)) .nil,.snd (.var 1),.var 2])
          (.letE (.call callee [.fst (.var 1),.var 2]) (.letE (.call callee [.fst (.var 1),.var 3])
            (.ite (.bin .lt (.var 0) (.var 1)) (.call self [.pair (.fst (.var 3)) .nil,.snd (.var 3),.var 4])
              (.call self [.var 2,.snd (.var 3),.var 4])))))
        (by decide:(1:Nat)≠0) test (Eval.var (p:=P) (i:=0) rfl)
    · simp only [argmaxScan19,argmaxFactor20,Nat.mul_one];omega
  | cons x xs ih =>
    cases best with
    | none =>
      let env:=[optionEnc20 enc none,listVal ((x::xs).map enc),ctx]
      obtain ⟨tr,hr,hR⟩:=ih (some x)
      have args:Evals P env [.pair (.fst (.var 1)) .nil,.snd (.var 1),.var 2]
          [optionEnc20 enc (some x),listVal (xs.map enc),ctx] 15 :=
        Evals.cons (Eval.pair (Eval.fst (Eval.var rfl)) (Eval.nil _))
          (Evals.cons (Eval.snd (Eval.var rfl)) (Evals.cons (Eval.var rfl) (Evals.nil _)))
      have recurse:=Eval.call args hself hr
      have emptyBest:Eval P env (.isnil (.var 0)) (.nat 1) 2 := Eval.isnil_nil (Eval.var rfl)
      have remaining:Eval P env (.isnil (.var 1)) (.nat 0) 3 := Eval.isnil_pair (Eval.var rfl)
      have picked:=Eval.ite_pos (no:=.letE (.call callee [.fst (.var 1),.var 2])
        (.letE (.call callee [.fst (.var 1),.var 3]) (.ite (.bin .lt (.var 0) (.var 1))
          (.call self [.pair (.fst (.var 3)) .nil,.snd (.var 3),.var 4])
          (.call self [.var 2,.snd (.var 3),.var 4])))) (by decide:(1:Nat)≠0) emptyBest recurse
      refine ⟨3+(2+(15+tr+P.length+1)+2)+1,?_,?_⟩
      · simpa only [argmaxBody20,argmaxScan19,env,Nat.size_one,Nat.reduceAdd] using Eval.ite_zero (yes:=.var 0) remaining picked
      · simp only [argmaxScan19]
        unfold argmaxFactor20 at *
        nlinarith
    | some y =>
      let env0:=[optionEnc20 enc (some y),listVal ((x::xs).map enc),ctx]
      let env1:=Value.nat (score x).1::env0
      let env2:=Value.nat (score y).1::env1
      obtain ⟨tx,hx,hX⟩:=point x
      obtain ⟨ty,hy,hY⟩:=point y
      have ax:Evals P env0 [.fst (.var 1),.var 2] [enc x,ctx] 9 :=
        Evals.cons (Eval.fst (Eval.var rfl)) (Evals.cons (Eval.var rfl) (Evals.nil _))
      have ay:Evals P env1 [.fst (.var 1),.var 3] [enc y,ctx] 10 :=
        Evals.cons (Eval.fst (Eval.var rfl)) (Evals.cons (Eval.var rfl) (Evals.nil _))
      have scoreX:=Eval.call ax hcallee hx
      have scoreY:=Eval.call ay hcallee hy
      have compare:Eval P env2 (.bin .lt (.var 0) (.var 1)) (.nat (evalOp .lt (score y).1 (score x).1))
          (3+scalarCost .lt (score y).1 (score x).1) := Eval.bin .lt (Eval.var rfl) (Eval.var rfl)
      have remainder:BoundedRun P env2
          (.ite (.bin .lt (.var 0) (.var 1))
            (.call self [.pair (.fst (.var 3)) .nil,.snd (.var 3),.var 4])
            (.call self [.var 2,.snd (.var 3),.var 4]))
          (optionEnc20 enc (argmaxScan19 score (if (lt19 (score y).1 (score x).1).1 then some x else some y) xs).1)
          (argmaxFactor20 P F*(argmaxScan19 score (if (lt19 (score y).1 (score x).1).1 then some x else some y) xs).2+
            P.length+30+scalarCost .lt (score y).1 (score x).1) := by
        by_cases h:(score y).1<(score x).1
        · obtain ⟨tr,hr,hR⟩:=ih (some x)
          have args:Evals P env2 [.pair (.fst (.var 3)) .nil,.snd (.var 3),.var 4]
              [optionEnc20 enc (some x),listVal (xs.map enc),ctx] 21 :=
            Evals.cons (Eval.pair (Eval.fst (Eval.var rfl)) (Eval.nil _))
              (Evals.cons (Eval.snd (Eval.var rfl)) (Evals.cons (Eval.var rfl) (Evals.nil _)))
          have recurse:=Eval.call args hself hr
          rw [show evalOp .lt (score y).1 (score x).1=1 by simp [evalOp,h]] at compare
          refine ⟨(3+scalarCost .lt (score y).1 (score x).1)+(21+tr+P.length+1)+2,?_,?_⟩
          · simpa only [lt_value19,h,decide_true,if_true,Nat.size_one,Nat.add_assoc,Nat.reduceAdd] using
              Eval.ite_pos (no:=.call self [.var 2,.snd (.var 3),.var 4]) (by decide:(1:Nat)≠0) compare recurse
          · simp only [lt_value19,h,decide_true,if_true];omega
        · obtain ⟨tr,hr,hR⟩:=ih (some y)
          have args:Evals P env2 [.var 2,.snd (.var 3),.var 4]
              [optionEnc20 enc (some y),listVal (xs.map enc),ctx] 17 :=
            Evals.cons (Eval.var rfl) (Evals.cons (Eval.snd (Eval.var rfl)) (Evals.cons (Eval.var rfl) (Evals.nil _)))
          have recurse:=Eval.call args hself hr
          rw [show evalOp .lt (score y).1 (score x).1=0 by simp [evalOp,h]] at compare
          refine ⟨(3+scalarCost .lt (score y).1 (score x).1)+(17+tr+P.length+1)+1,?_,?_⟩
          · simpa only [lt_value19,h,decide_false,Bool.false_eq_true,not_false_eq_true,if_false] using
              Eval.ite_zero (yes:=.call self [.pair (.fst (.var 3)) .nil,.snd (.var 3),.var 4]) compare recurse
          · simp only [lt_value19,h,decide_false,Bool.false_eq_true,not_false_eq_true,if_false];omega
      obtain ⟨tr,hr,hR⟩:=remainder
      have none:Eval P env0 (.isnil (.var 0)) (.nat 0) 2 := Eval.isnil_pair (Eval.var rfl)
      have remain:Eval P env0 (.isnil (.var 1)) (.nat 0) 3 := Eval.isnil_pair (Eval.var rfl)
      refine ⟨3+(2+((9+tx+P.length+1)+((10+ty+P.length+1)+tr+1)+1)+1)+1,?_,?_⟩
      · simpa only [argmaxBody20,argmaxScan19,env0,env1,env2] using Eval.ite_zero (yes:=.var 0) remain
          (Eval.ite_zero (yes:=.call self [.pair (.fst (.var 1)) .nil,.snd (.var 1),.var 2]) none
            (Eval.letE scoreX (Eval.letE scoreY hr)))
      · simp only [argmaxScan19,lt_value19] at *
        dsimp only [lt19,natOp19]
        unfold argmaxFactor20 at *
        nlinarith

end SmallDiameterColoring.D3C65.SamplingRAM20
