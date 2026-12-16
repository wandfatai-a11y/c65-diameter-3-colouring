import SmallDiameterColoring.ProgressProgram15

namespace SmallDiameterColoring.SIM14.Family15

open Propagation Arithmetic

-- These are compile-time constructors of first-order bodies. At runtime the
-- caller and callee labels are constants; context is ordinary heap data.
def mapLoopBody (self callee : Nat) : Expr :=
  .ite (.isnil (.var 0)) .nil
    (.letE (.call callee [.fst (.var 0),.var 1])
      (.letE (.call self [.snd (.var 1),.var 2]) (.pair (.var 1) (.var 0))))

def flatLoopBody (self callee : Nat) : Expr :=
  .ite (.isnil (.var 0)) .nil
    (.letE (.call callee [.fst (.var 0),.var 1])
      (.letE (.call self [.snd (.var 1),.var 2]) (.call 100 [.var 1,.var 0])))

def filterLoopBody (self callee : Nat) : Expr :=
  .ite (.isnil (.var 0)) .nil
    (.letE (.call callee [.fst (.var 0),.var 1])
      (.letE (.call self [.snd (.var 1),.var 2])
        (.ite (.var 1) (.pair (.fst (.var 2)) (.var 0)) (.var 0))))

def loopFactor (p : Program) (F : Nat) := F+4*p.length+100

theorem map_loop_execution (p : Program) (self callee : Nat) (body : Expr)
    (hself : lookup p self=some (mapLoopBody self callee)) (hcallee : lookup p callee=some body)
    (enc : α → Value) (out : β → Value) (f : α → Costed.Run β) (xs : List α) (ctx : Value) (F : Nat)
    (hc : ∀x∈xs, BoundedRun p [enc x,ctx] body (out (f x).1) (F*(f x).2)) :
    BoundedRun p [listVal (xs.map enc),ctx] (mapLoopBody self callee)
      (listVal ((Costed.mapM f xs).1.map out)) (loopFactor p F*(Costed.mapM f xs).2) := by
  induction xs with
  | nil =>
    have hn : Eval p [listVal ([] : List Value),ctx] (.isnil (.var 0)) (.nat 1) 2 := Eval.isnil_nil (Eval.var rfl)
    have h := Eval.ite_pos (no := .letE (.call callee [.fst (.var 0),.var 1])
      (.letE (.call self [.snd (.var 1),.var 2]) (.pair (.var 1) (.var 0))))
      (by decide : (1:Nat)≠0) hn (Eval.nil _)
    refine ⟨5,?_,?_⟩
    · simpa only [mapLoopBody,Costed.mapM,List.map_nil,Nat.size_one] using h
    · simp [Costed.mapM,loopFactor]
  | cons x xs ih =>
    obtain ⟨tc,he,hC⟩ := hc x (by simp)
    obtain ⟨tr,hr,hR⟩ := ih (by intro y hy; exact hc y (by simp [hy]))
    let env0 := [listVal ((x::xs).map enc),ctx]
    let env1 := out (f x).1::env0
    let env2 := listVal ((Costed.mapM f xs).1.map out)::env1
    have argsC : Evals p env0 [.fst (.var 0),.var 1] [enc x,ctx] 7 :=
      Evals.cons (Eval.fst (Eval.var rfl)) (Evals.cons (Eval.var rfl) (Evals.nil _))
    have runC := Eval.call argsC hcallee he
    have argsR : Evals p env1 [.snd (.var 1),.var 2] [listVal (xs.map enc),ctx] 9 :=
      Evals.cons (Eval.snd (Eval.var rfl)) (Evals.cons (Eval.var rfl) (Evals.nil _))
    have runR := Eval.call argsR hself hr
    have hcns : Eval p env2 (.pair (.var 1) (.var 0))
        (listVal ((out (f x).1)::(Costed.mapM f xs).1.map out)) 4 :=
      Eval.pair (Eval.var rfl) (Eval.var rfl)
    have hn : Eval p env0 (.isnil (.var 0)) (.nat 0) 2 := Eval.isnil_pair (Eval.var rfl)
    have hall := Eval.ite_zero (yes := .nil) hn (Eval.letE runC (Eval.letE runR hcns))
    refine ⟨2+(7+tc+p.length+1+(9+tr+p.length+1+4+1)+1)+1,?_,?_⟩
    · simpa only [mapLoopBody,Costed.mapM,List.map_cons,env0,env1,env2] using hall
    · have hFc : F≤loopFactor p F := by unfold loopFactor; omega
      have hC' := hC.trans (Nat.mul_le_mul_right (f x).2 hFc)
      simp only [Costed.mapM]
      unfold loopFactor at *
      nlinarith

theorem flat_loop_execution (p : Program) (self callee : Nat) (body : Expr)
    (hself : lookup p self=some (flatLoopBody self callee)) (hcallee : lookup p callee=some body)
    (happ : lookup p 100=some appendBody)
    (enc : α → Value) (out : β → Value) (f : α → Costed.Run (List β)) (xs : List α) (ctx : Value) (F : Nat)
    (hc : ∀x∈xs, BoundedRun p [enc x,ctx] body (listVal ((f x).1.map out)) (F*(f x).2)) :
    BoundedRun p [listVal (xs.map enc),ctx] (flatLoopBody self callee)
      (listVal ((Costed.flatMapM f xs).1.map out)) (loopFactor p F*(Costed.flatMapM f xs).2) := by
  induction xs with
  | nil =>
    have hn : Eval p [listVal ([] : List Value),ctx] (.isnil (.var 0)) (.nat 1) 2 := Eval.isnil_nil (Eval.var rfl)
    have h := Eval.ite_pos (no := .letE (.call callee [.fst (.var 0),.var 1])
      (.letE (.call self [.snd (.var 1),.var 2]) (.call 100 [.var 1,.var 0])))
      (by decide : (1:Nat)≠0) hn (Eval.nil _)
    refine ⟨5,?_,?_⟩
    · simpa only [flatLoopBody,Costed.flatMapM,List.map_nil,Nat.size_one] using h
    · simp [Costed.flatMapM,loopFactor]
  | cons x xs ih =>
    obtain ⟨tc,he,hC⟩ := hc x (by simp)
    obtain ⟨tr,hr,hR⟩ := ih (by intro y hy; exact hc y (by simp [hy]))
    let env0 := [listVal ((x::xs).map enc),ctx]
    let env1 := listVal ((f x).1.map out)::env0
    let env2 := listVal ((Costed.flatMapM f xs).1.map out)::env1
    have argsC : Evals p env0 [.fst (.var 0),.var 1] [enc x,ctx] 7 :=
      Evals.cons (Eval.fst (Eval.var rfl)) (Evals.cons (Eval.var rfl) (Evals.nil _))
    have runC := Eval.call argsC hcallee he
    have argsR : Evals p env1 [.snd (.var 1),.var 2] [listVal (xs.map enc),ctx] 9 :=
      Evals.cons (Eval.snd (Eval.var rfl)) (Evals.cons (Eval.var rfl) (Evals.nil _))
    have runR := Eval.call argsR hself hr
    have argsA : Evals p env2 [.var 1,.var 0]
        [listVal ((f x).1.map out),listVal ((Costed.flatMapM f xs).1.map out)] 6 :=
      Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl) (Evals.nil _))
    have runA := Eval.call argsA happ (append_body_execution p happ ((f x).1.map out) ((Costed.flatMapM f xs).1.map out))
    have hn : Eval p env0 (.isnil (.var 0)) (.nat 0) 2 := Eval.isnil_pair (Eval.var rfl)
    have hall := Eval.ite_zero (yes := .nil) hn (Eval.letE runC (Eval.letE runR runA))
    refine ⟨2+(7+tc+p.length+1+(9+tr+p.length+1+
      (6+appendTime p ((f x).1.map out).length+p.length+1)+1)+1)+1,?_,?_⟩
    · simpa only [flatLoopBody,Costed.flatMapM,(Exec.appendC_spec _ _).1,List.map_append,env0,env1,env2] using hall
    · have hFc : F≤loopFactor p F := by unfold loopFactor; omega
      have hC' := hC.trans (Nat.mul_le_mul_right (f x).2 hFc)
      have hL : p.length+14≤loopFactor p F := by unfold loopFactor; omega
      have hLL := Nat.mul_le_mul_right (f x).1.length hL
      simp only [Costed.flatMapM,(Exec.appendC_spec _ _).2,List.length_map]
      unfold loopFactor appendTime at *
      nlinarith

theorem filterM_cons_cost (f : α → Costed.Run Bool) (x : α) (xs : List α) :
    (Costed.filterM f (x::xs)).2=(f x).2+(Costed.filterM f xs).2+4 := by
  simp only [Costed.filterM,Costed.filterMapM]
  omega

theorem filterM_cons_value (f : α → Costed.Run Bool) (x : α) (xs : List α) :
    (Costed.filterM f (x::xs)).1=if (f x).1 then x::(Costed.filterM f xs).1 else (Costed.filterM f xs).1 := by
  simp only [Costed.filterM,Costed.filterMapM]
  cases (f x).1 <;> rfl

theorem filter_loop_execution (p : Program) (self callee : Nat) (body : Expr)
    (hself : lookup p self=some (filterLoopBody self callee)) (hcallee : lookup p callee=some body)
    (enc : α → Value) (f : α → Costed.Run Bool) (xs : List α) (ctx : Value) (F : Nat)
    (hc : ∀x∈xs, BoundedRun p [enc x,ctx] body (boolVal (f x).1) (F*(f x).2)) :
    BoundedRun p [listVal (xs.map enc),ctx] (filterLoopBody self callee)
      (listVal ((Costed.filterM f xs).1.map enc)) (loopFactor p F*(Costed.filterM f xs).2) := by
  induction xs with
  | nil =>
    have hn : Eval p [listVal ([] : List Value),ctx] (.isnil (.var 0)) (.nat 1) 2 := Eval.isnil_nil (Eval.var rfl)
    have h := Eval.ite_pos (no := .letE (.call callee [.fst (.var 0),.var 1])
      (.letE (.call self [.snd (.var 1),.var 2])
        (.ite (.var 1) (.pair (.fst (.var 2)) (.var 0)) (.var 0))))
      (by decide : (1:Nat)≠0) hn (Eval.nil _)
    refine ⟨5,?_,?_⟩
    · simpa only [filterLoopBody,Costed.filterM,Costed.filterMapM,List.map_nil,Nat.size_one] using h
    · simp [Costed.filterM,Costed.filterMapM,loopFactor]
  | cons x xs ih =>
    obtain ⟨tc,he,hC⟩ := hc x (by simp)
    obtain ⟨tr,hr,hR⟩ := ih (by intro y hy; exact hc y (by simp [hy]))
    let env0 := [listVal ((x::xs).map enc),ctx]
    let env1 := boolVal (f x).1::env0
    let env2 := listVal ((Costed.filterM f xs).1.map enc)::env1
    have argsC : Evals p env0 [.fst (.var 0),.var 1] [enc x,ctx] 7 :=
      Evals.cons (Eval.fst (Eval.var rfl)) (Evals.cons (Eval.var rfl) (Evals.nil _))
    have runC := Eval.call argsC hcallee he
    have argsR : Evals p env1 [.snd (.var 1),.var 2] [listVal (xs.map enc),ctx] 9 :=
      Evals.cons (Eval.snd (Eval.var rfl)) (Evals.cons (Eval.var rfl) (Evals.nil _))
    have runR := Eval.call argsR hself hr
    have hn : Eval p env0 (.isnil (.var 0)) (.nat 0) 2 := Eval.isnil_pair (Eval.var rfl)
    have hFc : F≤loopFactor p F := by unfold loopFactor; omega
    have hC' := hC.trans (Nat.mul_le_mul_right (f x).2 hFc)
    cases hb : (f x).1 with
    | false =>
      have ht : Eval p env2 (.var 1) (.nat 0) 2 := by simpa [env2,env1,hb,boolVal] using (Eval.var (p := p) (env := env2) (i := 1) rfl)
      have finish := Eval.ite_zero (yes := .pair (.fst (.var 2)) (.var 0)) ht (Eval.var (p := p) (env := env2) (i := 0) rfl)
      have hall := Eval.ite_zero (yes := .nil) hn (Eval.letE runC (Eval.letE runR finish))
      refine ⟨2+(7+tc+p.length+1+(9+tr+p.length+1+(2+1+1)+1)+1)+1,?_,?_⟩
      · simpa only [filterLoopBody,filterM_cons_value,hb,Bool.false_eq_true,ite_false,env0,env1,env2] using hall
      · rw [filterM_cons_cost]
        unfold loopFactor at *
        nlinarith
    | true =>
      have ht : Eval p env2 (.var 1) (.nat 1) 2 := by simpa [env2,env1,hb,boolVal] using (Eval.var (p := p) (env := env2) (i := 1) rfl)
      have hcons : Eval p env2 (.pair (.fst (.var 2)) (.var 0))
          (listVal (enc x::(Costed.filterM f xs).1.map enc)) 6 := Eval.pair (Eval.fst (Eval.var rfl)) (Eval.var rfl)
      have finish := Eval.ite_pos (no := .var 0) (by decide : (1:Nat)≠0) ht hcons
      have hall := Eval.ite_zero (yes := .nil) hn (Eval.letE runC (Eval.letE runR finish))
      refine ⟨2+(7+tc+p.length+1+(9+tr+p.length+1+(2+6+Nat.size 1+1)+1)+1)+1,?_,?_⟩
      · simpa only [filterLoopBody,filterM_cons_value,hb,ite_true,List.map_cons,env0,env1,env2] using hall
      · rw [filterM_cons_cost]
        simp only [Nat.size_one]
        unfold loopFactor at *
        nlinarith

end SmallDiameterColoring.SIM14.Family15
