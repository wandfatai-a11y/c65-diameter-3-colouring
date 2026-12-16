import SmallDiameterColoring.ExtendedCatalog14
import SmallDiameterColoring.ColoringClosure13

namespace SmallDiameterColoring.SIM14.Family15

open Arithmetic

-- Terminal is a reserved tag, never reached by the guess-only programs.
-- We claim the source correspondence only for the const/update fragment.
def guessVal {n : Nat} : Sampling.ColoringData n → Value
  | .constant c => .pair (.nat 0) (.nat c.val)
  | .update v c tail => .pair (.nat 1) (.pair (.nat v.val) (.pair (.nat c.val) (guessVal tail)))
  | .terminal _ => .pair (.nat 2) .nil

def guessesVal {n : Nat} (xs : List (Sampling.ColoringData n)) : Value := listVal (xs.map guessVal)

def queryBody : Expr :=
  .ite (.bin .eq (.fst (.var 0)) (.lit 0)) (.snd (.var 0))
    (.ite (.bin .eq (.fst (.snd (.var 0))) (.var 1))
      (.fst (.snd (.snd (.var 0))))
      (.call 250 [.snd (.snd (.snd (.var 0))),.var 1]))

def queryTime (p : Program) {n : Nat} : Sampling.ColoringData n → Fin n → Nat
  | .constant _,_ => 7+scalarCost .eq 0 0
  | .update u _ tail,v => if v=u then 15+scalarCost .eq 1 0+scalarCost .eq u.val v.val
      else queryTime p tail v+p.length+20+scalarCost .eq 1 0+scalarCost .eq u.val v.val
  | .terminal _,_ => 0

theorem query_body_execution (p : Program) (hp : lookup p 250=some queryBody)
    {n : Nat} (a : Sampling.ColoringData n) (ha : a.GuessOnly) (v : Fin n) :
    Eval p [guessVal a,.nat v.val] queryBody (.nat (a.query v).1.val) (queryTime p a v) := by
  induction a with
  | terminal answer => exact False.elim ha
  | constant c =>
    have htag : Eval p [guessVal (n := n) (.constant c),.nat v.val]
        (.bin .eq (.fst (.var 0)) (.lit 0)) (.nat 1) (3+scalarCost .eq 0 0) := by
      simpa [evalOp] using Eval.bin BinOp.eq
        (Eval.fst (Eval.var (p := p) (rfl : ([guessVal (n := n) (.constant c),Value.nat v.val] : List Value)[0]?=some (guessVal (n := n) (.constant c)))))
        (Eval.lit _ 0)
    have hc : Eval p [guessVal (n := n) (.constant c),.nat v.val] (.snd (.var 0)) (.nat c.val) 2 :=
      Eval.snd (Eval.var rfl)
    have h := Eval.ite_pos (no := .ite (.bin .eq (.fst (.snd (.var 0))) (.var 1))
      (.fst (.snd (.snd (.var 0)))) (.call 250 [.snd (.snd (.snd (.var 0))),.var 1]))
      (by decide : (1:Nat)≠0) htag hc
    convert h using 1 <;> simp [queryBody,queryTime,Sampling.ColoringData.query,Nat.size_one] <;> omega
  | update u c tail ih =>
    have htag : Eval p [guessVal (.update u c tail),.nat v.val]
        (.bin .eq (.fst (.var 0)) (.lit 0)) (.nat 0) (3+scalarCost .eq 1 0) := by
      simpa [evalOp] using Eval.bin BinOp.eq
        (Eval.fst (Eval.var (p := p) (rfl : ([guessVal (.update u c tail),Value.nat v.val] : List Value)[0]?=some (guessVal (.update u c tail)))) )
        (Eval.lit _ 0)
    have hcmp := Eval.bin BinOp.eq
      (Eval.fst (Eval.snd (Eval.var (p := p) (rfl :
        ([guessVal (.update u c tail),Value.nat v.val] : List Value)[0]?=some (guessVal (.update u c tail))))))
      (Eval.var (p := p) (rfl : ([guessVal (.update u c tail),Value.nat v.val] : List Value)[1]?=some (.nat v.val)))
    by_cases hv : v=u
    · subst v
      have he : evalOp .eq u.val u.val=1 := by simp [evalOp]
      rw [he] at hcmp
      have hc : Eval p [guessVal (.update u c tail),.nat u.val]
          (.fst (.snd (.snd (.var 0)))) (.nat c.val) 4 := Eval.fst (Eval.snd (Eval.snd (Eval.var rfl)))
      have h := Eval.ite_zero (yes := .snd (.var 0)) htag
        (Eval.ite_pos (no := .call 250 [.snd (.snd (.snd (.var 0))),.var 1])
          (by decide : (1:Nat)≠0) hcmp hc)
      convert h using 1 <;> simp [queryBody,queryTime,Sampling.ColoringData.query,Sampling.setColorC,Nat.size_one] <;> omega
    · have hne : u.val≠v.val := by intro he; exact hv (Fin.ext he.symm)
      have he : evalOp .eq u.val v.val=0 := by simp [evalOp,hne]
      rw [he] at hcmp
      have args : Evals p [guessVal (.update u c tail),.nat v.val]
          [.snd (.snd (.snd (.var 0))),.var 1] [guessVal tail,.nat v.val] 9 :=
        Evals.cons (Eval.snd (Eval.snd (Eval.snd (Eval.var rfl))))
          (Evals.cons (Eval.var rfl) (Evals.nil _))
      have rec := Eval.call args hp (ih ha)
      have h := Eval.ite_zero (yes := .snd (.var 0)) htag
        (Eval.ite_zero (yes := .fst (.snd (.snd (.var 0)))) hcmp rec)
      convert h using 1 <;> simp [queryBody,queryTime,Sampling.ColoringData.query,Sampling.setColorC,hv] <;> ring

def queryFactor (p : Program) (n : Nat) := p.length+40+2*scalarCeiling n

theorem queryTime_source_bound (p : Program) {n : Nat} (a : Sampling.ColoringData n)
    (ha : a.GuessOnly) (v : Fin n) : queryTime p a v≤queryFactor p n*(a.query v).2 := by
  have htag : scalarCost .eq 1 0≤scalarCeiling n := by
    apply scalarCost_bound .eq _ _ (n+2) <;> simp [evalOp] <;> omega
  have hzero : scalarCost .eq 0 0≤scalarCeiling n := by
    apply scalarCost_bound .eq _ _ (n+2) <;> simp [evalOp] <;> omega
  induction a with
  | terminal answer => exact False.elim ha
  | constant c => simp only [queryTime,Sampling.ColoringData.query]; unfold queryFactor; omega
  | update u c tail ih =>
    have hcmp : scalarCost .eq u.val v.val≤scalarCeiling n := by
      apply scalarCost_bound BinOp.eq u.val v.val (n+2)
      · omega
      · omega
      · simp only [evalOp]; split <;> omega
    have ht := ih ha
    by_cases hv : v=u
    · subst v
      simp only [queryTime,Sampling.ColoringData.query,Sampling.setColorC,if_pos,if_true,Nat.mul_one]
      unfold queryFactor; omega
    · simp only [queryTime,Sampling.ColoringData.query,Sampling.setColorC,hv,if_neg,if_false]
      unfold queryFactor at *
      nlinarith

def updateExpr (c : Nat) : Expr := .pair (.lit 1) (.pair (.var 0) (.pair (.lit c) (.var 1)))
def expandBody : Expr := .pair (updateExpr 0) (.pair (updateExpr 1) (.pair (updateExpr 2) .nil))

def expand {n : Nat} (u : Fin n) (a : Sampling.ColoringData n) : List (Sampling.ColoringData n) :=
  [.update u 0 a,.update u 1 a,.update u 2 a]

theorem updateExpr_execution (p : Program) (u c : Nat) (a : Value) :
    Eval p [.nat u,a] (updateExpr c) (.pair (.nat 1) (.pair (.nat u) (.pair (.nat c) a))) (9+c.size) := by
  have h := Eval.pair (Eval.lit [.nat u,a] 1)
    (Eval.pair (Eval.var (p := p) (rfl : ([Value.nat u,a] : List Value)[0]?=some (.nat u)))
      (Eval.pair (Eval.lit [.nat u,a] c) (Eval.var (p := p) (rfl : ([Value.nat u,a] : List Value)[1]?=some a))))
  convert h using 1 <;> simp [updateExpr,Nat.size_one] <;> omega

theorem expand_body_execution (p : Program) {n : Nat} (u : Fin n) (a : Sampling.ColoringData n) :
    Eval p [.nat u.val,guessVal a] expandBody (guessesVal (expand u a)) 34 := by
  have h := Eval.pair (updateExpr_execution p u.val 0 (guessVal a))
    (Eval.pair (updateExpr_execution p u.val 1 (guessVal a))
      (Eval.pair (updateExpr_execution p u.val 2 (guessVal a)) (Eval.nil _)))
  have h2 : (2:Nat).size=2 := by simpa using Nat.size_pow (n := 1)
  convert h using 1 <;> simp [expandBody,guessesVal,expand,guessVal,listVal,Nat.size_one,h2] <;> omega

def expandAllBody : Expr :=
  .ite (.isnil (.var 1)) .nil
    (.letE (.call 252 [.var 0,.fst (.var 1)])
      (.letE (.call 253 [.var 1,.snd (.var 2)])
        (.call 100 [.var 1,.var 0])))

def expandAllTime (p : Program) (m : Nat) := 6+m*(6*p.length+113)

theorem expandAll_body_execution (p : Program) (ha : lookup p 100=some appendBody)
    (he : lookup p 252=some expandBody) (hl : lookup p 253=some expandAllBody)
    {n : Nat} (u : Fin n) (xs : List (Sampling.ColoringData n)) :
    Eval p [.nat u.val,guessesVal xs] expandAllBody (guessesVal (xs.flatMap (expand u)))
      (expandAllTime p xs.length) := by
  induction xs with
  | nil =>
    have hc : Eval p [.nat u.val,guessesVal ([] : List (Sampling.ColoringData n))]
        (.isnil (.var 1)) (.nat 1) 3 := Eval.isnil_nil (Eval.var rfl)
    have h := Eval.ite_pos (no := .letE (.call 252 [.var 0,.fst (.var 1)])
      (.letE (.call 253 [.var 1,.snd (.var 2)]) (.call 100 [.var 1,.var 0])))
      (by decide : (1:Nat)≠0) hc (Eval.nil _)
    convert h using 1 <;> simp [expandAllBody,expandAllTime,guessesVal,listVal,Nat.size_one]
  | cons a xs ih =>
    have hc : Eval p [.nat u.val,guessesVal (a::xs)] (.isnil (.var 1)) (.nat 0) 3 :=
      Eval.isnil_pair (Eval.var rfl)
    have exargs : Evals p [.nat u.val,guessesVal (a::xs)] [.var 0,.fst (.var 1)]
        [.nat u.val,guessVal a] 7 := Evals.cons (Eval.var rfl)
      (Evals.cons (Eval.fst (Eval.var rfl)) (Evals.nil _))
    have hex := Eval.call exargs he (expand_body_execution p u a)
    have recargs : Evals p [guessesVal (expand u a),.nat u.val,guessesVal (a::xs)]
        [.var 1,.snd (.var 2)] [.nat u.val,guessesVal xs] 9 :=
      Evals.cons (Eval.var rfl) (Evals.cons (Eval.snd (Eval.var rfl)) (Evals.nil _))
    have hr := Eval.call recargs hl ih
    have appargs : Evals p [guessesVal (xs.flatMap (expand u)),guessesVal (expand u a),.nat u.val,guessesVal (a::xs)]
        [.var 1,.var 0] [guessesVal (expand u a),guessesVal (xs.flatMap (expand u))] 6 :=
      Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl) (Evals.nil _))
    have happ := Eval.call appargs ha
      (append_body_execution p ha ((expand u a).map guessVal) ((xs.flatMap (expand u)).map guessVal))
    have h := Eval.ite_zero (yes := .nil) hc (Eval.letE hex (Eval.letE hr happ))
    convert h using 1 <;>
      simp [expandAllBody,expandAllTime,guessesVal,List.flatMap_cons,List.map_append,listVal,expand,appendTime] <;> ring

def coloringsBody : Expr :=
  .ite (.isnil (.var 0)) (.pair (.pair (.lit 0) (.lit 0)) .nil)
    (.letE (.call 251 [.snd (.var 0)]) (.call 253 [.fst (.var 1),.var 0]))

def coloringsTime (p : Program) : Nat → Nat
  | 0 => 9
  | k+1 => coloringsTime p k+expandAllTime p (3^k)+2*p.length+17

theorem colorings_source_value {n : Nat} (u : Fin n) (xs : List (Fin n)) :
    (Sampling.coloringsDataC (u::xs)).1=(Sampling.coloringsDataC xs).1.flatMap (expand u) := by
  simp only [Sampling.coloringsDataC,Costed.flatMapM_value,Costed.mapM_value,Costed.ret,(Exec.ofFnC_spec _).1]
  rfl

theorem colorings_body_execution (p : Program) (ha : lookup p 100=some appendBody)
    (hc : lookup p 251=some coloringsBody) (he : lookup p 252=some expandBody)
    (hl : lookup p 253=some expandAllBody) {n : Nat} (xs : List (Fin n)) :
    Eval p [listVal (xs.map fun v => .nat v.val)] coloringsBody
      (guessesVal (Sampling.coloringsDataC xs).1) (coloringsTime p xs.length) := by
  induction xs with
  | nil =>
    have ht : Eval p [listVal ([] : List Value)] (.isnil (.var 0)) (.nat 1) 2 :=
      Eval.isnil_nil (Eval.var rfl)
    have hb := Eval.pair (Eval.pair (Eval.lit (p := p) [listVal []] 0) (Eval.lit _ 0)) (Eval.nil _)
    have h := Eval.ite_pos (no := .letE (.call 251 [.snd (.var 0)]) (.call 253 [.fst (.var 1),.var 0]))
      (by decide : (1:Nat)≠0) ht hb
    convert h using 1 <;> simp [coloringsBody,coloringsTime,guessesVal,guessVal,Sampling.coloringsDataC,listVal,Nat.size_one]
  | cons u xs ih =>
    let env : List Value := [listVal ((u::xs).map fun v => .nat v.val)]
    have ht : Eval p env (.isnil (.var 0)) (.nat 0) 2 := Eval.isnil_pair (Eval.var rfl)
    have args : Evals p env [.snd (.var 0)] [listVal (xs.map fun v => .nat v.val)] 4 :=
      Evals.cons (Eval.snd (Eval.var rfl)) (Evals.nil _)
    have hr := Eval.call args hc ih
    have exargs : Evals p [guessesVal (Sampling.coloringsDataC xs).1,listVal ((u::xs).map fun v => .nat v.val)]
        [.fst (.var 1),.var 0] [.nat u.val,guessesVal (Sampling.coloringsDataC xs).1] 7 :=
      Evals.cons (Eval.fst (Eval.var rfl)) (Evals.cons (Eval.var rfl) (Evals.nil _))
    have hex := Eval.call exargs hl (expandAll_body_execution p ha he hl u (Sampling.coloringsDataC xs).1)
    have h := Eval.ite_zero (yes := .pair (.pair (.lit 0) (.lit 0)) .nil) ht (Eval.letE hr hex)
    convert h using 1 <;>
      simp [coloringsBody,coloringsTime,colorings_source_value,Sampling.coloringsDataC_length,env] <;> ring

theorem coloringsTime_bound (p : Program) (k : Nat) :
    coloringsTime p k≤(k+1)*3^k*(10*p.length+200) := by
  induction k with
  | zero => simp [coloringsTime]
  | succ k ih =>
    have hp : 1≤3^k := Nat.one_le_pow k 3 (by decide)
    simp only [coloringsTime,expandAllTime,Nat.pow_succ]
    nlinarith

theorem flatMapM_length_le_cost (f : α → Costed.Run (List β)) (xs : List α) :
    (Costed.flatMapM f xs).1.length≤(Costed.flatMapM f xs).2 := by
  induction xs with
  | nil => simp [Costed.flatMapM]
  | cons x xs ih =>
    simp only [Costed.flatMapM,(Exec.appendC_spec _ _).1,(Exec.appendC_spec _ _).2,List.length_append]
    omega

theorem colorings_source_lower {n : Nat} (xs : List (Fin n)) :
    3^xs.length≤(Sampling.coloringsDataC xs).2 := by
  rw [←Sampling.coloringsDataC_length]
  cases xs with
  | nil => simp [Sampling.coloringsDataC]
  | cons u xs =>
    have h := flatMapM_length_le_cost
      (fun guess : Sampling.ColoringData n => Costed.mapM (fun c => Costed.ret (Sampling.ColoringData.update u c guess))
        (Exec.ofFnC (fun c : Color => c)).1) (Sampling.coloringsDataC xs).1
    simp only [Sampling.coloringsDataC]
    omega

theorem colorings_operational_overhead (p : Program) (ha : lookup p 100=some appendBody)
    (hc : lookup p 251=some coloringsBody) (he : lookup p 252=some expandBody)
    (hl : lookup p 253=some expandAllBody) {n : Nat} (xs : List (Fin n)) :
    ∃ ticks, Eval p [listVal (xs.map fun v => .nat v.val)] coloringsBody
      (guessesVal (Sampling.coloringsDataC xs).1) ticks ∧
      ticks≤(xs.length+1)*(10*p.length+200)*(Sampling.coloringsDataC xs).2 := by
  refine ⟨_,colorings_body_execution p ha hc he hl xs,?_⟩
  have h := coloringsTime_bound p xs.length
  have hlower := colorings_source_lower xs
  calc
    _ ≤ (xs.length+1)*3^xs.length*(10*p.length+200) := h
    _ = (xs.length+1)*(10*p.length+200)*3^xs.length := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ hlower

end SmallDiameterColoring.SIM14.Family15
