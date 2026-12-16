import SmallDiameterColoring.ArithmeticPrograms14
import SmallDiameterColoring.PropagationValues14
import SmallDiameterColoring.Generation
import Mathlib.Data.List.FinRange

namespace SmallDiameterColoring.SIM14.Propagation

open Arithmetic

def moveTargetsBody : Expr :=
  .ite (.isnil (.var 2)) .nil
    (.pair (.pair (.var 0) (.pair (.var 1) (.fst (.var 2))))
      (.call 7 [.var 0,.var 1,.snd (.var 2)]))

def moveColorsBody : Expr :=
  .ite (.isnil (.var 1)) .nil
    (.letE (.call 7 [.var 0,.fst (.var 1),.var 2])
      (.letE (.call 8 [.var 1,.snd (.var 2),.var 3]) (.call 100 [.var 1,.var 0])))

def moveOriginsBody : Expr :=
  .ite (.isnil (.var 0)) .nil
    (.letE (.call 8 [.fst (.var 0),.var 1,.var 2])
      (.letE (.call 9 [.snd (.var 1),.var 2,.var 3]) (.call 100 [.var 1,.var 0])))

def colorsLiteral : Expr := .pair (.lit 0) (.pair (.lit 1) (.pair (.lit 2) .nil))

def movesBody : Expr :=
  .letE (.call 101 [.var 0]) (.call 9 [.var 0,colorsLiteral,.var 0])

def targets (u c : Nat) (vs : List Nat) : List (Nat × Nat × Nat) := vs.map fun v => (u,c,v)
def colors (u : Nat) (cs vs : List Nat) : List (Nat × Nat × Nat) := cs.flatMap fun c => targets u c vs
def origins (us cs vs : List Nat) : List (Nat × Nat × Nat) := us.flatMap fun u => colors u cs vs
def natsVal (xs : List Nat) : Value := listVal (xs.map Value.nat)

def targetsTime (p : Program) (m : Nat) : Nat := 7+m*(p.length+27)
def colorsTime (p : Program) (c m : Nat) : Nat :=
  6+c*(targetsTime p m+appendTime p m+3*p.length+40)
def originsTime (p : Program) (u c m : Nat) : Nat :=
  5+u*(colorsTime p c m+appendTime p (c*m)+3*p.length+39)
def movesTime (p : Program) (n : Nat) : Nat := rangeTime p n+originsTime p n 3 n+2*p.length+22

theorem targets_length (u c : Nat) (vs : List Nat) : (targets u c vs).length=vs.length := by
  simp [targets]

theorem colors_length (u : Nat) (cs vs : List Nat) : (colors u cs vs).length=cs.length*vs.length := by
  induction cs with
  | nil => simp [colors]
  | cons c cs ih =>
    change (targets u c vs++colors u cs vs).length=(cs.length+1)*vs.length
    rw [List.length_append,targets_length,ih]
    ring

theorem moveTargets_execution (p : Program) (hp : lookup p 7=some moveTargetsBody)
    (u c : Nat) (vs : List Nat) :
    Eval p [.nat u,.nat c,natsVal vs] moveTargetsBody (movesVal (targets u c vs)) (targetsTime p vs.length) := by
  induction vs with
  | nil =>
    have hc : Eval p [.nat u,.nat c,natsVal []] (.isnil (.var 2)) (.nat 1) 4 :=
      Eval.isnil_nil (Eval.var rfl)
    have h := Eval.ite_pos (no := .pair (.pair (.var 0) (.pair (.var 1) (.fst (.var 2))))
      (.call 7 [.var 0,.var 1,.snd (.var 2)])) (by decide : (1 : Nat)≠0) hc (Eval.nil _)
    simpa [moveTargetsBody,movesVal,targets,targetsTime,Nat.size_one] using h
  | cons v vs ih =>
    have hc : Eval p [.nat u,.nat c,natsVal (v::vs)] (.isnil (.var 2)) (.nat 0) 4 :=
      Eval.isnil_pair (Eval.var rfl)
    have hh : Eval p [.nat u,.nat c,natsVal (v::vs)]
        (.pair (.var 0) (.pair (.var 1) (.fst (.var 2)))) (moveVal (u,c,v)) 9 :=
      Eval.pair (Eval.var rfl) (Eval.pair (Eval.var rfl) (Eval.fst (Eval.var rfl)))
    have ha : Evals p [.nat u,.nat c,natsVal (v::vs)] [.var 0,.var 1,.snd (.var 2)]
        [.nat u,.nat c,natsVal vs] 11 :=
      Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl)
        (Evals.cons (Eval.snd (Eval.var rfl)) (Evals.nil _)))
    have hr := Eval.call ha hp ih
    have h := Eval.ite_zero (yes := .nil) hc (Eval.pair hh hr)
    convert h using 1 <;> simp [moveTargetsBody,movesVal,targets,targetsTime,natsVal,listVal] <;> ring

theorem moveColors_execution (p : Program)
    (hp : lookup p 7=some moveTargetsBody) (hc : lookup p 8=some moveColorsBody)
    (ha : lookup p 100=some appendBody) (u : Nat) (cs vs : List Nat) :
    Eval p [.nat u,natsVal cs,natsVal vs] moveColorsBody (movesVal (colors u cs vs))
      (colorsTime p cs.length vs.length) := by
  induction cs with
  | nil =>
    have ht : Eval p [.nat u,natsVal [],natsVal vs] (.isnil (.var 1)) (.nat 1) 3 :=
      Eval.isnil_nil (Eval.var rfl)
    have h := Eval.ite_pos (no := .letE (.call 7 [.var 0,.fst (.var 1),.var 2])
      (.letE (.call 8 [.var 1,.snd (.var 2),.var 3]) (.call 100 [.var 1,.var 0])))
      (by decide : (1 : Nat)≠0) ht (Eval.nil _)
    simpa [moveColorsBody,movesVal,colors,colorsTime,Nat.size_one] using h
  | cons c cs ih =>
    let front := targets u c vs
    let rest := colors u cs vs
    have hfront := moveTargets_execution p hp u c vs
    have hargs : Evals p [.nat u,natsVal (c::cs),natsVal vs]
        [.var 0,.fst (.var 1),.var 2] [.nat u,.nat c,natsVal vs] 11 :=
      Evals.cons (Eval.var rfl) (Evals.cons (Eval.fst (Eval.var rfl))
        (Evals.cons (Eval.var rfl) (Evals.nil _)))
    have hcall := Eval.call hargs hp hfront
    have hrargs : Evals p [movesVal front,.nat u,natsVal (c::cs),natsVal vs]
        [.var 1,.snd (.var 2),.var 3] [.nat u,natsVal cs,natsVal vs] 14 :=
      Evals.cons (Eval.var rfl) (Evals.cons (Eval.snd (Eval.var rfl))
        (Evals.cons (Eval.var rfl) (Evals.nil _)))
    have hr := Eval.call hrargs hc ih
    have happ := append_body_execution p ha (front.map moveVal) (rest.map moveVal)
    have hapargs : Evals p [movesVal rest,movesVal front,.nat u,natsVal (c::cs),natsVal vs]
        [.var 1,.var 0] [movesVal front,movesVal rest] 6 :=
      Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl) (Evals.nil _))
    have hap := Eval.call hapargs ha happ
    have ht : Eval p [.nat u,natsVal (c::cs),natsVal vs] (.isnil (.var 1)) (.nat 0) 3 :=
      Eval.isnil_pair (Eval.var rfl)
    have h := Eval.ite_zero (yes := .nil) ht (Eval.letE hcall (Eval.letE hr hap))
    convert h using 1 <;> simp [moveColorsBody,movesVal,colors,colorsTime,front,rest,targets_length,List.map_append] <;> ring

theorem moveOrigins_execution (p : Program)
    (ht : lookup p 7=some moveTargetsBody) (hc : lookup p 8=some moveColorsBody)
    (ho : lookup p 9=some moveOriginsBody) (ha : lookup p 100=some appendBody)
    (us cs vs : List Nat) :
    Eval p [natsVal us,natsVal cs,natsVal vs] moveOriginsBody (movesVal (origins us cs vs))
      (originsTime p us.length cs.length vs.length) := by
  induction us with
  | nil =>
    have he : Eval p [natsVal [],natsVal cs,natsVal vs] (.isnil (.var 0)) (.nat 1) 2 :=
      Eval.isnil_nil (Eval.var rfl)
    have h := Eval.ite_pos (no := .letE (.call 8 [.fst (.var 0),.var 1,.var 2])
      (.letE (.call 9 [.snd (.var 1),.var 2,.var 3]) (.call 100 [.var 1,.var 0])))
      (by decide : (1 : Nat)≠0) he (Eval.nil _)
    simpa [moveOriginsBody,movesVal,origins,originsTime,Nat.size_one] using h
  | cons u us ih =>
    let front := colors u cs vs
    let rest := origins us cs vs
    have hfront := moveColors_execution p ht hc ha u cs vs
    have hargs : Evals p [natsVal (u::us),natsVal cs,natsVal vs]
        [.fst (.var 0),.var 1,.var 2] [.nat u,natsVal cs,natsVal vs] 11 :=
      Evals.cons (Eval.fst (Eval.var rfl)) (Evals.cons (Eval.var rfl)
        (Evals.cons (Eval.var rfl) (Evals.nil _)))
    have hcall := Eval.call hargs hc hfront
    have hrargs : Evals p [movesVal front,natsVal (u::us),natsVal cs,natsVal vs]
        [.snd (.var 1),.var 2,.var 3] [natsVal us,natsVal cs,natsVal vs] 14 :=
      Evals.cons (Eval.snd (Eval.var rfl)) (Evals.cons (Eval.var rfl)
        (Evals.cons (Eval.var rfl) (Evals.nil _)))
    have hr := Eval.call hrargs ho ih
    have happ := append_body_execution p ha (front.map moveVal) (rest.map moveVal)
    have hapargs : Evals p [movesVal rest,movesVal front,natsVal (u::us),natsVal cs,natsVal vs]
        [.var 1,.var 0] [movesVal front,movesVal rest] 6 :=
      Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl) (Evals.nil _))
    have hap := Eval.call hapargs ha happ
    have he : Eval p [natsVal (u::us),natsVal cs,natsVal vs] (.isnil (.var 0)) (.nat 0) 2 :=
      Eval.isnil_pair (Eval.var rfl)
    have h := Eval.ite_zero (yes := .nil) he (Eval.letE hcall (Eval.letE hr hap))
    convert h using 1 <;> simp [moveOriginsBody,movesVal,origins,originsTime,front,rest,colors_length,List.map_append] <;> ring

theorem colorsLiteral_execution (p : Program) (env : List Value) :
    Eval p env colorsLiteral (natsVal [0,1,2]) 10 := by
  have hs : Nat.size 2=2 := by
    change Nat.size (Nat.bit false 1)=2
    rw [Nat.size_bit (by decide : Nat.bit false 1≠0),Nat.size_one]
  simpa [colorsLiteral,natsVal,listVal,hs] using
    (Eval.pair (Eval.lit (p := p) env 0) (Eval.pair (Eval.lit env 1) (Eval.pair (Eval.lit env 2) (Eval.nil env))))

theorem moves_body_execution (p : Program)
    (ht : lookup p 7=some moveTargetsBody) (hc : lookup p 8=some moveColorsBody)
    (ho : lookup p 9=some moveOriginsBody) (ha : lookup p 100=some appendBody)
    (hr : lookup p 101=some rangeBody) (n : Nat) :
    Eval p [.nat n] movesBody
      (movesVal (origins (List.range n) [0,1,2] (List.range n))) (movesTime p n) := by
  have hrange := range_body_execution p ha hr n
  have hargs : Evals p [.nat n] [.var 0] [.nat n] 3 := Evals.cons (Eval.var rfl) (Evals.nil _)
  have hcall := Eval.call hargs hr hrange
  let vs := List.range n
  have horigin := moveOrigins_execution p ht hc ho ha vs [0,1,2] vs
  have hoargs : Evals p [natsVal vs,.nat n] [.var 0,colorsLiteral,.var 0]
      [natsVal vs,natsVal [0,1,2],natsVal vs] 16 :=
    Evals.cons (Eval.var rfl) (Evals.cons (colorsLiteral_execution p _) (Evals.cons (Eval.var rfl) (Evals.nil _)))
  have h := Eval.letE hcall (Eval.call hoargs ho horigin)
  convert h using 1 <;> simp [movesBody,movesTime,vs,natsVal] <;> ring

theorem movesTime_bound (p : Program) (n : Nat) :
    movesTime p n≤(n+1)^2*(50*p.length+500+2*scalarCeiling n) := by
  have hr := rangeTime_bound p n
  have ho : originsTime p n 3 n+2*p.length+22≤(n+1)^2*(47*p.length+450) := by
    unfold originsTime colorsTime targetsTime appendTime
    ring_nf
    omega
  unfold movesTime
  nlinarith

theorem source_moves_index (n : Nat) :
    (Exec.moves n).map indexMove=origins (List.range n) [0,1,2] (List.range n) := by
  have hc : ([0,1,2] : List Nat)=(List.finRange 3).map Fin.val := by decide
  unfold origins colors targets
  rw [hc]
  simp only [←List.map_coe_finRange n]
  simp only [Exec.moves,Exec.atoms,List.flatMap_assoc,List.flatMap_map,List.map_flatMap,
    List.map_map,Function.comp_def,indexMove]

theorem moves_source_execution (p : Program)
    (ht : lookup p 7=some moveTargetsBody) (hc : lookup p 8=some moveColorsBody)
    (ho : lookup p 9=some moveOriginsBody) (ha : lookup p 100=some appendBody)
    (hr : lookup p 101=some rangeBody) (hm : lookup p 4=some movesBody) (n : Nat) :
    ∃ t, Eval p [.nat n] (.call 4 [.var 0]) (sourceMovesVal (Exec.movesC n).1) t ∧
      t≤(n+1)^2*(50*p.length+500+2*scalarCeiling n)+p.length+4 := by
  have hb := moves_body_execution p ht hc ho ha hr n
  have hargs : Evals p [.nat n] [.var 0] [.nat n] 3 := Evals.cons (Eval.var rfl) (Evals.nil _)
  have h := Eval.call hargs hm hb
  rw [Exec.movesC_result]
  unfold sourceMovesVal
  rw [source_moves_index]
  refine ⟨_,h,?_⟩
  have ht := movesTime_bound p n
  omega

end SmallDiameterColoring.SIM14.Propagation
