import SmallDiameterColoring.C65GeometrySelected20
import SmallDiameterColoring.C65QuotientCosts19

namespace SmallDiameterColoring.D3C65.Reconstruction20
open Exec SIM14 SIM14.Propagation SIM14.Arithmetic SIM14.Family15 Reconstruction19
set_option maxRecDepth 12000
set_option maxHeartbeats 2000000

/-- Linear access to a materialized child coloring; no functional coloring is
an instruction. An out-of-range access returns the explicit default word0. -/
def colorAtBody20 : Expr := .ite (.isnil (.var 1)) (.lit 0)
  (.ite (.var 0) (.call 9850 [.bin .sub (.var 0) (.lit 1),.snd (.var 1)]) (.fst (.var 1)))

def colorWords20 (xs : List Nat) : Value := listVal (xs.map Value.nat)

def colorAtFactor20 (P : Program) (M : Nat) : Nat := P.length+M+scalarCeiling M+50

theorem color_at_execution20 (P : Program) (code : lookup P 9850=some colorAtBody20)
    (M : Nat) (xs : List Nat) : ∀i:Nat,i≤M→
      BoundedRun P [.nat i,colorWords20 xs] colorAtBody20 (.nat (xs.getD i 0))
        (colorAtFactor20 P M*(i+1)) := by
  induction xs with
  | nil =>
    intro i hi
    have test : Eval P [.nat i,colorWords20 []] (.isnil (.var 1)) (.nat 1) 3 := Eval.isnil_nil (Eval.var rfl)
    refine ⟨6,?_,?_⟩
    · simpa only [colorAtBody20,List.getD_nil,Nat.size_zero,Nat.size_one] using
        (Eval.ite_pos (no:=.ite (.var 0) (.call 9850 [.bin .sub (.var 0) (.lit 1),.snd (.var 1)]) (.fst (.var 1)))
          (by decide : (1:Nat)≠0) test (Eval.lit _ 0))
    · unfold colorAtFactor20;nlinarith
  | cons x xs ih =>
    intro i hi
    let env:=[Value.nat i,colorWords20 (x::xs)]
    have test : Eval P env (.isnil (.var 1)) (.nat 0) 3 := Eval.isnil_pair (Eval.var rfl)
    cases i with
    | zero =>
      have inner : Eval P env (.ite (.var 0) (.call 9850 [.bin .sub (.var 0) (.lit 1),.snd (.var 1)]) (.fst (.var 1)))
          (.nat x) 5 := Eval.ite_zero (Eval.var rfl) (Eval.fst (Eval.var rfl))
      exact ⟨9,by simpa only [colorAtBody20,List.getD_cons_zero] using
        (Eval.ite_zero (yes:=.lit 0) test inner),by unfold colorAtFactor20;omega⟩
    | succ i =>
      obtain ⟨t,ev,bt⟩:=ih i (by omega)
      have fee : scalarCost .sub (i+1) 1≤scalarCeiling M := by
        exact scalarCost_bound .sub (i+1) 1 (M+2) (by omega) (by omega) (by simp only [evalOp];omega)
      have size : (i+1).size≤M :=
        (Nat.size_le.mpr (Nat.lt_two_pow_self (n:=i+1))).trans hi
      have sub : Eval P env (.bin .sub (.var 0) (.lit 1)) (.nat i) (3+scalarCost .sub (i+1) 1) := by
        simpa only [evalOp,Nat.add_sub_cancel,Nat.size_one] using
          (Eval.bin .sub (Eval.var (p:=P) (env:=env) (i:=0) rfl) (Eval.lit _ 1))
      have args : Evals P env [.bin .sub (.var 0) (.lit 1),.snd (.var 1)] [.nat i,colorWords20 xs]
          (9+scalarCost .sub (i+1) 1) := by
        convert (Evals.cons sub (Evals.cons (Eval.snd (Eval.var (p:=P) (env:=env) (i:=1) rfl)) (Evals.nil _))) using 1 <;> omega
      have inner:=Eval.ite_pos (no:=.fst (.var 1)) (by omega : i+1≠0)
        (Eval.var (p:=P) (env:=env) (i:=0) rfl) (Eval.call args code ev)
      refine ⟨16+scalarCost .sub (i+1) 1+t+P.length+(i+1).size,?_,?_⟩
      · convert Eval.ite_zero (yes:=.lit 0) test inner using 1 <;> omega
      · unfold colorAtFactor20 at *
        nlinarith

def liftContext20 (v y : Nat) (xs : List Nat) : Value :=
  .pair (.nat v) (.pair (.nat y) (colorWords20 xs))

def liftVertexBody20 : Expr := .letE (.call 9854 [.fst (.var 1),.fst (.snd (.var 1)),.var 0])
  (.call 9850 [.var 0,.snd (.snd (.var 2))])

def liftedWords20 {k : Nat} (v y : Fin (k+1)) (xs : List Nat) : List Nat :=
  (List.finRange (k+1)).map (fun u => xs.getD (ownerNat19 v.val y.val u.val) 0)

def liftVertexTime20 (P : Program) (n : Nat) : Nat :=
  ownerBudget19 n+colorAtFactor20 P n*(n+1)+2*P.length+50

theorem lift_vertex_execution20 {k : Nat} (P : Program)
    (h9850 : lookup P 9850=some colorAtBody20) (h9854 : lookup P 9854=some ownerBody19)
    (v y : Fin (k+1)) (hne : v≠y) (xs : List Nat) (u : Fin (k+1)) :
    BoundedRun P [.nat u.val,liftContext20 v.val y.val xs] liftVertexBody20
      (.nat (xs.getD (ownerNat19 v.val y.val u.val) 0)) (liftVertexTime20 P (k+1)) := by
  let owner:=ownerNat19 v.val y.val u.val
  let env0:=[Value.nat u.val,liftContext20 v.val y.val xs]
  let env1:=Value.nat owner::env0
  have ownerBound : owner≤k+1 := by dsimp only [owner];rw [owner_nat_source19 v y hne u];omega
  obtain ⟨ownerTicks,eo,bo⟩:=owner_execution19 P v.val y.val u.val
  have ownerPrice:=owner_tariff_bound19 v.val y.val u.val (k+1) v.isLt.le y.isLt.le u.isLt.le
  have ao : Evals P env0 [.fst (.var 1),.fst (.snd (.var 1)),.var 0]
      [.nat v.val,.nat y.val,.nat u.val] 12 :=
    Evals.cons (Eval.fst (Eval.var rfl)) (Evals.cons (Eval.fst (Eval.snd (Eval.var rfl)))
      (Evals.cons (Eval.var rfl) (Evals.nil _)))
  obtain ⟨tc,ec,bc⟩:=color_at_execution20 P h9850 (k+1) xs owner ownerBound
  have ac : Evals P env1 [.var 0,.snd (.snd (.var 2))] [.nat owner,colorWords20 xs] 9 :=
    Evals.cons (Eval.var rfl) (Evals.cons (Eval.snd (Eval.snd (Eval.var rfl))) (Evals.nil _))
  refine ⟨12+ownerTicks+P.length+1+(9+tc+P.length+1)+1,?_,?_⟩
  · exact Eval.letE (Eval.call ao h9854 eo) (Eval.call ac h9850 ec)
  · have source:=bc.trans (Nat.mul_le_mul_left _ (Nat.add_le_add_right ownerBound 1))
    unfold liftVertexTime20
    omega

def liftMapBody20 : Expr := mapLoopBody 9852 9851
def liftBody20 : Expr := .letE (.call 101 [.var 3])
  (.call 9852 [.var 0,.pair (.var 1) (.pair (.var 2) (.var 3))])

def liftTime20 (P : Program) (n : Nat) : Nat :=
  rangeTime P n+loopFactor P (liftVertexTime20 P n)*(4*n+1)+2*P.length+50

def reconstructionEntries20 : Program :=
  [(9850,colorAtBody20),(9851,liftVertexBody20),(9852,liftMapBody20),(9853,liftBody20),(9854,ownerBody19)]
def reconstructionProgram20 : Program := GeometryRAM20.geometryProgram20++reconstructionEntries20

theorem lift_materialized_execution20 {k : Nat} (v y : Fin (k+1)) (hne : v≠y) (xs : List Nat) :
    BoundedRun reconstructionProgram20 [.nat v.val,.nat y.val,colorWords20 xs,.nat (k+1)] liftBody20
      (colorWords20 (liftedWords20 v y xs)) (liftTime20 reconstructionProgram20 (k+1)) := by
  let P:=reconstructionProgram20
  let f:=fun u:Fin (k+1) => (xs.getD (ownerNat19 v.val y.val u.val) 0,1)
  have each : ∀u∈List.finRange (k+1),BoundedRun P [.nat u.val,liftContext20 v.val y.val xs] liftVertexBody20
      (.nat (f u).1) (liftVertexTime20 P (k+1)*(f u).2) := by
    intro u member
    simpa only [f,Nat.mul_one] using lift_vertex_execution20 P rfl rfl v y hne xs u
  obtain ⟨tm,em,bm⟩:=map_loop_execution P 9852 9851 liftVertexBody20 rfl rfl
    (fun u:Fin (k+1) => Value.nat u.val) Value.nat f (List.finRange (k+1))
    (liftContext20 v.val y.val xs) (liftVertexTime20 P (k+1)) each
  have bound:=Costed.mapM_bound f (List.finRange (k+1)) 1 (by intros;exact le_rfl)
  simp only [List.length_finRange] at bound
  have exactBound : (Costed.mapM f (List.finRange (k+1))).2≤4*(k+1)+1 := by nlinarith
  have mbound:=bm.trans (Nat.mul_le_mul_left _ exactBound)
  have er:=range_body_execution P rfl rfl (k+1)
  rw [←List.map_coe_finRange] at er
  simp only [List.map_map,Function.comp_def] at er
  let env0:=[Value.nat v.val,.nat y.val,colorWords20 xs,.nat (k+1)]
  let env1:=listVal ((List.finRange (k+1)).map (fun u => Value.nat u.val))::env0
  have ar : Evals P env0 [.var 3] [.nat (k+1)] 6 := Evals.cons (Eval.var rfl) (Evals.nil _)
  have am : Evals P env1 [.var 0,.pair (.var 1) (.pair (.var 2) (.var 3))]
      [listVal ((List.finRange (k+1)).map (fun u => Value.nat u.val)),liftContext20 v.val y.val xs] 15 :=
    Evals.cons (Eval.var rfl) (Evals.cons (Eval.pair (Eval.var rfl)
      (Eval.pair (Eval.var rfl) (Eval.var rfl))) (Evals.nil _))
  refine ⟨6+rangeTime P (k+1)+P.length+1+(15+tm+P.length+1)+1,?_,?_⟩
  · have ev:=Eval.letE (Eval.call ar (show lookup P 101=some rangeBody from rfl) er)
      (Eval.call am (show lookup P 9852=some liftMapBody20 from rfl) em)
    simpa only [liftBody20,colorWords20,liftedWords20,Costed.mapM_value,List.map_map,Function.comp_def,f] using ev
  · change 6+rangeTime P (k+1)+P.length+1+(15+tm+P.length+1)+1≤liftTime20 P (k+1)
    unfold liftTime20
    omega

end SmallDiameterColoring.D3C65.Reconstruction20
