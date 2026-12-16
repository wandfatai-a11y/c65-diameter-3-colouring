import SmallDiameterColoring.C65GainControlData21

namespace SmallDiameterColoring.D3C65.Gain.Control21
open Exec SIM14 SIM14.Propagation SIM14.Arithmetic SIM14.Catalog20 SIM14.Family15
open Reconstruction19 Reconstruction20 Physical19 Physical20 Phase18 FiniteQuotient18
set_option maxRecDepth 12000
set_option maxHeartbeats 2000000

def paletteWords21 (h : Palette) : PaletteWords19 :=
  ⟨[h 0,h 1,h 2],rfl,h,by intro a;fin_cases a <;> rfl⟩

def colorListWords21 (xs : List Color) : List Nat := xs.map Fin.val

theorem color_list_query21 (xs : List Color) (i : Nat) :
    (colorListWords21 xs).getD i 0=(xs.getD i 0).val := by
  induction xs generalizing i with
  | nil => rfl
  | cons a xs ih => cases i with
    | zero => rfl
    | succ i => simpa only [colorListWords21,List.map_cons,List.getD_cons_succ] using ih i

def gainLiftContext21 (x y : Nat) (p : PaletteWords19) (xs : List Color) : Value :=
  .pair (.nat x) (.pair (.nat y) (.pair (tripleValue20 (paletteTriple20 p))
    (colorWords20 (colorListWords21 xs))))

/-- Owner lookup, a linear child-color lookup and an explicit three-word palette
query. The mathematical permutation is not an operational argument. -/
def gainLiftVertexBody21 : Expr :=
  .letE (.call 9854 [.fst (.var 1),.fst (.snd (.var 1)),.var 0])
    (.letE (.call 9850 [.var 0,.snd (.snd (.snd (.var 2)))])
      (.call 13000 [.fst (.snd (.var 3)),.var 2,.var 0,.fst (.snd (.snd (.var 3)))]))

def gainLiftVertexTime21 (P : Program) (n : Nat) : Nat :=
  ownerBudget19 n+colorAtFactor20 P n*(n+1)+paletteTariff20 n+3*P.length+200

def gainVertexWord21 {k : Nat} (x y : Fin (k+1)) (p : PaletteWords19)
    (xs : List Color) (u : Fin (k+1)) : Nat :=
  (if u=y then p.spec (xs.getD (ownerNat19 x.val y.val u.val) 0)
    else xs.getD (ownerNat19 x.val y.val u.val) 0).val

theorem gain_lift_vertex_execution21 {k : Nat} (P : Program)
    (h9850:lookup P 9850=some colorAtBody20) (h9854:lookup P 9854=some ownerBody19)
    (h13000:lookup P 13000=some paletteBody20)
    (x y : Fin (k+1)) (ne:x≠y) (p : PaletteWords19) (xs : List Color) (u : Fin (k+1)) :
    BoundedRun P [.nat u.val,gainLiftContext21 x.val y.val p xs] gainLiftVertexBody21
      (.nat (gainVertexWord21 x y p xs u)) (gainLiftVertexTime21 P (k+1)) := by
  let owned:=ownerNat19 x.val y.val u.val
  let a:=xs.getD owned 0
  let env0:=[Value.nat u.val,gainLiftContext21 x.val y.val p xs]
  let env1:=Value.nat owned::env0
  let env2:=Value.nat a.val::env1
  have ownerBound:owned≤k+1 := by
    dsimp only [owned];rw [owner_nat_source19 x y ne u];omega
  obtain ⟨ownerTicks,eo,bo⟩:=owner_execution19 P x.val y.val u.val
  have ownerPrice:=owner_tariff_bound19 x.val y.val u.val (k+1) x.isLt.le y.isLt.le u.isLt.le
  have ownerArgs:Evals P env0 [.fst (.var 1),.fst (.snd (.var 1)),.var 0]
      [.nat x.val,.nat y.val,.nat u.val] 12 :=
    Evals.cons (Eval.fst (Eval.var rfl)) (Evals.cons (Eval.fst (Eval.snd (Eval.var rfl)))
      (Evals.cons (Eval.var rfl) (Evals.nil _)))
  obtain ⟨tc,ec,bc⟩:=color_at_execution20 P h9850 (k+1) (colorListWords21 xs) owned ownerBound
  rw [color_list_query21] at ec
  have colorArgs:Evals P env1 [.var 0,.snd (.snd (.snd (.var 2)))]
      [.nat owned,colorWords20 (colorListWords21 xs)] 10 :=
    Evals.cons (Eval.var rfl) (Evals.cons (Eval.snd (Eval.snd (Eval.snd (Eval.var rfl)))) (Evals.nil _))
  obtain ⟨tp,ep,bp⟩:=palette_execution20 P p y u a
  have paletteArgs:Evals P env2 [.fst (.snd (.var 3)),.var 2,.var 0,.fst (.snd (.snd (.var 3)))]
      [.nat y.val,.nat u.val,.nat a.val,tripleValue20 (paletteTriple20 p)] 22 :=
    Evals.cons (Eval.fst (Eval.snd (Eval.var rfl)))
      (Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl)
        (Evals.cons (Eval.fst (Eval.snd (Eval.snd (Eval.var rfl)))) (Evals.nil _))))
  have run:=Eval.letE (Eval.call ownerArgs h9854 eo)
    (Eval.letE (Eval.call colorArgs h9850 ec) (Eval.call paletteArgs h13000 ep))
  refine ⟨(12+ownerTicks+P.length+1)+((10+tc+P.length+1)+(22+tp+P.length+1)+1)+1,?_,?_⟩
  · simpa only [gainLiftVertexBody21,gainVertexWord21,env0,env1,env2,owned,a] using run
  · have query:=bc.trans (Nat.mul_le_mul_left _ (Nat.add_le_add_right ownerBound 1))
    unfold gainLiftVertexTime21
    omega

def gainLiftWords21 {k : Nat} (x y : Fin (k+1)) (p : PaletteWords19) (xs : List Color) : List Nat :=
  (List.finRange (k+1)).map (gainVertexWord21 x y p xs)

theorem gain_lift_words_source21 {k : Nat} (x y : Fin (k+1)) (ne:x≠y)
    (p : PaletteWords19) (f : Coloring k) :
    gainLiftWords21 x y p ((List.finRange k).map f)=
      coloringWords20 (mergeLift18 x y ne p.spec f) := by
  unfold gainLiftWords21 coloringWords20
  apply List.map_congr_left
  intro u member
  have queried:(((List.finRange k).map f).getD (owner18 x y ne u).val 0)=f (owner18 x y ne u) := by
    have h: (owner18 x y ne u).val<((List.finRange k).map f).length := by simp
    rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem h]
    simp
  simp only [gainVertexWord21,owner_nat_source19 x y ne u,queried,mergeLift18,lift,mergePalettes18]
  split <;> rfl

def gainLiftMapBody21 : Expr := mapLoopBody 13002 13001

-- [x,y,three palette words,child color words,parent size]
def gainLiftBody21 : Expr := .letE (.call 101 [.var 4])
  (.call 13002 [.var 0,.pair (.var 1) (.pair (.var 2) (.pair (.var 3) (.var 4)))])

def gainReconstructionEntries21 : Program :=
  [(13000,paletteBody20),(13001,gainLiftVertexBody21),(13002,gainLiftMapBody21),(13003,gainLiftBody21)]

def gainReconstructionProgram21 : Program := reconstructionProgram20++gainReconstructionEntries21

def gainLiftTime21 (P : Program) (n : Nat) : Nat :=
  rangeTime P n+loopFactor P (gainLiftVertexTime21 P n)*(4*n+1)+2*P.length+100

theorem gain_lift_materialized_execution21 {k : Nat} (x y : Fin (k+1)) (ne:x≠y)
    (p : PaletteWords19) (xs : List Color) :
    BoundedRun gainReconstructionProgram21
      [.nat x.val,.nat y.val,tripleValue20 (paletteTriple20 p),colorWords20 (colorListWords21 xs),.nat (k+1)]
      gainLiftBody21 (colorWords20 (gainLiftWords21 x y p xs))
      (gainLiftTime21 gainReconstructionProgram21 (k+1)) := by
  let P:=gainReconstructionProgram21
  let f:=fun u:Fin (k+1) => (gainVertexWord21 x y p xs u,1)
  have each:∀u∈List.finRange (k+1),BoundedRun P [.nat u.val,gainLiftContext21 x.val y.val p xs]
      gainLiftVertexBody21 (.nat (f u).1) (gainLiftVertexTime21 P (k+1)*(f u).2) := by
    intro u member
    simpa only [f,Nat.mul_one] using gain_lift_vertex_execution21 P rfl rfl rfl x y ne p xs u
  obtain ⟨tm,em,bm⟩:=map_loop_execution P 13002 13001 gainLiftVertexBody21 rfl rfl
    (fun u:Fin (k+1) => Value.nat u.val) Value.nat f (List.finRange (k+1))
    (gainLiftContext21 x.val y.val p xs) (gainLiftVertexTime21 P (k+1)) each
  have bound:=Costed.mapM_bound f (List.finRange (k+1)) 1 (by intros;exact le_rfl)
  simp only [List.length_finRange] at bound
  have exactBound:(Costed.mapM f (List.finRange (k+1))).2≤4*(k+1)+1 := by nlinarith
  have mbound:=bm.trans (Nat.mul_le_mul_left _ exactBound)
  have er:=range_body_execution P rfl rfl (k+1)
  rw [←List.map_coe_finRange] at er
  simp only [List.map_map,Function.comp_def] at er
  let env0:=[Value.nat x.val,.nat y.val,tripleValue20 (paletteTriple20 p),colorWords20 (colorListWords21 xs),.nat (k+1)]
  let env1:=listVal ((List.finRange (k+1)).map (fun u => Value.nat u.val))::env0
  have ar:Evals P env0 [.var 4] [.nat (k+1)] 7 := Evals.cons (Eval.var rfl) (Evals.nil _)
  have am:Evals P env1 [.var 0,.pair (.var 1) (.pair (.var 2) (.pair (.var 3) (.var 4)))]
      [listVal ((List.finRange (k+1)).map (fun u => Value.nat u.val)),gainLiftContext21 x.val y.val p xs] 21 :=
    Evals.cons (Eval.var rfl) (Evals.cons (Eval.pair (Eval.var rfl)
      (Eval.pair (Eval.var rfl) (Eval.pair (Eval.var rfl) (Eval.var rfl)))) (Evals.nil _))
  refine ⟨7+rangeTime P (k+1)+P.length+1+(21+tm+P.length+1)+1,?_,?_⟩
  · have ev:=Eval.letE (Eval.call ar (show lookup P 101=some rangeBody from rfl) er)
      (Eval.call am (show lookup P 13002=some gainLiftMapBody21 from rfl) em)
    simpa only [gainLiftBody21,colorWords20,gainLiftWords21,Costed.mapM_value,List.map_map,Function.comp_def,f] using ev
  · change 7+rangeTime P (k+1)+P.length+1+(21+tm+P.length+1)+1≤gainLiftTime21 P (k+1)
    unfold gainLiftTime21
    omega

theorem gain_lift_time_polynomial21 (P : Program) (n : Nat) :
    gainLiftTime21 P n≤1000000000000000*(P.length+1)*(n+10)^8 := by
  have hr:=rangeTime_bound P n
  unfold gainLiftTime21 gainLiftVertexTime21 colorAtFactor20 ownerBudget19 loopFactor scalarCeiling paletteTariff20 at *
  generalize P.length=K at hr ⊢
  ring_nf at hr ⊢
  omega

theorem gain_merge_reconstruction_execution21 {k : Nat} (x y : Fin (k+1)) (ne:x≠y)
    (p : PaletteWords19) (f : Coloring k) :
    BoundedRun gainReconstructionProgram21
      [.nat x.val,.nat y.val,tripleValue20 (paletteTriple20 p),colorWords20 (coloringWords20 f),.nat (k+1)]
      gainLiftBody21 (colorWords20 (coloringWords20 (mergeLift18 x y ne p.spec f)))
      (1000000000000000*(gainReconstructionProgram21.length+1)*(k+1+10)^8) := by
  obtain ⟨t,ev,bt⟩:=gain_lift_materialized_execution21 x y ne p ((List.finRange k).map f)
  rw [gain_lift_words_source21 x y ne p f] at ev
  have words:colorListWords21 ((List.finRange k).map f)=coloringWords20 f := by
    simp only [colorListWords21,coloringWords20,List.map_map,Function.comp_def]
  rw [words] at ev
  exact ⟨t,ev,bt.trans (gain_lift_time_polynomial21 _ _)⟩

end SmallDiameterColoring.D3C65.Gain.Control21
