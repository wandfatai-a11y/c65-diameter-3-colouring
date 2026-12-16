import SmallDiameterColoring.SATPivot14

namespace SmallDiameterColoring.SIM14.SAT

open Arithmetic

def pieceTag15 {n : Nat} : TwoSAT.Piece n → Nat
  | .base _ => 0 | .positive _ => 1 | .negative _ => 2 | .taut => 3

def piecePayload15 {n : Nat} : TwoSAT.Piece n → Value
  | .base cl => clauseVal cl | .positive a => atomVal a | .negative a => atomVal a | .taut => .nil

theorem pieceVal_fields15 {n : Nat} (x : TwoSAT.Piece n) :
    pieceVal x=.pair (.nat (pieceTag15 x)) (piecePayload15 x) := by cases x <;> rfl

def selectAfter15 (tag : Nat) : Expr :=
  .ite (.bin .eq (.fst (.var 1)) (.lit tag)) (.pair (.snd (.var 1)) (.var 0)) (.var 0)

def selected15 {n : Nat} (tag : Nat) (piece : TwoSAT.Piece n) (rest : List Value) : List Value :=
  if pieceTag15 piece=tag then piecePayload15 piece::rest else rest

theorem selectAfter_execution15 (p : Program) {n : Nat} (tag : Nat) (htag : tag≤3)
    (piece : TwoSAT.Piece n) (rest : List Value) (old : Value) :
    ∃ t, Eval p [listVal rest,pieceVal piece,old] (selectAfter15 tag)
      (listVal (selected15 tag piece rest)) t ∧ t≤50+scalarCeiling 3 := by
  have ht : pieceTag15 piece≤3 := by cases piece <;> simp [pieceTag15]
  have hsize : tag.size≤3 := (Nat.size_le.mpr (Nat.lt_two_pow_self (n := tag))).trans htag
  have hscalar : scalarCost .eq (pieceTag15 piece) tag≤scalarCeiling 3 := by
    apply scalarCost_bound .eq _ _ (3+2) <;> try omega
    simp [evalOp]
    split <;> omega
  have hleft : Eval p [listVal rest,pieceVal piece,old] (.fst (.var 1))
      (.nat (pieceTag15 piece)) 3 := by
    rw [pieceVal_fields15]
    exact Eval.fst (Eval.var rfl)
  have hc := Eval.bin .eq hleft (Eval.lit [listVal rest,pieceVal piece,old] tag)
  by_cases he : pieceTag15 piece=tag
  · have hc' : Eval p [listVal rest,pieceVal piece,old]
        (.bin .eq (.fst (.var 1)) (.lit tag)) (.nat 1)
        (3+(tag.size+1)+scalarCost .eq (pieceTag15 piece) tag) := by simpa [evalOp,he] using hc
    have hhead : Eval p [listVal rest,pieceVal piece,old] (.snd (.var 1)) (piecePayload15 piece) 3 := by
      rw [pieceVal_fields15]
      exact Eval.snd (Eval.var rfl)
    have hp := Eval.pair hhead (Eval.var (p := p) (rfl : ([listVal rest,pieceVal piece,old] : List Value)[0]?=some (listVal rest)))
    have hh := Eval.ite_pos (no := .var 0) (by decide : (1:Nat)≠0) hc' hp
    refine ⟨3+(tag.size+1)+scalarCost .eq (pieceTag15 piece) tag+5+1+1,?_,?_⟩
    · simpa [selectAfter15,selected15,he,listVal] using hh
    · omega
  · have hc' : Eval p [listVal rest,pieceVal piece,old]
        (.bin .eq (.fst (.var 1)) (.lit tag)) (.nat 0)
        (3+(tag.size+1)+scalarCost .eq (pieceTag15 piece) tag) := by simpa [evalOp,he] using hc
    have hh := Eval.ite_zero (yes := .pair (.snd (.var 1)) (.var 0)) hc'
      (Eval.var (p := p) (rfl : ([listVal rest,pieceVal piece,old] : List Value)[0]?=some (listVal rest)))
    refine ⟨3+(tag.size+1)+scalarCost .eq (pieceTag15 piece) tag+1+1,?_,?_⟩
    · simpa [selectAfter15,selected15,he] using hh
    · omega

def partitionBody15 (tag label : Nat) : Expr :=
  .ite (.isnil (.var 0)) .nil
    (.letE (.call 156 [.fst (.var 0)])
      (.letE (.call label [.snd (.var 1)]) (selectAfter15 tag)))

def partitionValues15 {n : Nat} (tag : Nat) : TwoSAT.Formula (n+1) → List Value
  | [] => []
  | cl::rest => selected15 tag (TwoSAT.splitClauseC cl).1 (partitionValues15 tag rest)

def partitionFactor15 (p : Program) (n : Nat) : Nat :=
  splitBudget p n+2*p.length+100+scalarCeiling 3

theorem partition_body_execution15 (p : Program)
    (hl : lookup p 155=some lowerBody) (hs : lookup p 156=some splitBody)
    (tag label : Nat) (htag : tag≤3) (hp : lookup p label=some (partitionBody15 tag label))
    {n : Nat} (f : TwoSAT.Formula (n+1)) :
    ∃ t, Eval p [formulaVal f] (partitionBody15 tag label) (listVal (partitionValues15 tag f)) t ∧
      t≤(f.length+1)*partitionFactor15 p n := by
  induction f with
  | nil =>
    have hc : Eval p [formulaVal (n := n+1) []] (.isnil (.var 0)) (.nat 1) 2 :=
      Eval.isnil_nil (Eval.var rfl)
    have h := Eval.ite_pos (no := .letE (.call 156 [.fst (.var 0)])
      (.letE (.call label [.snd (.var 1)]) (selectAfter15 tag))) (by decide : (1:Nat)≠0) hc (Eval.nil _)
    refine ⟨5,?_,?_⟩
    · simpa [partitionBody15,partitionValues15,listVal] using h
    · simp only [List.length_nil,Nat.zero_add,Nat.one_mul]
      unfold partitionFactor15 splitBudget
      omega
  | cons cl rest ih =>
    obtain ⟨tc,htc,hbc⟩ := split_body_execution p hl cl
    have hac : Evals p [formulaVal (cl::rest)] [.fst (.var 0)] [clauseVal cl] 4 :=
      Evals.cons (Eval.fst (Eval.var rfl)) (Evals.nil _)
    have hcall := Eval.call hac hs htc
    obtain ⟨tr,htr,hbr⟩ := ih
    have har : Evals p [pieceVal (TwoSAT.splitClauseC cl).1,formulaVal (cl::rest)]
        [.snd (.var 1)] [formulaVal rest] 5 :=
      Evals.cons (Eval.snd (Eval.var rfl)) (Evals.nil _)
    have hrcall := Eval.call har hp htr
    obtain ⟨ta,hta,hba⟩ := selectAfter_execution15 p tag htag (TwoSAT.splitClauseC cl).1
      (partitionValues15 tag rest) (formulaVal (cl::rest))
    have hc : Eval p [formulaVal (cl::rest)] (.isnil (.var 0)) (.nat 0) 2 :=
      Eval.isnil_pair (Eval.var rfl)
    have h := Eval.ite_zero (yes := .nil) hc (Eval.letE hcall (Eval.letE hrcall hta))
    refine ⟨_,h,?_⟩
    unfold partitionFactor15 at *
    simp only [List.length_cons]
    nlinarith

def basesBody15 : Expr := partitionBody15 0 160
def negativesBody15 : Expr := partitionBody15 2 161

theorem partition_bases15 {n : Nat} (f : TwoSAT.Formula (n+1)) :
    partitionValues15 0 f=((TwoSAT.basesC f).1.map clauseVal) := by
  induction f with
  | nil => rfl
  | cons cl rest ih =>
    cases he : (TwoSAT.splitClauseC cl).1 <;>
      simp [partitionValues15,selected15,pieceTag15,piecePayload15,
        TwoSAT.basesC,Costed.filterMapM,he,ih]

theorem partition_negatives15 {n : Nat} (f : TwoSAT.Formula (n+1)) :
    partitionValues15 2 f=((TwoSAT.negativesC f).1.map atomVal) := by
  induction f with
  | nil => rfl
  | cons cl rest ih =>
    cases he : (TwoSAT.splitClauseC cl).1 <;>
      simp [partitionValues15,selected15,pieceTag15,piecePayload15,
        TwoSAT.negativesC,Costed.filterMapM,he,ih]

theorem bases_body_execution15 (p : Program)
    (hl : lookup p 155=some lowerBody) (hs : lookup p 156=some splitBody)
    (hp : lookup p 160=some basesBody15) {n : Nat} (f : TwoSAT.Formula (n+1)) :
    ∃ t, Eval p [formulaVal f] basesBody15 (formulaVal (TwoSAT.basesC f).1) t ∧
      t≤(f.length+1)*partitionFactor15 p n := by
  simpa [basesBody15,partition_bases15,formulaVal] using
    partition_body_execution15 p hl hs 0 160 (by decide) hp f

theorem negatives_body_execution15 (p : Program)
    (hl : lookup p 155=some lowerBody) (hs : lookup p 156=some splitBody)
    (hp : lookup p 161=some negativesBody15) {n : Nat} (f : TwoSAT.Formula (n+1)) :
    ∃ t, Eval p [formulaVal f] negativesBody15 (atomsVal (TwoSAT.negativesC f).1) t ∧
      t≤(f.length+1)*partitionFactor15 p n := by
  simpa [negativesBody15,partition_negatives15,atomsVal] using
    partition_body_execution15 p hl hs 2 161 (by decide) hp f

-- The full Cartesian product is built, including duplicate resolvents.
def crossRowBody15 : Expr :=
  .ite (.isnil (.var 1)) .nil
    (.pair (.pair (.var 0) (.fst (.var 1))) (.call 162 [.var 0,.snd (.var 1)]))

def crossRowTime15 (p : Program) (m : Nat) : Nat := 6+m*(p.length+18)

theorem crossRow_body_execution15 (p : Program) (hp : lookup p 162=some crossRowBody15)
    (a : Value) (qs : List Value) :
    Eval p [a,listVal qs] crossRowBody15 (listVal (qs.map (Value.pair a))) (crossRowTime15 p qs.length) := by
  induction qs with
  | nil =>
    have hc : Eval p [a,listVal []] (.isnil (.var 1)) (.nat 1) 3 := Eval.isnil_nil (Eval.var rfl)
    have h := Eval.ite_pos (no := .pair (.pair (.var 0) (.fst (.var 1))) (.call 162 [.var 0,.snd (.var 1)]))
      (by decide : (1:Nat)≠0) hc (Eval.nil _)
    simpa [crossRowBody15,crossRowTime15,listVal] using h
  | cons q qs ih =>
    have hc : Eval p [a,listVal (q::qs)] (.isnil (.var 1)) (.nat 0) 3 := Eval.isnil_pair (Eval.var rfl)
    have hh : Eval p [a,listVal (q::qs)] (.pair (.var 0) (.fst (.var 1))) (.pair a q) 5 :=
      Eval.pair (Eval.var rfl) (Eval.fst (Eval.var rfl))
    have ha : Evals p [a,listVal (q::qs)] [.var 0,.snd (.var 1)] [a,listVal qs] 7 :=
      Evals.cons (Eval.var rfl) (Evals.cons (Eval.snd (Eval.var rfl)) (Evals.nil _))
    have h := Eval.ite_zero (yes := .nil) hc (Eval.pair hh (Eval.call ha hp ih))
    convert h using 1 <;> simp [crossRowBody15,crossRowTime15,listVal] <;> ring

def crossBody15 : Expr :=
  .ite (.isnil (.var 0)) .nil
    (.letE (.call 162 [.fst (.var 0),.var 1])
      (.letE (.call 163 [.snd (.var 1),.var 2]) (.call 100 [.var 1,.var 0])))

def crossValues15 (ps qs : List Value) : List Value := ps.flatMap (fun p => qs.map (Value.pair p))

def crossTime15 (p : Program) (l m : Nat) : Nat :=
  5+l*(crossRowTime15 p m+appendTime p m+3*p.length+30)

theorem cross_body_execution15 (p : Program) (hr : lookup p 162=some crossRowBody15)
    (hc : lookup p 163=some crossBody15) (ha : lookup p 100=some appendBody)
    (ps qs : List Value) :
    Eval p [listVal ps,listVal qs] crossBody15 (listVal (crossValues15 ps qs)) (crossTime15 p ps.length qs.length) := by
  induction ps with
  | nil =>
    have hx : Eval p [listVal [],listVal qs] (.isnil (.var 0)) (.nat 1) 2 := Eval.isnil_nil (Eval.var rfl)
    have h := Eval.ite_pos (no := .letE (.call 162 [.fst (.var 0),.var 1])
      (.letE (.call 163 [.snd (.var 1),.var 2]) (.call 100 [.var 1,.var 0])))
      (by decide : (1:Nat)≠0) hx (Eval.nil _)
    simpa [crossBody15,crossTime15,crossValues15,listVal] using h
  | cons a ps ih =>
    let row := qs.map (Value.pair a)
    let tail := crossValues15 ps qs
    have hra : Evals p [listVal (a::ps),listVal qs] [.fst (.var 0),.var 1] [a,listVal qs] 7 :=
      Evals.cons (Eval.fst (Eval.var rfl)) (Evals.cons (Eval.var rfl) (Evals.nil _))
    have hrow := Eval.call hra hr (crossRow_body_execution15 p hr a qs)
    have hca : Evals p [listVal row,listVal (a::ps),listVal qs] [.snd (.var 1),.var 2]
        [listVal ps,listVal qs] 9 :=
      Evals.cons (Eval.snd (Eval.var rfl)) (Evals.cons (Eval.var rfl) (Evals.nil _))
    have htail := Eval.call hca hc ih
    have haa : Evals p [listVal tail,listVal row,listVal (a::ps),listVal qs]
        [.var 1,.var 0] [listVal row,listVal tail] 6 :=
      Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl) (Evals.nil _))
    have happ := Eval.call haa ha (append_body_execution p ha row tail)
    have hx : Eval p [listVal (a::ps),listVal qs] (.isnil (.var 0)) (.nat 0) 2 := Eval.isnil_pair (Eval.var rfl)
    have h := Eval.ite_zero (yes := .nil) hx (Eval.letE hrow (Eval.letE htail happ))
    convert h using 1 <;> simp [crossBody15,crossTime15,crossValues15,List.flatMap_cons,
      row,tail,listVal,List.foldr_append] <;> ring

def sourceCross15 {n : Nat} (ps qs : List (TwoSAT.Atom n)) : TwoSAT.Formula n :=
  ps.flatMap (fun a => qs.map (fun b => (a,b)))

theorem cross_values_atoms15 {n : Nat} (ps qs : List (TwoSAT.Atom n)) :
    crossValues15 (ps.map atomVal) (qs.map atomVal)=(sourceCross15 ps qs).map clauseVal := by
  induction ps with
  | nil => rfl
  | cons a ps ih =>
    change (qs.map atomVal).map (Value.pair (atomVal a))++crossValues15 (ps.map atomVal) (qs.map atomVal)=_
    rw [ih]
    simp [sourceCross15,List.map_append,List.map_map,Function.comp_def,clauseVal]

def eliminateBody15 : Expr :=
  .letE (.call 160 [.var 0])
    (.letE (.call 157 [.var 1])
      (.letE (.call 161 [.var 2])
        (.letE (.call 163 [.var 1,.var 0]) (.call 100 [.var 3,.var 0]))))

def eliminationBudget15 (p : Program) (n m : Nat) : Nat :=
  (m+1)*(2*partitionFactor15 p n+positiveFactor p n)+
  crossTime15 p m m+appendTime p m+5*p.length+35

theorem crossTime_mono15 (p : Program) {l m L M : Nat} (hl : l≤L) (hm : m≤M) :
    crossTime15 p l m≤crossTime15 p L M := by
  unfold crossTime15 crossRowTime15 appendTime
  gcongr

theorem eliminate_parts15 {n : Nat} (f : TwoSAT.Formula (n+1)) :
    (TwoSAT.eliminateC f).1=(TwoSAT.basesC f).1++
      sourceCross15 (TwoSAT.positivesC f).1 (TwoSAT.negativesC f).1 := by
  simp only [TwoSAT.eliminateC,(Exec.appendC_spec _ _).1,Costed.flatMapM_value,Costed.mapM_value,Costed.ret]
  rfl

theorem eliminate_body_execution15 (p : Program)
    (hl : lookup p 155=some lowerBody) (hs : lookup p 156=some splitBody)
    (hb : lookup p 160=some basesBody15) (hp : lookup p 157=some positivesBody)
    (hn : lookup p 161=some negativesBody15) (hr : lookup p 162=some crossRowBody15)
    (hc : lookup p 163=some crossBody15) (ha : lookup p 100=some appendBody)
    {n : Nat} (f : TwoSAT.Formula (n+1)) :
    ∃ t, Eval p [formulaVal f] eliminateBody15 (formulaVal (TwoSAT.eliminateC f).1) t ∧
      t≤eliminationBudget15 p n f.length := by
  let bs := (TwoSAT.basesC f).1
  let ps := (TwoSAT.positivesC f).1
  let qs := (TwoSAT.negativesC f).1
  let cs := sourceCross15 ps qs
  obtain ⟨tb,htb,hbb⟩ := bases_body_execution15 p hl hs hb f
  obtain ⟨tp,htp,hbp⟩ := positives_body_execution p hl hs hp f
  obtain ⟨tq,htq,hbq⟩ := negatives_body_execution15 p hl hs hn f
  have hba : Evals p [formulaVal f] [.var 0] [formulaVal f] 3 := Evals.cons (Eval.var rfl) (Evals.nil _)
  have hbc := Eval.call hba hb htb
  have hpa : Evals p [formulaVal bs,formulaVal f] [.var 1] [formulaVal f] 4 := Evals.cons (Eval.var rfl) (Evals.nil _)
  have hpc := Eval.call hpa hp htp
  have hna : Evals p [atomsVal ps,formulaVal bs,formulaVal f] [.var 2] [formulaVal f] 5 :=
    Evals.cons (Eval.var rfl) (Evals.nil _)
  have hnc := Eval.call hna hn htq
  have hcross := cross_body_execution15 p hr hc ha (ps.map atomVal) (qs.map atomVal)
  rw [cross_values_atoms15] at hcross
  have hca : Evals p [atomsVal qs,atomsVal ps,formulaVal bs,formulaVal f] [.var 1,.var 0]
      [atomsVal ps,atomsVal qs] 6 :=
    Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl) (Evals.nil _))
  have hcc := Eval.call hca hc hcross
  have happ := append_body_execution p ha (bs.map clauseVal) (cs.map clauseVal)
  have haa : Evals p [formulaVal cs,atomsVal qs,atomsVal ps,formulaVal bs,formulaVal f] [.var 3,.var 0]
      [formulaVal bs,formulaVal cs] 8 :=
    Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl) (Evals.nil _))
  have hac := Eval.call haa ha happ
  have h := Eval.letE hbc (Eval.letE hpc (Eval.letE hnc (Eval.letE hcc hac)))
  refine ⟨tb+tp+tq+crossTime15 p ps.length qs.length+appendTime p bs.length+5*p.length+35,?_,?_⟩
  · convert h using 1 <;>
      simp only [eliminateBody15,formulaVal,atomsVal,bs,ps,qs,cs,eliminate_parts15,List.map_append,List.length_map] <;> ring
  · have hparts := TwoSAT.parts_length f
    have hbl : bs.length≤f.length := by simpa [bs,(TwoSAT.basesC_spec f).1] using hparts.1
    have hpl : ps.length≤f.length := by simpa [ps,(TwoSAT.positivesC_spec f).1] using hparts.2.1
    have hql : qs.length≤f.length := by simpa [qs,(TwoSAT.negativesC_spec f).1] using hparts.2.2
    have hcm := crossTime_mono15 p hpl hql
    have ham : appendTime p bs.length≤appendTime p f.length := by unfold appendTime; gcongr
    dsimp [eliminationBudget15]
    simp only [List.length_map] at *
    nlinarith

def eliminationFactor15 (p : Program) (n : Nat) : Nat :=
  2*partitionFactor15 p n+positiveFactor p n+20*p.length+200

theorem eliminationBudget_polynomial15 (p : Program) (n m : Nat) :
    eliminationBudget15 p n m≤eliminationFactor15 p n*(m+1)^2 := by
  unfold eliminationBudget15 eliminationFactor15 crossTime15 crossRowTime15 appendTime
  ring_nf
  omega

theorem bases_source_lower15 {n : Nat} (f : TwoSAT.Formula (n+1)) :
    f.length+1≤(TwoSAT.basesC f).2 := by
  induction f with
  | nil => rfl
  | cons cl rest ih =>
    simp only [TwoSAT.basesC,Costed.filterMapM,List.length_cons] at ih ⊢
    omega

theorem eliminate_source_lower15 {n : Nat} (f : TwoSAT.Formula (n+1)) :
    f.length+1≤(TwoSAT.eliminateC f).2 := by
  have h := bases_source_lower15 f
  simp only [TwoSAT.eliminateC]
  omega

theorem eliminate_source_execution15 (p : Program)
    (hl : lookup p 155=some lowerBody) (hs : lookup p 156=some splitBody)
    (hb : lookup p 160=some basesBody15) (hp : lookup p 157=some positivesBody)
    (hn : lookup p 161=some negativesBody15) (hr : lookup p 162=some crossRowBody15)
    (hc : lookup p 163=some crossBody15) (ha : lookup p 100=some appendBody)
    {n : Nat} (f : TwoSAT.Formula (n+1)) :
    ∃ t, Eval p [formulaVal f] eliminateBody15 (formulaVal (TwoSAT.eliminateC f).1) t ∧
      t≤eliminationFactor15 p n*((TwoSAT.eliminateC f).2+1)^2 := by
  obtain ⟨t,ht,hbnd⟩ := eliminate_body_execution15 p hl hs hb hp hn hr hc ha f
  have hlen := eliminate_source_lower15 f
  have hpow := Nat.pow_le_pow_left (show f.length+1≤(TwoSAT.eliminateC f).2+1 by omega) 2
  exact ⟨t,ht,hbnd.trans ((eliminationBudget_polynomial15 p n f.length).trans (Nat.mul_le_mul_left _ hpow))⟩

end SmallDiameterColoring.SIM14.SAT
