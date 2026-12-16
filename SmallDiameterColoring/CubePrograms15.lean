import SmallDiameterColoring.ParameterPrograms14

namespace SmallDiameterColoring.SIM14.Parameters

open Arithmetic

def cubeScanLabel : Nat := 102
def cubeCeilLabel : Nat := 103

def cubeTest : Expr := .bin .le (.var 1)
  (.bin .mul (.bin .mul (.var 0) (.var 0)) (.var 0))

def cubeScanBody : Expr :=
  .ite (.isnil (.var 1)) .nil
    (.letE (.fst (.var 1))
      (.ite cubeTest (.pair (.var 0) .nil)
        (.call cubeScanLabel [.var 1,.snd (.var 2)])))

def optionNatVal : Option Nat → Value
  | none => .nil
  | some k => .pair (.nat k) .nil

def cubeCeilBody : Expr :=
  .letE (.call rangeLabel [.bin .add (.var 0) (.lit 1)])
    (.letE (.call cubeScanLabel [.var 1,.var 0])
      (.ite (.isnil (.var 0)) (.var 2) (.fst (.var 0))))

def cubeScalar (target k : Nat) : Nat :=
  scalarCost .mul k k+scalarCost .mul (k*k) k+scalarCost .le target (k^3)

theorem cube_test_execution (p : Program) (target k : Nat) (tail : List Value) :
    Eval p (.nat k::.nat target::tail) cubeTest
      (.nat (if target≤k^3 then 1 else 0)) (5+cubeScalar target k) := by
  have hm := Eval.bin BinOp.mul
    (Eval.var (p := p) (rfl : (Value.nat k::.nat target::tail)[0]?=some (.nat k)))
    (Eval.var (p := p) (rfl : (Value.nat k::.nat target::tail)[0]?=some (.nat k)))
  have hc := Eval.bin BinOp.mul hm
    (Eval.var (p := p) (rfl : (Value.nat k::.nat target::tail)[0]?=some (.nat k)))
  have ht := Eval.bin BinOp.le
    (Eval.var (p := p) (rfl : (Value.nat k::.nat target::tail)[1]?=some (.nat target))) hc
  have hk : k*k*k=k^3 := by ring
  convert ht using 1 <;> simp only [cubeTest,cubeScalar,evalOp,hk] <;> ring

def cubeScanTime (p : Program) (target : Nat) : List Nat → Nat
  | [] => 6
  | k::ks => if target≤k^3 then 18+cubeScalar target k
    else cubeScanTime p target ks+p.length+24+cubeScalar target k

theorem cubeScan_body_execution (p : Program)
    (hp : lookup p cubeScanLabel=some cubeScanBody) (target : Nat) (xs : List Nat) :
    Eval p [.nat target,listVal (xs.map Value.nat)] cubeScanBody
      (optionNatVal (D2.cubeScanC target xs).1) (cubeScanTime p target xs) := by
  induction xs with
  | nil =>
    have h := Eval.ite_pos (yes := Expr.nil)
      (no := Expr.letE (.fst (.var 1)) (.ite cubeTest (.pair (.var 0) .nil)
        (.call cubeScanLabel [.var 1,.snd (.var 2)])))
      (by decide : (1 : Nat)≠0)
      (Eval.isnil_nil (Eval.var (p := p)
        (rfl : ([Value.nat target,listVal ([] : List Value)] : List Value)[1]?=some .nil)))
      (Eval.nil (p := p) [.nat target,listVal ([] : List Value)])
    simpa [cubeScanBody,cubeScanTime,D2.cubeScanC,optionNatVal,listVal] using h
  | cons k ks ih =>
    have head : Eval p [.nat target,listVal ((k::ks).map Value.nat)] (.fst (.var 1)) (.nat k) 3 :=
      Eval.fst (Eval.var rfl)
    have cond := cube_test_execution p target k [listVal ((k::ks).map Value.nat)]
    have outer : Eval p [.nat target,listVal ((k::ks).map Value.nat)] (.isnil (.var 1)) (.nat 0) 3 :=
      Eval.isnil_pair (Eval.var rfl)
    by_cases hk : target≤k^3
    · have branch : Eval p [.nat k,.nat target,listVal ((k::ks).map Value.nat)]
          (.pair (.var 0) .nil) (.pair (.nat k) .nil) 3 :=
        Eval.pair (Eval.var rfl) (Eval.nil _)
      have test := Eval.ite_pos (no := Expr.call cubeScanLabel [.var 1,.snd (.var 2)])
        (by decide : (1 : Nat)≠0) (by simpa only [if_pos hk] using cond) branch
      have result := Eval.ite_zero (yes := Expr.nil) outer (Eval.letE head test)
      convert result using 1 <;> simp [cubeScanBody,cubeScanTime,D2.cubeScanC,optionNatVal,hk] <;> omega
    · have args : Evals p [.nat k,.nat target,listVal ((k::ks).map Value.nat)]
          [.var 1,.snd (.var 2)] [.nat target,listVal (ks.map Value.nat)] 9 :=
        Evals.cons (Eval.var rfl) (Evals.cons (Eval.snd (Eval.var rfl)) (Evals.nil _))
      have rec := Eval.call args hp ih
      have test := Eval.ite_zero (yes := Expr.pair (.var 0) .nil)
        (by simpa only [if_neg hk] using cond) rec
      have result := Eval.ite_zero (yes := Expr.nil) outer (Eval.letE head test)
      convert result using 1 <;> simp [cubeScanBody,cubeScanTime,D2.cubeScanC,optionNatVal,hk] <;> omega

theorem cubeScalar_bound (target k M : Nat) (ht : target≤M) (hk : k≤M) (hm : 1≤M) :
    cubeScalar target k≤3*scalarCeiling (M^3) := by
  have hM : M≤M^3 := Nat.le_pow (by decide)
  have hk2 : k*k≤M^3 := by nlinarith [Nat.mul_self_le_mul_self hk]
  have hk3 : k*k*k≤M^3 := by nlinarith [Nat.pow_le_pow_left hk 3]
  have h1 := scalarCost_bound .mul k k (M^3+2) (by omega) (by omega) (by simpa only [evalOp] using hk2.trans (by omega : M^3≤M^3+2))
  have h2 := scalarCost_bound .mul (k*k) k (M^3+2) (by omega) (by omega) (by simpa only [evalOp] using hk3.trans (by omega : M^3≤M^3+2))
  have h3 := scalarCost_bound .le target (k^3) (M^3+2) (by omega)
    (by have hh := Nat.pow_le_pow_left hk 3; omega) (by simp only [evalOp]; split <;> omega)
  unfold cubeScalar scalarCeiling
  omega

theorem cubeScanTime_bound (p : Program) (target M : Nat) (xs : List Nat)
    (ht : target≤M) (hm : 1≤M) (hx : ∀ k∈xs, k≤M) :
    cubeScanTime p target xs≤6+xs.length*(p.length+30+3*scalarCeiling (M^3)) := by
  induction xs with
  | nil => simp [cubeScanTime]
  | cons k ks ih =>
    have hb := cubeScalar_bound target k M ht (hx k (by simp)) hm
    have hi := ih (fun a ha => hx a (by simp [ha]))
    simp only [cubeScanTime,List.length_cons]
    split <;> nlinarith

theorem cube_finish_execution (p : Program) (found : Option Nat) (xs : List Nat) (target : Nat) :
    ∃ t, Eval p [optionNatVal found,listVal (xs.map Value.nat),.nat target]
      (.ite (.isnil (.var 0)) (.var 2) (.fst (.var 0))) (.nat (found.getD target)) t ∧ t≤7 := by
  cases found with
  | none =>
    refine ⟨7,?_,by omega⟩
    have hv : Eval p [optionNatVal none,listVal (xs.map Value.nat),.nat target] (.var 0) .nil 1 := Eval.var rfl
    have ht : Eval p [optionNatVal none,listVal (xs.map Value.nat),.nat target] (.var 2) (.nat target) 3 := Eval.var rfl
    simpa only [Nat.size_one] using Eval.ite_pos (no := Expr.fst (.var 0))
      (by decide : (1 : Nat)≠0) (Eval.isnil_nil hv) ht
  | some k =>
    refine ⟨5,?_,by omega⟩
    exact Eval.ite_zero (Eval.isnil_pair (Eval.var rfl)) (Eval.fst (Eval.var rfl))

def cubeBudget (p : Program) (target : Nat) : Nat :=
  (target+2)^2*(3*p.length+50+2*scalarCeiling (target+1))+
    6+(target+1)*(p.length+30+3*scalarCeiling ((target+1)^3))+
    2*p.length+scalarCeiling (target+3)+30

theorem cubeCeil_body_execution (p : Program)
    (ha : lookup p appendLabel=some appendBody) (hr : lookup p rangeLabel=some rangeBody)
    (hs : lookup p cubeScanLabel=some cubeScanBody) (target : Nat) :
    ∃ ticks, Eval p [.nat target] cubeCeilBody (.nat (D2.cubeCeilC target).1) ticks ∧
      ticks≤cubeBudget p target := by
  have add : Eval p [.nat target] (.bin .add (.var 0) (.lit 1)) (.nat (target+1))
      (3+scalarCost .add target 1) := by
    simpa [evalOp] using Eval.bin BinOp.add
      (Eval.var (p := p) (rfl : ([Value.nat target] : List Value)[0]?=some (.nat target)))
      (Eval.lit [.nat target] 1)
  have rangeArgs := Evals.cons add (Evals.nil [.nat target])
  have rangeCall := Eval.call rangeArgs hr (range_body_execution p ha hr (target+1))
  have scanArgs : Evals p [listVal ((List.range (target+1)).map Value.nat),.nat target]
      [.var 1,.var 0] [.nat target,listVal ((List.range (target+1)).map Value.nat)] 6 :=
    Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl) (Evals.nil _))
  have scanCall := Eval.call scanArgs hs (cubeScan_body_execution p hs target (List.range (target+1)))
  obtain ⟨finishTime,finish,hfinish⟩ := cube_finish_execution p
    (D2.cubeScanC target (List.range (target+1))).1 (List.range (target+1)) target
  have result := Eval.letE rangeCall (Eval.letE scanCall finish)
  have hv : (D2.cubeCeilC target).1=(D2.cubeScanC target (List.range (target+1))).1.getD target := by
    simp only [D2.cubeCeilC,D2.rangeC_value]
  rw [hv]
  refine ⟨_,result,?_⟩
  have hrange := rangeTime_bound p (target+1)
  have hrange' : rangeTime p (target+1)≤(target+2)^2*(3*p.length+50+2*scalarCeiling (target+1)) := by
    convert hrange using 1 <;> ring
  have hscan := cubeScanTime_bound p target (target+1) (List.range (target+1))
    (by omega) (by omega) (by intro k hk; have hh := List.mem_range.mp hk; omega)
  have hadd : scalarCost .add target 1≤scalarCeiling (target+3) := by
    apply scalarCost_bound .add target 1 (target+5) (by omega) (by omega)
    simp only [evalOp]; omega
  simp only [List.length_range] at hscan
  unfold cubeBudget
  omega

theorem cubeCeil_source_overhead (p : Program)
    (ha : lookup p appendLabel=some appendBody) (hr : lookup p rangeLabel=some rangeBody)
    (hs : lookup p cubeScanLabel=some cubeScanBody) (target : Nat) :
    ∃ ticks, Eval p [.nat target] cubeCeilBody (.nat (D2.cubeCeilC target).1) ticks ∧
      ticks≤cubeBudget p target*(D2.cubeCeilC target).2 := by
  obtain ⟨ticks,he,hb⟩ := cubeCeil_body_execution p ha hr hs target
  have hpos : 1≤(D2.cubeCeilC target).2 := by dsimp only [D2.cubeCeilC]; omega
  exact ⟨ticks,he,hb.trans (Nat.le_mul_of_pos_right _ hpos)⟩

theorem cubeBudget_polynomial (p : Program) (target : Nat) :
    cubeBudget p target≤100000*(p.length+1)*(target+5)^12 := by
  unfold cubeBudget scalarCeiling
  ring_nf
  omega

theorem cubeBudget_mono (p : Program) (a b : Nat) (h : a≤b) :
    cubeBudget p a≤cubeBudget p b := by
  have hs1 := scalarCeiling_mono (a+1) (b+1) (by omega)
  have hs3 := scalarCeiling_mono ((a+1)^3) ((b+1)^3) (Nat.pow_le_pow_left (by omega) 3)
  have hs4 := scalarCeiling_mono (a+3) (b+3) (by omega)
  have hm1 := Nat.mul_le_mul (Nat.pow_le_pow_left (show a+2≤b+2 by omega) 2)
    (show 3*p.length+50+2*scalarCeiling (a+1)≤3*p.length+50+2*scalarCeiling (b+1) by omega)
  have hm2 := Nat.mul_le_mul (show a+1≤b+1 by omega)
    (show p.length+30+3*scalarCeiling ((a+1)^3)≤p.length+30+3*scalarCeiling ((b+1)^3) by omega)
  unfold cubeBudget
  omega

end SmallDiameterColoring.SIM14.Parameters
