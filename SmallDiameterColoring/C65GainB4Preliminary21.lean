import SmallDiameterColoring.C65GainB4MergeRAM21
import SmallDiameterColoring.C65GainB4Children21

namespace SmallDiameterColoring.D3C65.Gain.Physical21
open Exec D3 Physical19 Physical20 Phase18 Solver18 Control21 SIM14 SIM14.Propagation SIM14.Catalog20 SIM14.Family15
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000

theorem merge_trial_values_length21 {n : Nat} (s : Flat19 n) (x y : Fin n) (h : Palette) :
    (flatMergeTrialValues21 s x y h).length≤1 := by
  cases n with
  | zero => exact Fin.elim0 x
  | succ k =>
      by_cases ne:x≠y
      · simpa only [flatMergeTrialValues21,dif_pos ne,List.length_cons,List.length_nil] using Nat.le_refl 1
      · simpa only [flatMergeTrialValues21,dif_neg ne,List.length_nil] using Nat.zero_le 1

def b4PreliminaryFee21 {n : Nat} (s : Flat19 n) : Nat :=
  b4MergeFee21 n+unequalPairsFee21 b4Program21+b4TwoMapFee21 s 6+5*b4Program21.length+200

theorem b4_preliminary_execution21 {n : Nat} (s : Flat19 n) (x y : Fin n) (h : Palette)
    (hl:s.domains.length≤3*n) (ht:s.tables.length≤9*n*n)
    (bound:∀z∈s.tables,z.1≤3*n+3 ∧ z.2≤3*n+3) :
    BoundedRun b4Program21 [.nat n,stateVal s.domains,pairsVal s.tables,.nat x.val,.nat y.val,tripleValue20 (tripleOf20 h)]
      b4PreliminaryBody21 (listVal (flatB4Values21 s x y h)) (b4PreliminaryFee21 s) := by
  let P:=b4Program21
  let merged:=flatMergeTrialValues21 s x y h
  let pairs:=unequalColorPairs18 h
  let mapped:=pairs.map (fun st=>flatSameBranchVal21 (twoChildC19 s x y st.1 st.2).1)
  let env0:=[Value.nat n,stateVal s.domains,pairsVal s.tables,.nat x.val,.nat y.val,tripleValue20 (tripleOf20 h)]
  let env1:=listVal merged::env0
  let env2:=listVal (pairs.map colorPairValue21)::env1
  let env3:=listVal mapped::env2
  obtain ⟨tm,em,pm⟩:=b4_merge_trial_execution21 s x y h hl ht bound
  have am:Evals P env0 [.var 0,.var 1,.var 2,.var 3,.var 4,.var 5]
      [.nat n,stateVal s.domains,pairsVal s.tables,.nat x.val,.nat y.val,tripleValue20 (tripleOf20 h)] 28 :=
    Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl)
      (Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl) (Evals.nil env0))))))
  have cm:=Eval.call am (show lookup P 15000=some b4MergeTrialBody21 from rfl) em
  obtain ⟨tp,ep,pp⟩:=unequal_pairs_execution21 h
  have ap:Evals P env1 [.var 6] [tripleValue20 (tripleOf20 h)] 9 := Evals.cons (Eval.var rfl) (Evals.nil env1)
  have cp:=Eval.call ap (show lookup P 15003=some unequalPairsBody21 from rfl) ep
  obtain ⟨tc,ec,pc⟩:=b4_two_map_execution21 s x y pairs hl ht bound
  have ac:Evals P env2 [.var 0,exprList [.var 2,.var 3,.var 4,.var 5,.var 6]]
      [listVal (pairs.map colorPairValue21),b4Context21 s x y] 35 :=
    Evals.cons (Eval.var rfl) (Evals.cons (Eval.pair (Eval.var rfl)
      (Eval.pair (Eval.var rfl) (Eval.pair (Eval.var rfl)
        (Eval.pair (Eval.var rfl) (Eval.pair (Eval.var rfl) (Eval.nil env2)))))) (Evals.nil env2))
  have cc:=Eval.call ac (show lookup P 15005=some b4TwoMapBody21 from rfl) ec
  have append:=Arithmetic.append_body_execution P (show lookup P 100=some Arithmetic.appendBody from rfl) merged mapped
  have aa:Evals P env3 [.var 2,.var 0] [listVal merged,listVal mapped] 7 :=
    Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl) (Evals.nil env3))
  have ca:=Eval.call aa (show lookup P 100=some Arithmetic.appendBody from rfl) append
  have length:merged.length≤1:=merge_trial_values_length21 s x y h
  have appendBound:Arithmetic.appendTime P merged.length≤P.length+20 := by
    unfold Arithmetic.appendTime
    have paid:=Nat.mul_le_mul_right (P.length+14) length
    omega
  have colors:pairs.length=6:=unequal_pairs_length21 h
  rw [colors] at pc
  refine ⟨(28+tm+P.length+1)+((9+tp+P.length+1)+((35+tc+P.length+1)+
    (7+Arithmetic.appendTime P merged.length+P.length+1)+1)+1)+1,?_,?_⟩
  · simpa only [b4PreliminaryBody21,flatB4Values21,env0,env1,env2,env3,merged,pairs,mapped] using
      Eval.letE cm (Eval.letE cp (Eval.letE cc ca))
  · unfold b4PreliminaryFee21
    dsimp only [P] at *
    omega

theorem b4_preliminary_native_execution21 {n : Nat} (s : Flat19 n) (x y : Fin n) (h : Palette)
    (hl:s.domains.length≤3*n) (ht:s.tables.length≤9*n*n)
    (bound:∀z∈s.tables,z.1≤3*n+3 ∧ z.2≤3*n+3) :
    ∃vs,BoundedRun b4Program21 [.nat n,stateVal s.domains,pairsVal s.tables,.nat x.val,.nat y.val,tripleValue20 (tripleOf20 h)]
      b4PreliminaryBody21 (listVal vs) (b4PreliminaryFee21 s) ∧
      NativeBranchesRep21 (nativePreliminary21 ⟨n,decode19 s⟩ (.b4 x y h)) vs :=
  ⟨flatB4Values21 s x y h,b4_preliminary_execution21 s x y h hl ht bound,flat_b4_native_rep21 s x y h⟩

theorem b4_preliminary_polynomial21 {n : Nat} (s : Flat19 n) (hl:s.domains.length≤3*n) :
    b4PreliminaryFee21 s≤10^90*(b4Program21.length+1)*(n+10)^36 := by
  have children:=b4_two_map_polynomial21 s hl
  have paid:b4PreliminaryFee21 s≤b4MergeFee21 n+unequalPairsFee21 b4Program21+
      10^30*(b4Program21.length+1)*(n+10)^14+5*b4Program21.length+200 :=
    Nat.add_le_add_right (Nat.add_le_add_right
      (Nat.add_le_add_left children (b4MergeFee21 n+unequalPairsFee21 b4Program21)) _) _
  apply paid.trans
  simp only [b4MergeFee21,unequalPairsFee21,loopFactor,unequalPairHeadFee21,
    Arithmetic.scalarCeiling,paletteTariff20]
  generalize b4Program21.length=L
  ring_nf
  omega

end SmallDiameterColoring.D3C65.Gain.Physical21
