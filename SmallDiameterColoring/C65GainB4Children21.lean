import SmallDiameterColoring.C65GainB4PalettePairs21
import SmallDiameterColoring.C65GainB4Source21

namespace SmallDiameterColoring.D3C65.Gain.Physical21
open Exec D3 Physical19 Physical20 Phase18 Solver18 Control21 SIM14 SIM14.Propagation SIM14.Catalog20 SIM14.Family15
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000

def b4TwoPairFee21 {n : Nat} (s : Flat19 n) : Nat :=
  (b4Program21.length+1)*gainTwoChildFee20 s+2*b4Program21.length+100

theorem b4_two_pair_execution21 {n : Nat} (s : Flat19 n) (x y : Fin n) (st : Color×Color)
    (hl:s.domains.length≤3*n) (ht:s.tables.length≤9*n*n)
    (bound:∀z∈s.tables,z.1≤3*n+3 ∧ z.2≤3*n+3) :
    BoundedRun b4Program21 [colorPairValue21 st,b4Context21 s x y] b4TwoPairBody21
      (flatSameBranchVal21 (twoChildC19 s x y st.1 st.2).1) (b4TwoPairFee21 s) := by
  let P:=b4Program21
  let J:=(twoChildC19 s x y st.1 st.2).1
  let env0:=[colorPairValue21 st,b4Context21 s x y]
  let env1:=flatValue20 J::env0
  obtain ⟨t,ev,paid⟩:=gain_two_child_execution20 s x y st.1 st.2 hl ht bound
  obtain ⟨tu,eu,pu⟩:=eval_transport20 b4_preserves_two_child21 ev
  have args:Evals P env0 [contextField 0,contextField 1,contextField 2,contextField 3,contextField 4,.fst (.var 0),.snd (.var 0)]
      [.nat n,stateVal s.domains,pairsVal s.tables,.nat x.val,.nat y.val,.nat st.1.val,.nat st.2.val] 37 :=
    Evals.cons (Eval.fst (Eval.var rfl))
      (Evals.cons (Eval.fst (Eval.snd (Eval.var rfl)))
        (Evals.cons (Eval.fst (Eval.snd (Eval.snd (Eval.var rfl))))
          (Evals.cons (Eval.fst (Eval.snd (Eval.snd (Eval.snd (Eval.var rfl)))))
            (Evals.cons (Eval.fst (Eval.snd (Eval.snd (Eval.snd (Eval.snd (Eval.var rfl))))))
              (Evals.cons (Eval.fst (Eval.var rfl)) (Evals.cons (Eval.snd (Eval.var rfl)) (Evals.nil env0)))))))
  have call:=Eval.call args (show lookup P 9652=some gainTwoChildBody20 from rfl) eu
  have pack:=pack_same_branch_execution21 P J
  have pa:Evals P env1 [.var 0,.fst (.var 2)] [flatValue20 J,.nat n] 8 :=
    Evals.cons (Eval.var rfl) (Evals.cons (Eval.fst (Eval.var rfl)) (Evals.nil env1))
  have pc:=Eval.call pa (show lookup P 14000=some packSameBranchBody21 from rfl) pack
  have tariff:=pu.trans (Nat.mul_le_mul_left (P.length+1) paid)
  refine ⟨(37+tu+P.length+1)+(8+14+P.length+1)+1,Eval.letE call pc,?_⟩
  unfold b4TwoPairFee21
  dsimp only [P] at *
  omega

def b4TwoMapFee21 {n : Nat} (s : Flat19 n) (k : Nat) : Nat :=
  loopFactor b4Program21 (b4TwoPairFee21 s)*(4*k+1)

theorem b4_two_map_execution21 {n : Nat} (s : Flat19 n) (x y : Fin n) (xs : List (Color×Color))
    (hl:s.domains.length≤3*n) (ht:s.tables.length≤9*n*n)
    (bound:∀z∈s.tables,z.1≤3*n+3 ∧ z.2≤3*n+3) :
    BoundedRun b4Program21 [listVal (xs.map colorPairValue21),b4Context21 s x y] b4TwoMapBody21
      (listVal (xs.map (fun st=>flatSameBranchVal21 (twoChildC19 s x y st.1 st.2).1))) (b4TwoMapFee21 s xs.length) := by
  let f:=fun st : Color×Color=>((twoChildC19 s x y st.1 st.2).1,1)
  obtain ⟨t,ev,paid⟩:=map_loop_execution b4Program21 15005 15004 b4TwoPairBody21 rfl rfl
    colorPairValue21 flatSameBranchVal21 f xs (b4Context21 s x y) (b4TwoPairFee21 s)
    (fun st _=>by simpa only [f,Nat.mul_one] using b4_two_pair_execution21 s x y st hl ht bound)
  have count:=Costed.mapM_bound f xs 1 (by intro st hst;rfl)
  refine ⟨t,?_,paid.trans (Nat.mul_le_mul_left _ (by omega : (Costed.mapM f xs).2≤4*xs.length+1))⟩
  simpa only [b4TwoMapBody21,Costed.mapM_value,f,List.map_map,Function.comp_def] using ev

theorem b4_two_map_polynomial21 {n : Nat} (s : Flat19 n) (hl:s.domains.length≤3*n) :
    b4TwoMapFee21 s 6≤10^30*(b4Program21.length+1)*(n+10)^14 := by
  have raw:=gain_two_child_polynomial20 s hl
  unfold b4TwoMapFee21 loopFactor b4TwoPairFee21
  calc
    _≤((b4Program21.length+1)*(10^25*(n+10)^12)+2*b4Program21.length+100+4*b4Program21.length+100)*25 := by gcongr
    _≤10^30*(b4Program21.length+1)*(n+10)^14 := by
      generalize b4Program21.length=L
      ring_nf
      omega

end SmallDiameterColoring.D3C65.Gain.Physical21
