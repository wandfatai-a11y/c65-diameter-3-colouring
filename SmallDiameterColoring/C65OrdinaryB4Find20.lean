import SmallDiameterColoring.C65OrdinaryB4Scan20

namespace SmallDiameterColoring.D3C65.Ordinary20
open Exec D3 SIM14 SIM14.Propagation SIM14.Arithmetic SIM14.Family15
open Ordinary19 SamplingCost19 SamplingRAM20 GeometryRAM20
open SmallDiameterColoring.C65.Geometry17
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000

def b4Context20 {n : Nat} (G : EGraph n) (s : State n) (d e : Nat) : Value :=
  listVal [edgesVal G,stateVal s,.nat d,.nat e,.nat n]

def b4AdapterBody20 : Expr := .call 9840 [listField 1 0,listField 1 1,.fst (.var 0),.snd (.var 0),
  listField 1 2,listField 1 3,listField 1 4]
def b4FilterBody20 : Expr := filterLoopBody 9842 9841

def b4FindBody20 : Expr := .letE (.call 9806 [.var 4])
  (.letE (.call 9842 [.var 0,exprList [.var 1,.var 2,.var 3,.var 4,.var 5]])
    (.ite (.isnil (.var 0)) .nil (.pair (.fst (.var 0)) .nil)))

def b4Find20 {n : Nat} (G : EGraph n) (s : State n) (d e : Nat) : Option (Fin n×Fin n) :=
  (allPairs n).find? (fun vz=>b4EligibleBool20 G s d e vz.1 vz.2)

def pairOptionVal20 {n : Nat} : Option (Fin n×Fin n) → Value
  | none => .nil
  | some vz => .pair (pairVal (indexPair vz)) .nil

def b4FindTime20 (P : Program) (n L e d t : Nat) : Nat := pairsRAMBudget20 P n+
  loopFactor P 1*(n*n*(b4EligibleTime20 P n L e d t+P.length+44)+1)+2*P.length+100

theorem b4_adapter_eval20 {n : Nat} (P : Program) (code : B4Code20 P)
    (h9840 : lookup P 9840=some b4EligibleBody20) (G : EGraph n) (s : State n)
    (hs : s.length≤3*n) (he : G.edges.length≤n*n) (d e : Nat) (vz : Fin n×Fin n) :
    BoundedRun P [pairVal (indexPair vz),b4Context20 G s d e] b4AdapterBody20
      (boolVal (b4EligibleBool20 G s d e vz.1 vz.2))
      (b4EligibleTime20 P n s.length G.edges.length d e+P.length+40) := by
  obtain ⟨t,ev,bt⟩:=b4_eligible_eval20 P code G s hs he vz.1 vz.2 d e
  have args:Evals P [pairVal (indexPair vz),b4Context20 G s d e]
      [listField 1 0,listField 1 1,.fst (.var 0),.snd (.var 0),listField 1 2,listField 1 3,listField 1 4]
      [edgesVal G,stateVal s,.nat vz.1.val,.nat vz.2.val,.nat d,.nat e,.nat n] 37 :=
    (Evals.cons (Eval.fst (Eval.var rfl)) (Evals.cons (Eval.fst (Eval.snd (Eval.var rfl))) (Evals.cons (Eval.fst (Eval.var rfl)) (Evals.cons (Eval.snd (Eval.var rfl)) (Evals.cons (Eval.fst (Eval.snd (Eval.snd (Eval.var rfl)))) (Evals.cons (Eval.fst (Eval.snd (Eval.snd (Eval.snd (Eval.var rfl))))) (Evals.cons (Eval.fst (Eval.snd (Eval.snd (Eval.snd (Eval.snd (Eval.var rfl)))))) (Evals.nil _))))))))
  exact ⟨37+t+P.length+1,Eval.call args h9840 ev,by omega⟩

theorem b4_find_eval20 {n : Nat} (P : Program) (code : B4Code20 P)
    (h9840 : lookup P 9840=some b4EligibleBody20) (h9841 : lookup P 9841=some b4AdapterBody20)
    (h9842 : lookup P 9842=some b4FilterBody20) (G : EGraph n) (s : State n)
    (hs : s.length≤3*n) (he : G.edges.length≤n*n) (d e : Nat) :
    BoundedRun P [edgesVal G,stateVal s,.nat d,.nat e,.nat n] b4FindBody20
      (pairOptionVal20 (b4Find20 G s d e)) (b4FindTime20 P n s.length G.edges.length d e) := by
  let xs:=(allPairs19 n).1
  let B:=b4EligibleTime20 P n s.length G.edges.length d e+P.length+40
  let f:=fun vz : Fin n×Fin n => (b4EligibleBool20 G s d e vz.1 vz.2,B)
  let kept:=(Costed.filterM f xs).1
  let env0:=[edgesVal G,stateVal s,Value.nat d,Value.nat e,Value.nat n]
  let env1:=pairsVal (xs.map indexPair)::env0
  let env2:=pairsVal (kept.map indexPair)::env1
  obtain ⟨tp,ep,bp⟩:=all_pairs_eval20 (n:=n) P code.h100 code.h101 code.h9802 code.h9803 code.h9804 code.h9805
  obtain ⟨tf,ef,bf⟩:=filter_loop_execution P 9842 9841 b4AdapterBody20 h9842 h9841
    (fun vz : Fin n×Fin n => pairVal (indexPair vz)) f xs (b4Context20 G s d e) 1
    (by intro vz member;simpa only [f,B,Nat.one_mul] using b4_adapter_eval20 P code h9840 G s hs he d e vz)
  have same : (kept.head?)=b4Find20 G s d e := by
    have h:=first_filter_find20 (fun vz : Fin n×Fin n => b4EligibleBool20 G s d e vz.1 vz.2) xs
    apply Option.ext
    intro vz
    simp only [kept,Costed.filterM_value,f,b4Find20,xs,all_pairs_value19]
    induction (allPairs n) with
    | nil => simp
    | cons x xs ih => cases test:b4EligibleBool20 G s d e x.1 x.2 <;> simp_all [List.filter_cons,List.find?_cons]
  have finish : BoundedRun P env2 (.ite (.isnil (.var 0)) .nil (.pair (.fst (.var 0)) .nil))
      (pairOptionVal20 (b4Find20 G s d e)) 7 := by
    rw [←same]
    cases h:kept with
    | nil =>
      refine ⟨5,?_,by omega⟩
      have test : Eval P env2 (.isnil (.var 0)) (.nat 1) 2 :=
        Eval.isnil_nil (by simp [env2,pairsVal,listVal,h];exact Eval.var rfl)
      simpa [h,pairOptionVal20] using Eval.ite_pos (no:=.pair (.fst (.var 0)) .nil)
        (by decide:(1:Nat)≠0) test (Eval.nil _)
    | cons x xs =>
      refine ⟨7,?_,le_rfl⟩
      have test : Eval P env2 (.isnil (.var 0)) (.nat 0) 2 :=
        Eval.isnil_pair (v:=pairVal (indexPair x)) (w:=pairsVal (xs.map indexPair))
          (by simpa [env2,pairsVal,listVal,h] using Eval.var (p:=P) (env:=env2) (i:=0) rfl)
      have head : Eval P env2 (.fst (.var 0)) (pairVal (indexPair x)) 2 :=
        Eval.fst (w:=pairsVal (xs.map indexPair))
          (by simpa [env2,pairsVal,listVal,h] using Eval.var (p:=P) (env:=env2) (i:=0) rfl)
      simpa [h,pairOptionVal20] using Eval.ite_zero (yes:=.nil) test (Eval.pair head (Eval.nil _))
  obtain ⟨outTicks,eo,bo⟩:=finish
  have ap:Evals P env0 [.var 4] [.nat n] 7 := Evals.cons (Eval.var rfl) (Evals.nil _)
  have af:Evals P env1 [.var 0,exprList [.var 1,.var 2,.var 3,.var 4,.var 5]]
      [pairsVal (xs.map indexPair),b4Context20 G s d e] 30 :=
    Evals.cons (Eval.var rfl) (Evals.cons (Eval.pair (Eval.var rfl) (Eval.pair (Eval.var rfl)
      (Eval.pair (Eval.var rfl) (Eval.pair (Eval.var rfl) (Eval.pair (Eval.var rfl) (Eval.nil _)))))) (Evals.nil _))
  have filter : Eval P [pairsVal (xs.map indexPair),b4Context20 G s d e] b4FilterBody20
      (pairsVal (kept.map indexPair)) tf := by
    simpa only [b4FilterBody20,pairsVal,List.map_map,Function.comp_def,kept] using ef
  refine ⟨7+tp+P.length+1+(30+tf+P.length+1+outTicks+1)+1,Eval.letE (Eval.call ap code.h9806 ep)
    (Eval.letE (Eval.call af h9842 filter) eo),?_⟩
  have count : xs.length=n*n := by dsimp only [xs];rw [all_pairs_value19,allPairs_length]
  have fb:=Costed.filterM_bound f xs B (by intro x hx;exact le_rfl)
  rw [count] at fb
  have ft:=bf.trans (Nat.mul_le_mul_left _ fb)
  have pt:=bp.trans (Nat.add_le_add_right (Nat.add_le_add_right
    (Nat.add_le_add_left (Nat.mul_le_mul_left (pairFactor20 P) (all_pairs_bound19 n)) (rangeTime P n)) (2*P.length)) 20)
  unfold b4FindTime20 pairsRAMBudget20
  dsimp only [B] at ft
  nlinarith

end SmallDiameterColoring.D3C65.Ordinary20
