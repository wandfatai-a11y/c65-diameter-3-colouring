import SmallDiameterColoring.C65GeometryCanonical20
import SmallDiameterColoring.C65SamplingRows20

namespace SmallDiameterColoring.D3C65.GeometryRAM20
open Exec D3 SIM14 SIM14.Propagation SIM14.Arithmetic SIM14.Family15 SamplingCost19 SamplingRAM20
open SmallDiameterColoring.C65.Geometry17
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

theorem first_filter_find20 (f : α → Bool) (xs : List α) (fallback : α) :
    ((xs.filter f).head?).getD fallback=(xs.find? f).getD fallback := by
  induction xs with
  | nil => rfl
  | cons x xs ih => cases h : f x <;> simp_all [List.filter_cons,List.find?_cons]

def rawChoiceBody20 : Expr :=
  .letE (.call 9806 [.snd (.snd (.var 1))])
    (.letE (.call 9814 [.var 0,.pair (.fst (.var 2)) (.pair (.fst (.snd (.var 2))) (.var 1))])
      (.letE (.ite (.isnil (.var 0)) (.var 2) (.fst (.var 0)))
        (.pair (.fst (.var 3)) (.pair (.fst (.var 0)) (.pair (.snd (.var 0)) (.pair (.snd (.var 3)) .nil))))))

def rawRAMBudget20 (P : Program) (n L e : Nat) : Nat :=
  pairsRAMBudget20 P n+loopFactor P (interiorAdapterFactor20 P n)*
    (n*n*(interiorBudget19 n L e+4)+1)+2*P.length+100

theorem raw_choice_eval20 {n : Nat} (P : Program) (code : GeometryCode20 P)
    (G : EGraph n) (s : State n) (v w : Fin n) :
    BoundedRun P [pairVal (indexPair (v,w)),graphContext20 G s] rawChoiceBody20
      (routeVal20 (rawChoice19 G s (v,w)).1) (rawRAMBudget20 P n s.length G.edges.length) := by
  let xs:=(allPairs19 n).1
  let kept:=(Costed.filterM (interior19 G s (v,w)) xs).1
  let ab:=(kept.head?).getD (v,w)
  let env0:=[pairVal (indexPair (v,w)),graphContext20 G s]
  let env1:=pairsVal (xs.map indexPair)::env0
  let env2:=pairsVal (kept.map indexPair)::env1
  let env3:=pairVal (indexPair ab)::env2
  obtain ⟨tp,ep,bp⟩:=all_pairs_eval20 (n:=n) P code.h100 code.h101 code.h9802 code.h9803 code.h9804 code.h9805
  obtain ⟨tf,ef,bf⟩:=interior_filter_eval20 P code.h0 code.h9400 code.h9800 code.h9801 code.h9813 code.h9814 G s (v,w) xs
  have ap:Evals P env0 [.snd (.snd (.var 1))] [.nat n] 6 :=
    Evals.cons (Eval.snd (Eval.snd (Eval.var rfl))) (Evals.nil _)
  have af:Evals P env1 [.var 0,.pair (.fst (.var 2)) (.pair (.fst (.snd (.var 2))) (.var 1))]
      [pairsVal (xs.map indexPair),pathContext20 G s v w] 17 :=
    Evals.cons (Eval.var rfl) (Evals.cons (Eval.pair (Eval.fst (Eval.var rfl))
      (Eval.pair (Eval.fst (Eval.snd (Eval.var rfl))) (Eval.var rfl))) (Evals.nil _))
  have select : BoundedRun P env2 (.ite (.isnil (.var 0)) (.var 2) (.fst (.var 0)))
      (pairVal (indexPair ab)) 7 := by
    cases h : kept with
    | nil =>
      refine ⟨7,?_,le_rfl⟩
      simpa [env2,ab,h,pairsVal] using Eval.ite_pos (no:=.fst (.var 0)) (by decide : (1:Nat)≠0)
        (Eval.isnil_nil (Eval.var (p:=P) (env:=env2) (i:=0) (by simp [env2,pairsVal,h,listVal])))
        (Eval.var (p:=P) (env:=env2) (i:=2) rfl)
    | cons a tail =>
      refine ⟨5,?_,by omega⟩
      simpa [env2,ab,h,pairsVal] using Eval.ite_zero (yes:=.var 2)
        (Eval.isnil_pair (v:=pairVal (indexPair a)) (w:=pairsVal (tail.map indexPair)) (Eval.var (p:=P) (env:=env2) (i:=0) (by simp [env2,pairsVal,h,listVal])))
        (Eval.fst (w:=pairsVal (tail.map indexPair)) (Eval.var (p:=P) (env:=env2) (i:=0) (by simp [env2,pairsVal,h,listVal])))
  obtain ⟨ts,es,bs⟩:=select
  have out : Eval P env3
      (.pair (.fst (.var 3)) (.pair (.fst (.var 0)) (.pair (.snd (.var 0)) (.pair (.snd (.var 3)) .nil))))
      (routeVal20 (⟨v,ab.1,ab.2,w⟩ : Route n)) 19 :=
    Eval.pair (Eval.fst (Eval.var rfl)) (Eval.pair (Eval.fst (Eval.var rfl))
      (Eval.pair (Eval.snd (Eval.var rfl)) (Eval.pair (Eval.snd (Eval.var rfl)) (Eval.nil _))))
  have choice : ab=(findPC (interior19 G s (v,w)) xs).1.getD (v,w) := by
    dsimp only [ab,kept]
    rw [Costed.filterM_value,findPC_value]
    exact first_filter_find20 _ _ _
  have route : (⟨v,ab.1,ab.2,w⟩ : Route n)=(rawChoice19 G s (v,w)).1 := by
    simp only [rawChoice19]
    rw [←choice]
  rw [route] at out
  have all:=Eval.letE (Eval.call ap code.h9806 ep) (Eval.letE (Eval.call af code.h9814 ef) (Eval.letE es out))
  refine ⟨6+tp+P.length+1+(17+tf+P.length+1+(ts+19+1)+1)+1,all,?_⟩
  have count : xs.length=n*n := by dsimp only [xs];rw [all_pairs_value19,allPairs_length]
  rw [count] at bf
  have pp:=bp.trans (Nat.add_le_add_right (Nat.add_le_add_right
    (Nat.add_le_add_left (Nat.mul_le_mul_left (pairFactor20 P) (all_pairs_bound19 n)) (rangeTime P n)) (2*P.length)) 20)
  unfold rawRAMBudget20 pairsRAMBudget20
  nlinarith

end SmallDiameterColoring.D3C65.GeometryRAM20
