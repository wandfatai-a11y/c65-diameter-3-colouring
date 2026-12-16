import SmallDiameterColoring.InputInitialization15
import SmallDiameterColoring.CommonMachine14

namespace SmallDiameterColoring.SIM14.Input15
open CommonMemory14 Propagation

-- The promised RAM-word input has a size word and two flat word lists. The
-- auxiliary graph/state pair lists are CONSTRUCTED by code, not given free.
def flatPairWords15 (xs : List (Nat×Nat)) : List Value :=
  xs.flatMap (fun x => [.nat x.1,.nat x.2])

def rowsBody15 : Expr :=
  .ite (.isnil (.var 0)) .nil
    (.pair (.pair (.fst (.var 0)) (.fst (.snd (.var 0))))
      (.call 115 [.snd (.snd (.var 0))]))

def pairInputBody15 : Expr :=
  .letE (.call 115 [.fst (.snd (.var 0))])
    (.letE (.call 115 [.fst (.snd (.snd (.var 1)))])
      (.pair (.var 1) (.pair (.var 0) (.pair (.fst (.var 2)) .nil))))

def wireValue15 {n : Nat} (g : Exec.EGraph n) (s : Exec.State n) : Value :=
  listVal [.nat n,listVal (flatPairWords15 (g.edges.map indexPair)),
    listVal (flatPairWords15 (s.map indexPair))]

theorem rows_execution15 (p : Program) (hp : lookup p 115=some rowsBody15) (xs : List (Nat×Nat)) :
    Eval p [listVal (flatPairWords15 xs)] rowsBody15 (pairsVal xs) (5+xs.length*(p.length+16)) := by
  induction xs with
  | nil =>
    have r := Eval.ite_pos
      (no := Expr.pair (.pair (.fst (.var 0)) (.fst (.snd (.var 0)))) (.call 115 [.snd (.snd (.var 0))]))
      (by decide : (1 : Nat)≠0)
      (Eval.isnil_nil (Eval.var (p := p) (rfl : ([Value.nil] : List Value)[0]?=some .nil)))
      (Eval.nil (p := p) [.nil])
    simpa [rowsBody15,flatPairWords15,pairsVal,listVal] using r
  | cons x xs ih =>
    have head : Eval p [listVal (flatPairWords15 (x::xs))]
        (.pair (.fst (.var 0)) (.fst (.snd (.var 0)))) (pairVal x) 6 :=
      Eval.pair (Eval.fst (Eval.var rfl)) (Eval.fst (Eval.snd (Eval.var rfl)))
    have args : Evals p [listVal (flatPairWords15 (x::xs))]
        [.snd (.snd (.var 0))] [listVal (flatPairWords15 xs)] 5 :=
      Evals.cons (Eval.snd (Eval.snd (Eval.var rfl))) (Evals.nil _)
    have rec := Eval.call args hp ih
    have cond : Eval p [listVal (flatPairWords15 (x::xs))] (.isnil (.var 0)) (.nat 0) 2 :=
      Eval.isnil_pair (Eval.var rfl)
    have r := Eval.ite_zero (yes := Expr.nil) cond (Eval.pair head rec)
    convert r using 1 <;> (try simp only [rowsBody15,pairsVal,List.map_cons,listVal,List.foldr, List.length_cons]) <;> ring

theorem pair_input_execution15 {n : Nat} (p : Program) (hp : lookup p 115=some rowsBody15)
    (g : Exec.EGraph n) (s : Exec.State n) :
    Eval p [wireValue15 g s] pairInputBody15 (graphInputValue15 g s)
      (37+2*p.length+(g.edges.length+s.length)*(p.length+16)) := by
  have ea : Evals p [wireValue15 g s] [.fst (.snd (.var 0))]
      [listVal (flatPairWords15 (g.edges.map indexPair))] 5 :=
    Evals.cons (Eval.fst (Eval.snd (Eval.var rfl))) (Evals.nil _)
  have er := Eval.call ea hp (rows_execution15 p hp (g.edges.map indexPair))
  have sa : Evals p [edgesVal g,wireValue15 g s] [.fst (.snd (.snd (.var 1)))]
      [listVal (flatPairWords15 (s.map indexPair))] 7 :=
    Evals.cons (Eval.fst (Eval.snd (Eval.snd (Eval.var rfl)))) (Evals.nil _)
  have sr := Eval.call sa hp (rows_execution15 p hp (s.map indexPair))
  have out : Eval p [stateVal s,edgesVal g,wireValue15 g s]
      (.pair (.var 1) (.pair (.var 0) (.pair (.fst (.var 2)) .nil))) (graphInputValue15 g s) 11 :=
    Eval.pair (Eval.var rfl) (Eval.pair (Eval.var rfl) (Eval.pair (Eval.fst (Eval.var rfl)) (Eval.nil _)))
  have r := Eval.letE er (Eval.letE sr out)
  convert r using 1 <;> (try simp only [pairInputBody15,List.length_map]) <;> ring

theorem pair_input_polynomial15 {n : Nat} (p : Program) (g : Exec.EGraph n) (s : Exec.State n)
    (hs : s.length ≤ 3*n) (he : g.edges.length ≤ n*n) :
    37+2*p.length+(g.edges.length+s.length)*(p.length+16) ≤ 
      37+2*p.length+(n^2+3*n)*(p.length+16) := by
  have h := Nat.mul_le_mul_right (p.length+16) (show g.edges.length+s.length ≤ n^2+3*n by nlinarith)
  omega

theorem flat_input_weight15 (xs : List (Nat×Nat)) :
    inputWeight15 (listVal (flatPairWords15 xs))=inputWeight15 (pairsVal xs) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [flatPairWords15,List.flatMap_cons,List.cons_append,List.nil_append,
      pairsVal,List.map_cons,listVal,List.foldr,pairVal,inputWeight15] at *
    omega

theorem wire_input_weight15 {n : Nat} (g : Exec.EGraph n) (s : Exec.State n)
    (hs : s.length ≤ 3*n) (he : g.edges.length ≤ n*n) :
    inputWeight15 (wireValue15 g s) ≤ inputBudget15 n := by
  have hb := graph_input_weight15 g s hs he
  have e := flat_input_weight15 (g.edges.map indexPair)
  have t := flat_input_weight15 (s.map indexPair)
  change inputWeight15 (listVal (flatPairWords15 (g.edges.map indexPair)))=
    inputWeight15 (edgesVal g) at e
  change inputWeight15 (listVal (flatPairWords15 (s.map indexPair)))=
    inputWeight15 (stateVal s) at t
  dsimp only [wireValue15,graphInputValue15,listVal,List.foldr,inputWeight15] at *
  omega

end SmallDiameterColoring.SIM14.Input15
