import SmallDiameterColoring.C65GainCloseRAM19

namespace SmallDiameterColoring.D3C65.Gain.Physical19
open Exec SIM14 SIM14.Propagation
set_option maxRecDepth 10000
set_option maxHeartbeats 1800000

def expandMoves19 {n : Nat} (xs : List (Move n)) : List (ClosureMove n) :=
  xs.flatMap fun m => (List.finRange 3).map fun b => (m.1,m.2.1,m.2.2,b)

theorem expand_source19 (n : Nat) : expandMoves19 (Exec.moves n)=closureMoves n := by
  unfold expandMoves19 Exec.moves Exec.atoms closureMoves
  simp only [List.product,List.flatMap_assoc,List.flatMap_map,List.map_flatMap,List.map_map,Function.comp_def]

def quadFrom19 (i b : Nat) : Expr :=
  .pair (.pair (.fst (.fst (.var i))) (.fst (.snd (.fst (.var i)))))
    (.pair (.snd (.snd (.fst (.var i)))) (.lit b))

def expandBody19 : Expr :=
  .ite (.isnil (.var 0)) .nil
    (.letE (.call 9006 [.snd (.var 0)])
      (.pair (quadFrom19 1 0) (.pair (quadFrom19 1 1) (.pair (quadFrom19 1 2) (.var 0)))))

def expandTime19 (p : Program) (k : Nat) : Nat := 5+k*(p.length+70)

theorem expand_execution19 {n : Nat} (p : Program) (he : lookup p 9006=some expandBody19)
    (xs : List (Move n)) :
    Eval p [sourceMovesVal xs] expandBody19 (quadListVal19 (expandMoves19 xs))
      (expandTime19 p xs.length) := by
  induction xs with
  | nil =>
    have test : Eval p [sourceMovesVal ([]:List (Move n))] (.isnil (.var 0)) (.nat 1) 2 := Eval.isnil_nil (Eval.var rfl)
    simpa only [expandBody19,expandMoves19,List.flatMap_nil,quadListVal19,List.map_nil,listVal,expandTime19,List.length_nil,Nat.zero_mul,Nat.add_zero,Nat.size_one] using
      (Eval.ite_pos (no:=.letE (.call 9006 [.snd (.var 0)])
        (.pair (quadFrom19 1 0) (.pair (quadFrom19 1 1) (.pair (quadFrom19 1 2) (.var 0))))) (by decide) test (Eval.nil _))
  | cons x xs ih =>
    let env0:=[sourceMovesVal (x::xs)]
    let env1:=quadListVal19 (expandMoves19 xs)::env0
    have recArgs : Evals p env0 [.snd (.var 0)] [sourceMovesVal xs] 4 :=
      Evals.cons (Eval.snd (Eval.var rfl)) (Evals.nil _)
    have callRec:=Eval.call recArgs he ih
    have key0 : Eval p env1 (quadFrom19 1 0) (quadVal19 (x.1,x.2.1,x.2.2,(0:Color))) 18 := by
      simpa only [quadFrom19,Nat.size_zero] using
        (Eval.pair (Eval.pair (Eval.fst (Eval.fst (Eval.var (p:=p) (env:=env1) (i:=1) rfl)))
          (Eval.fst (Eval.snd (Eval.fst (Eval.var (p:=p) (env:=env1) (i:=1) rfl)))))
          (Eval.pair (Eval.snd (Eval.snd (Eval.fst (Eval.var (p:=p) (env:=env1) (i:=1) rfl)))) (Eval.lit env1 0)))
    have key1 : Eval p env1 (quadFrom19 1 1) (quadVal19 (x.1,x.2.1,x.2.2,(1:Color))) 19 := by
      simpa only [quadFrom19,Nat.size_one] using
        (Eval.pair (Eval.pair (Eval.fst (Eval.fst (Eval.var (p:=p) (env:=env1) (i:=1) rfl)))
          (Eval.fst (Eval.snd (Eval.fst (Eval.var (p:=p) (env:=env1) (i:=1) rfl)))))
          (Eval.pair (Eval.snd (Eval.snd (Eval.fst (Eval.var (p:=p) (env:=env1) (i:=1) rfl)))) (Eval.lit env1 1)))
    have size2 : (2:Nat).size=2 := by
      change Nat.size (Nat.bit false 1)=2
      rw [Nat.size_bit (by decide),Nat.size_one]
    have key2 : Eval p env1 (quadFrom19 1 2) (quadVal19 (x.1,x.2.1,x.2.2,(2:Color))) 20 := by
      simpa only [quadFrom19,size2] using
        (Eval.pair (Eval.pair (Eval.fst (Eval.fst (Eval.var (p:=p) (env:=env1) (i:=1) rfl)))
          (Eval.fst (Eval.snd (Eval.fst (Eval.var (p:=p) (env:=env1) (i:=1) rfl)))))
          (Eval.pair (Eval.snd (Eval.snd (Eval.fst (Eval.var (p:=p) (env:=env1) (i:=1) rfl)))) (Eval.lit env1 2)))
    have pairRun:=Eval.pair key0 (Eval.pair key1 (Eval.pair key2 (Eval.var (p:=p) (env:=env1) (i:=0) rfl)))
    have test : Eval p env0 (.isnil (.var 0)) (.nat 0) 2 := Eval.isnil_pair (Eval.var rfl)
    have run:=Eval.ite_zero (yes:=.nil) test (Eval.letE callRec pairRun)
    have fin3 : List.finRange 3=[0,1,2] := by decide
    convert run using 1 <;>
      simp only [expandBody19,expandMoves19,List.flatMap_cons,fin3,List.map_cons,List.map_nil,
        List.cons_append,List.nil_append,quadListVal19,listVal,List.map_append,expandTime19,List.length_cons] <;> ring

def candidatesBody19 : Expr :=
  .letE (.call 4 [.var 0]) (.call 9006 [.var 0])

def completeCloseBody19 : Expr :=
  .letE (.call 9007 [.var 0]) (.call 9005 [.var 2,.var 3,.var 0])

def completeClosureProgram19 : Program := closureProgram19++
  [(7,moveTargetsBody),(8,moveColorsBody),(9,moveOriginsBody),
   (100,Arithmetic.appendBody),(101,Arithmetic.rangeBody),(4,movesBody),
   (9006,expandBody19),(9007,candidatesBody19),(9008,completeCloseBody19)]

theorem candidates_execution19 (n : Nat) :
    Eval completeClosureProgram19 [.nat n] candidatesBody19 (quadListVal19 (closureMoves n))
      (movesTime completeClosureProgram19 n+expandTime19 completeClosureProgram19 (3*n*n)+2*completeClosureProgram19.length+9) := by
  let p:=completeClosureProgram19
  have moves:=moves_body_execution p rfl rfl rfl rfl rfl n
  have typedMoves : Eval p [.nat n] movesBody (sourceMovesVal (Exec.moves n)) (movesTime p n) := by
    simpa only [sourceMovesVal,source_moves_index] using moves
  have expanded:=expand_execution19 p rfl (Exec.moves n)
  rw [expand_source19,Exec.moves_length] at expanded
  have args : Evals p [.nat n] [.var 0] [.nat n] 3 := Evals.cons (Eval.var rfl) (Evals.nil _)
  have callMoves:=Eval.call args (show lookup p 4=some movesBody from rfl) typedMoves
  have eargs : Evals p [sourceMovesVal (Exec.moves n),.nat n] [.var 0] [sourceMovesVal (Exec.moves n)] 3 :=
    Evals.cons (Eval.var rfl) (Evals.nil _)
  have callExpand:=Eval.call eargs (show lookup p 9006=some expandBody19 from rfl) expanded
  have run:=Eval.letE callMoves callExpand
  dsimp only [p] at run
  convert run using 1 <;> first | rfl | omega

theorem candidates_polynomial19 (n : Nat) :
    movesTime completeClosureProgram19 n+expandTime19 completeClosureProgram19 (3*n*n)+2*completeClosureProgram19.length+9
      ≤100000*(n+3)^5 := by
  have old:=movesTime_bound completeClosureProgram19 n
  have len : completeClosureProgram19.length=17:=rfl
  rw [len] at old ⊢
  unfold expandTime19
  rw [len]
  unfold Arithmetic.scalarCeiling at old
  ring_nf at old ⊢
  omega

theorem complete_fee_polynomial19 (n : Nat) :
    closeFee19 completeClosureProgram19 n≤1000000*(n+3)^3 := by
  unfold closeFee19 normalizeFee19 loopFee19 finderFee19 eligibilityFee19 eraseFactor memFactor eqBudget
  have len : completeClosureProgram19.length=17:=rfl
  rw [len]
  ring_nf
  omega

-- No candidate list or code hypothesis is supplied: this closed program generates
-- all 9n² moves, normalizes loops, performs every removal, and returns the final domains.
theorem complete_closure_RAM19 {n : Nat} (s : Flat19 n)
    (bound : ∀x∈s.tables,x.1≤3*n+3 ∧ x.2≤3*n+3)
    (hl : s.domains.length≤3*n) (ht : s.tables.length≤9*n*n) :
    ∃ticks,Eval completeClosureProgram19 [.nat n,pairsVal s.tables,stateVal s.domains]
      completeCloseBody19 (stateVal (closeC19 s).1.domains) ticks ∧ ticks≤1000000000000*(n+3)^8 := by
  let p:=completeClosureProgram19
  have generated:=candidates_execution19 n
  obtain ⟨tc,closed,closeCost⟩:=close_execution19 p rfl rfl rfl rfl rfl rfl rfl s bound
  let env0:=[Value.nat n,pairsVal s.tables,stateVal s.domains]
  let env1:=quadListVal19 (closureMoves n)::env0
  have gargs : Evals p env0 [.var 0] [.nat n] 3 := Evals.cons (Eval.var rfl) (Evals.nil _)
  have callGen:=Eval.call gargs (show lookup p 9007=some candidatesBody19 from rfl) generated
  have cargs : Evals p env1 [.var 2,.var 3,.var 0]
      [pairsVal s.tables,stateVal s.domains,quadListVal19 (closureMoves n)] 12 :=
    Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl) (Evals.nil _)))
  have callClose:=Eval.call cargs (show lookup p 9005=some closeBody19 from rfl) closed
  have run:=Eval.letE callGen callClose
  refine ⟨3+(movesTime p n+expandTime19 p (3*n*n)+2*p.length+9)+p.length+1+(12+tc+p.length+1)+1,?_,?_⟩
  · simpa only [completeCloseBody19] using run
  · have paid:=Nat.mul_le_mul (complete_fee_polynomial19 n) (close_polynomial19 s hl ht)
    have eq : (1000000*(n+3)^3)*(100000*(n+3)^5)=100000000000*(n+3)^8 := by ring
    rw [eq] at paid
    have closedBound:=closeCost.trans paid
    have genBound : movesTime p n+expandTime19 p (3*n*n)+2*p.length+9≤100000*(n+3)^5 := candidates_polynomial19 n
    have len : p.length=17:=rfl
    rw [len] at genBound ⊢
    have finalBound : 100000*(n+3)^5+100000000000*(n+3)^8+52≤1000000000000*(n+3)^8 := by
      ring_nf
      omega
    omega

end SmallDiameterColoring.D3C65.Gain.Physical19
