import SmallDiameterColoring.C65OrdinaryRecognition19

namespace SmallDiameterColoring.D3C65.Ordinary19
open Exec D3 SIM14 SIM14.Propagation
set_option maxRecDepth 10000
set_option maxHeartbeats 3000000

-- These labels contain only first-order RAM code; no host predicate instruction.
def b4EdgeBody19 : Expr :=
  andExpr (.call 0 [.pair (.var 1) (.var 4),.var 0])
    (andExpr (.call 0 [.pair (.var 2) (.var 4),.var 0])
      (.call 0 [.pair (.var 4) (.var 3),.var 0]))

def b4ExistsBody19 : Expr :=
  .ite (.isnil (.var 4)) (.lit 0)
    (.letE (.fst (.var 4))
      (.ite (.call 9200 [.var 1,.var 2,.var 3,.var 4,.var 0]) (.lit 1)
        (.call 9201 [.var 1,.var 2,.var 3,.var 4,.snd (.var 5)])))

def b4DestinationBody19 : Expr :=
  .letE (.call 101 [.var 5])
    (.letE (.call 9201 [.var 1,.var 3,.var 4,.var 5,.var 0])
      (andExpr (.call 20 [.var 3,.var 6]) (.var 0)))

def b4RecognitionProgram19 : Program := rulesProgram15++
  [(9200,b4EdgeBody19),(9201,b4ExistsBody19),(9202,b4DestinationBody19)]

private theorem andBound19 {p : Program} {env : List Value} {a b : Expr} {x y : Bool} {A B : Nat}
    (ha : BoundedRun p env a (boolVal x) A) (hb : BoundedRun p env b (boolVal y) B) :
    BoundedRun p env (andExpr a b) (boolVal (x&&y)) (A+B+3) := by
  obtain ⟨ta,ha,hA⟩ := ha
  obtain ⟨tb,hb,hB⟩ := hb
  cases x with
  | false => exact ⟨_,Eval.ite_zero (yes:=b) ha (Eval.lit env 0),by simp; omega⟩
  | true => exact ⟨_,Eval.ite_pos (no:=.lit 0) (by decide) ha hb,by simp; omega⟩

def b4EdgeTime19 (p : Program) (n : Nat) : Nat := 3*memFactor p (n+3)*(n*n+1)+3*p.length+100

theorem b4_edge_execution19 {n : Nat} (p : Program) (code : lookup p 0=some memPairBody)
    (G : EGraph n) (he : G.edges.length≤n*n) (v z u x : Fin n) :
    BoundedRun p [edgesVal G,.nat v.val,.nat z.val,.nat u.val,.nat x.val] b4EdgeBody19
      (boolVal (edgeTripleC19 G v z u x).1) (b4EdgeTime19 p n) := by
  let env := [edgesVal G,.nat v.val,.nat z.val,.nat u.val,.nat x.val]
  have a := edge_query_execution15 p code G he v x env 1 4 0 rfl rfl rfl
  have b := edge_query_execution15 p code G he z x env 2 4 0 rfl rfl rfl
  have c := edge_query_execution15 p code G he x u env 4 3 0 rfl rfl rfl
  obtain ⟨t,ht,hT⟩ := andBound19 a (andBound19 b c)
  refine ⟨t,?_,?_⟩
  · simpa only [b4EdgeBody19,edgeTripleC19,membershipC19,Bool.and_assoc] using ht
  · unfold b4EdgeTime19
    nlinarith

def b4ExistsStep19 (p : Program) (n : Nat) : Nat := b4EdgeTime19 p n+2*p.length+100

theorem b4_exists_execution19 {n : Nat} (p : Program) (h0 : lookup p 0=some memPairBody)
    (hedge : lookup p 9200=some b4EdgeBody19) (hscan : lookup p 9201=some b4ExistsBody19)
    (G : EGraph n) (he : G.edges.length≤n*n) (v z u : Fin n) (xs : List (Fin n)) :
    BoundedRun p [edgesVal G,.nat v.val,.nat z.val,.nat u.val,natsVal (xs.map Fin.val)] b4ExistsBody19
      (boolVal (xs.any (fun x => (edgeTripleC19 G v z u x).1))) ((xs.length+1)*b4ExistsStep19 p n) := by
  induction xs with
  | nil =>
    refine ⟨9,?_,?_⟩
    · have h : Eval p [edgesVal G,.nat v.val,.nat z.val,.nat u.val,natsVal ([]:List Nat)]
          (.isnil (.var 4)) (.nat 1) 6 := Eval.isnil_nil (Eval.var rfl)
      have r := Eval.ite_pos (no:=.letE (.fst (.var 4))
        (.ite (.call 9200 [.var 1,.var 2,.var 3,.var 4,.var 0]) (.lit 1)
          (.call 9201 [.var 1,.var 2,.var 3,.var 4,.snd (.var 5)]))) (by decide : (1:Nat)≠0) h (Eval.lit _ 0)
      simpa [b4ExistsBody19,boolVal] using r
    · unfold b4ExistsStep19 b4EdgeTime19
      simp
  | cons x xs ih =>
    let env := [edgesVal G,.nat v.val,.nat z.val,.nat u.val,natsVal ((x::xs).map Fin.val)]
    let env1 := (.nat x.val)::env
    obtain ⟨te,heval,hE⟩ := b4_edge_execution19 p h0 G he v z u x
    obtain ⟨tr,hr,hR⟩ := ih
    have test : Eval p env1 (.call 9200 [.var 1,.var 2,.var 3,.var 4,.var 0])
        (boolVal (edgeTripleC19 G v z u x).1) (21+te+p.length+1) :=
      Eval.call (Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl)
        (Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl) (Evals.nil env1)))))) hedge heval
    have recur : Eval p env1 (.call 9201 [.var 1,.var 2,.var 3,.var 4,.snd (.var 5)])
        (boolVal (xs.any (fun x => (edgeTripleC19 G v z u x).1))) (27+tr+p.length+1) :=
      Eval.call (Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl)
        (Evals.cons (Eval.var rfl) (Evals.cons (Eval.snd (Eval.var rfl)) (Evals.nil env1)))))) hscan hr
    have nonempty : Eval p env (.isnil (.var 4)) (.nat 0) 6 := Eval.isnil_pair (Eval.var rfl)
    have head : Eval p env (.fst (.var 4)) (.nat x.val) 6 := Eval.fst (Eval.var rfl)
    cases hx : (edgeTripleC19 G v z u x).1 with
    | false =>
      have ht : Eval p env1 (.call 9200 [.var 1,.var 2,.var 3,.var 4,.var 0]) (.nat 0) (21+te+p.length+1) := by simpa [hx,boolVal] using test
      have body := Eval.ite_zero (yes:=.lit 1) ht recur
      have all := Eval.ite_zero (yes:=.lit 0) nonempty (Eval.letE head body)
      refine ⟨6+(6+(21+te+p.length+1+(27+tr+p.length+1)+1)+1)+1,?_,?_⟩
      · simpa only [b4ExistsBody19,List.any_cons,hx,Bool.false_or] using all
      · simp only [List.length_cons]
        unfold b4ExistsStep19 at *
        nlinarith
    | true =>
      have ht : Eval p env1 (.call 9200 [.var 1,.var 2,.var 3,.var 4,.var 0]) (.nat 1) (21+te+p.length+1) := by simpa [hx,boolVal] using test
      have body := Eval.ite_pos (no:=.call 9201 [.var 1,.var 2,.var 3,.var 4,.snd (.var 5)]) (by decide : (1:Nat)≠0) ht (Eval.lit env1 1)
      have all := Eval.ite_zero (yes:=.lit 0) nonempty (Eval.letE head body)
      refine ⟨6+(6+(21+te+p.length+1+((1:Nat).size+1)+(1:Nat).size+1)+1)+1,?_,?_⟩
      · simpa only [b4ExistsBody19,List.any_cons,hx,Bool.true_or,boolVal] using all
      · simp only [List.length_cons,Nat.size_one] at *
        unfold b4ExistsStep19 at *
        nlinarith

def b4DestinationTime19 (p : Program) (n : Nat) : Nat :=
  Arithmetic.rangeTime p n+(n+1)*b4ExistsStep19 p n+ternaryTime15 p n+3*p.length+100

theorem b4_destination_execution19 {n : Nat} (p : Program)
    (h0 : lookup p 0=some memPairBody) (h14 : lookup p 14=some muScanBody)
    (h20 : lookup p 20=some ternaryBody15)
    (h100 : lookup p 100=some Arithmetic.appendBody) (h101 : lookup p 101=some Arithmetic.rangeBody)
    (hedge : lookup p 9200=some b4EdgeBody19) (hscan : lookup p 9201=some b4ExistsBody19)
    (G : EGraph n) (s : State n) (hs : s.length≤3*n) (he : G.edges.length≤n*n) (v z u : Fin n) :
    BoundedRun p [edgesVal G,stateVal s,.nat v.val,.nat z.val,.nat u.val,.nat n] b4DestinationBody19
      (boolVal (decide (B4Destination G s v z u))) (b4DestinationTime19 p n) := by
  let env := [edgesVal G,stateVal s,.nat v.val,.nat z.val,.nat u.val,.nat n]
  let vs := List.finRange n
  let env1 := natsVal (vs.map Fin.val)::env
  let found := vs.any (fun x => (edgeTripleC19 G v z u x).1)
  let env2 := boolVal found::env1
  have range := Arithmetic.range_body_execution p h100 h101 n
  have rangeCall : Eval p env (.call 101 [.var 5]) (natsVal (vs.map Fin.val)) (8+Arithmetic.rangeTime p n+p.length+1) := by
    have h := Eval.call (Evals.cons (Eval.var (show env[5]?=some (.nat n) from rfl)) (Evals.nil env)) h101 range
    simpa only [vs,List.map_coe_finRange,natsVal] using h
  obtain ⟨ts,hscanExec,hS⟩ := b4_exists_execution19 p h0 hedge hscan G he v z u vs
  have scanCall : Eval p env1 (.call 9201 [.var 1,.var 3,.var 4,.var 5,.var 0]) (boolVal found) (24+ts+p.length+1) :=
    Eval.call (Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl)
      (Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl) (Evals.nil env1)))))) hscan hscanExec
  obtain ⟨tt,htern,hT⟩ := ternary_body_execution15 p h0 h14 s hs u
  have ternCall : BoundedRun p env2 (.call 20 [.var 3,.var 6]) (boolVal (Exec.ternaryC s u).1) (ternaryTime15 p n+p.length+15) := by
    refine ⟨14+tt+p.length+1,?_,by omega⟩
    exact Eval.call (Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl) (Evals.nil env2))) h20 htern
  have varFound : BoundedRun p env2 (.var 0) (boolVal found) 1 := ⟨1,Eval.var rfl,le_refl 1⟩
  obtain ⟨tf,hfinish,hF⟩ := andBound19 ternCall varFound
  have value : ((Exec.ternaryC s u).1 && found)=decide (B4Destination G s v z u) := by
    simpa only [b4DestinationC19,existsFinC19,(ofFnC_spec _).1,any_value19,vs,found,List.finRange]
      using b4Destination_value19 G s v z u
  refine ⟨(8+Arithmetic.rangeTime p n+p.length+1)+(24+ts+p.length+1)+tf+2,?_,?_⟩
  · simpa only [b4DestinationBody19,value,Nat.add_assoc] using Eval.letE rangeCall (Eval.letE scanCall hfinish)
  · simp only [vs,List.length_finRange] at hS
    unfold b4DestinationTime19
    omega

theorem b4_concrete_destination_execution19 {n : Nat} (G : EGraph n) (s : State n)
    (hs : s.length≤3*n) (he : G.edges.length≤n*n) (v z u : Fin n) :
    BoundedRun b4RecognitionProgram19 [edgesVal G,stateVal s,.nat v.val,.nat z.val,.nat u.val,.nat n]
      b4DestinationBody19 (boolVal (decide (B4Destination G s v z u)))
      (b4DestinationTime19 b4RecognitionProgram19 n) :=
  b4_destination_execution19 b4RecognitionProgram19 rfl rfl rfl rfl rfl rfl rfl G s hs he v z u

theorem b4_destination_time_polynomial19 (p : Program) (n : Nat) :
    b4DestinationTime19 p n≤10000000*(p.length+1)*(n+5)^6 := by
  have range := Arithmetic.rangeTime_bound p n
  have tern := ternaryTime_polynomial15 p n
  unfold b4DestinationTime19 b4ExistsStep19 b4EdgeTime19
  apply le_trans (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add_right range _) tern) _) _)
  unfold memFactor eqBudget Arithmetic.scalarCeiling
  generalize p.length=P
  ring_nf
  omega

theorem b4_destination_polynomial_eval19 {n : Nat} (G : EGraph n) (s : State n)
    (hs : s.length≤3*n) (he : G.edges.length≤n*n) (v z u : Fin n) :
    ∃ticks, Eval b4RecognitionProgram19 [edgesVal G,stateVal s,.nat v.val,.nat z.val,.nat u.val,.nat n]
      b4DestinationBody19 (boolVal (decide (B4Destination G s v z u))) ticks ∧
      ticks≤10000000*(b4RecognitionProgram19.length+1)*(n+5)^6 := by
  obtain ⟨t,ht,hT⟩ := b4_concrete_destination_execution19 G s hs he v z u
  exact ⟨t,ht,hT.trans (b4_destination_time_polynomial19 _ _)⟩

end SmallDiameterColoring.D3C65.Ordinary19
