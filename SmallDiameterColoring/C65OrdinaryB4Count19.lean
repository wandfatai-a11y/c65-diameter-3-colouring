import SmallDiameterColoring.C65OrdinaryB4Recognition19

namespace SmallDiameterColoring.D3C65.Ordinary19
open Exec D3 SIM14 SIM14.Propagation
set_option maxRecDepth 10000
set_option maxHeartbeats 3000000

def b4CountScanBody19 : Expr := .ite (.isnil (.var 4)) (.lit 0)
  (.letE (.fst (.var 4))
    (.letE (.call 9202 [.var 1,.var 2,.var 3,.var 4,.var 0,.var 6])
      (.letE (.call 9203 [.var 2,.var 3,.var 4,.var 5,.snd (.var 6),.var 7]) destCountFinish15)))

def b4CountBody19 : Expr := .letE (.call 101 [.var 4])
  (.call 9203 [.var 1,.var 2,.var 3,.var 4,.var 0,.var 5])

def b4CountProgram19 : Program := b4RecognitionProgram19++[(9203,b4CountScanBody19),(9204,b4CountBody19)]

def b4CountStep19 (p : Program) (n : Nat) : Nat := b4DestinationTime19 p n+Arithmetic.scalarCeiling (n+3)+3*p.length+200

def b4CountTime19 (p : Program) (n : Nat) : Nat := Arithmetic.rangeTime p n+b4CountStep19 p n*(n+1)+2*p.length+50

set_option maxHeartbeats 3000000 in
theorem b4_count_scan_execution19 {n : Nat} (p : Program) (h0 : lookup p 0=some memPairBody) (h14 : lookup p 14=some muScanBody)
    (h20 : lookup p 20=some ternaryBody15)
    (h100 : lookup p 100=some Arithmetic.appendBody) (h101 : lookup p 101=some Arithmetic.rangeBody)
    (hedge : lookup p 9200=some b4EdgeBody19) (hscan : lookup p 9201=some b4ExistsBody19)
    (hdest : lookup p 9202=some b4DestinationBody19) (hcount : lookup p 9203=some b4CountScanBody19)
    (g : Exec.EGraph n) (s : Exec.State n) (hs : s.length≤3*n) (he : g.edges.length≤n*n)
    (v z : Fin n) (us : List (Fin n)) (hlen : us.length≤n) :
    BoundedRun p [edgesVal g,stateVal s,.nat v.val,.nat z.val,natsVal (us.map Fin.val),.nat n] b4CountScanBody19
      (.nat (us.countP (fun u => (decide (B4Destination g s v z u))))) (b4CountStep19 p n*(us.length+1)) := by
  induction us with
  | nil =>
    refine ⟨9,?_,?_⟩
    · simpa [b4CountScanBody19,Nat.size_one] using Eval.ite_pos
        (no := .letE (.fst (.var 4)) (.letE (.call 9202 [.var 1,.var 2,.var 3,.var 4,.var 0,.var 6])
          (.letE (.call 9203 [.var 2,.var 3,.var 4,.var 5,.snd (.var 6),.var 7]) destCountFinish15)))
        (by decide) (Eval.isnil_nil (Eval.var (p := p)
          (env := [edgesVal g,stateVal s,.nat v.val,.nat z.val,.nil,.nat n]) (i := 4) rfl)) (Eval.lit _ 0)
    · simp [b4CountStep19]
  | cons u us ih =>
    obtain ⟨tr,hr,hR⟩ := ih (by have := hlen; simp only [List.length_cons] at this; omega)
    obtain ⟨td,hd,hD⟩ := b4_destination_execution19 p h0 h14 h20 h100 h101 hedge hscan g s hs he v z u
    let rest := us.countP (fun u => (decide (B4Destination g s v z u)))
    let env0 := [edgesVal g,stateVal s,.nat v.val,.nat z.val,natsVal ((u::us).map Fin.val),.nat n]
    let envU := Value.nat u.val::env0
    let envD := boolVal (decide (B4Destination g s v z u))::envU
    let envR := Value.nat rest::envD
    have hn : Eval p env0 (.isnil (.var 4)) (.nat 0) 6 := Eval.isnil_pair (Eval.var rfl)
    have hu : Eval p env0 (.fst (.var 4)) (.nat u.val) 6 := Eval.fst (Eval.var rfl)
    have hdCall : Eval p envU (.call 9202 [.var 1,.var 2,.var 3,.var 4,.var 0,.var 6])
        (boolVal (decide (B4Destination g s v z u))) (29+td+p.length+1) :=
      Eval.call (Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl)
        (Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl) (Evals.nil envU))))))) hdest hd
    have hrCall : Eval p envD (.call 9203 [.var 2,.var 3,.var 4,.var 5,.snd (.var 6),.var 7]) (.nat rest)
        (41+tr+p.length+1) :=
      Eval.call (Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl)
        (Evals.cons (Eval.var rfl) (Evals.cons (Eval.snd (Eval.var rfl)) (Evals.cons (Eval.var rfl) (Evals.nil envD))))))) hcount hr
    have hrest : rest≤n := (show rest≤us.length from List.countP_le_length).trans
      (by have := hlen; simp only [List.length_cons] at this; omega)
    have hAddBound : scalarCost .add rest 1≤Arithmetic.scalarCeiling (n+3) := by
      apply Arithmetic.scalarCost_bound <;> (try simp only [evalOp]) <;> omega
    cases hb : (decide (B4Destination g s v z u)) with
    | false =>
      have hc : Eval p envR (.var 1) (.nat 0) 2 := by simp only [envR,envD,hb,boolVal]; exact Eval.var rfl
      have hf := Eval.ite_zero (yes := .bin .add (.var 0) (.lit 1)) hc (Eval.var (p := p) (env := envR) (i := 0) rfl)
      have hall := Eval.ite_zero (yes := .lit 0) hn (Eval.letE hu (Eval.letE hdCall (Eval.letE hrCall hf)))
      refine ⟨6+(6+(29+td+p.length+1+(41+tr+p.length+1+(2+1+1)+1)+1)+1)+1,?_,?_⟩
      · simpa only [b4CountScanBody19,destCountFinish15,List.countP_cons,hb,ite_false] using hall
      · simp only [List.length_cons] at *
        unfold b4CountStep19 at *
        nlinarith
    | true =>
      have hc : Eval p envR (.var 1) (.nat 1) 2 := by simp only [envR,envD,hb,boolVal]; exact Eval.var rfl
      have hadd : Eval p envR (.bin .add (.var 0) (.lit 1)) (.nat (rest+1))
          (3+scalarCost .add rest 1) := by
        simpa only [Nat.size_one] using Eval.bin .add (Eval.var (p := p) (env := envR) (i := 0) rfl) (Eval.lit envR 1)
      have hf := Eval.ite_pos (no := .var 0) (by decide) hc hadd
      have hall := Eval.ite_zero (yes := .lit 0) hn (Eval.letE hu (Eval.letE hdCall (Eval.letE hrCall hf)))
      refine ⟨6+(6+(29+td+p.length+1+(41+tr+p.length+1+
        (2+(3+scalarCost .add rest 1)+Nat.size 1+1)+1)+1)+1)+1,?_,?_⟩
      · simpa only [b4CountScanBody19,destCountFinish15,List.countP_cons,hb,ite_true] using hall
      · simp only [List.length_cons,Nat.size_one] at *
        unfold b4CountStep19 at *
        nlinarith

theorem b4_count_execution19 {n : Nat} (G : EGraph n) (s : State n)
    (hs : s.length≤3*n) (he : G.edges.length≤n*n) (v z : Fin n) :
    BoundedRun b4CountProgram19 [edgesVal G,stateVal s,.nat v.val,.nat z.val,.nat n]
      b4CountBody19 (.nat (b4Count G s v z)) (b4CountTime19 b4CountProgram19 n) := by
  let p := b4CountProgram19
  let env := [edgesVal G,stateVal s,.nat v.val,.nat z.val,.nat n]
  let vs := List.finRange n
  let env1 := natsVal (vs.map Fin.val)::env
  have range := Arithmetic.range_body_execution p rfl rfl n
  have rangeCall : Eval p env (.call 101 [.var 4]) (natsVal (vs.map Fin.val)) (7+Arithmetic.rangeTime p n+p.length+1) := by
    have h := Eval.call (Evals.cons (Eval.var (show env[4]?=some (.nat n) from rfl)) (Evals.nil env)) (show lookup p 101=some Arithmetic.rangeBody from rfl) range
    simpa only [vs,List.map_coe_finRange,natsVal] using h
  obtain ⟨ts,hscan,hS⟩ := b4_count_scan_execution19 p rfl rfl rfl rfl rfl rfl rfl rfl rfl G s hs he v z vs (by simp [vs])
  have scanCall : Eval p env1 (.call 9203 [.var 1,.var 2,.var 3,.var 4,.var 0,.var 5])
      (.nat (vs.countP (fun u => decide (B4Destination G s v z u)))) (28+ts+p.length+1) :=
    Eval.call (Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl)
      (Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl) (Evals.nil env1))))))) rfl hscan
  refine ⟨(7+Arithmetic.rangeTime p n+p.length+1)+(28+ts+p.length+1)+1,?_,?_⟩
  · simpa only [b4CountBody19,b4Count,vs] using Eval.letE rangeCall scanCall
  · simp only [vs,List.length_finRange] at hS
    change (7+Arithmetic.rangeTime p n+p.length+1)+(28+ts+p.length+1)+1≤b4CountTime19 p n
    unfold b4CountTime19
    omega

theorem b4_count_time_polynomial19 (p : Program) (n : Nat) :
    b4CountTime19 p n≤100000000*(p.length+1)*(n+5)^7 := by
  have range := Arithmetic.rangeTime_bound p n
  have dest := b4_destination_time_polynomial19 p n
  unfold b4CountTime19 b4CountStep19
  apply le_trans (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add range
    (Nat.mul_le_mul_right (n+1) (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right dest _) _) _))) _) _)
  unfold Arithmetic.scalarCeiling
  generalize p.length=P
  ring_nf
  omega

theorem b4_count_polynomial_eval19 {n : Nat} (G : EGraph n) (s : State n)
    (hs : s.length≤3*n) (he : G.edges.length≤n*n) (v z : Fin n) :
    ∃ticks, Eval b4CountProgram19 [edgesVal G,stateVal s,.nat v.val,.nat z.val,.nat n]
      b4CountBody19 (.nat (b4Count G s v z)) ticks ∧
      ticks≤100000000*(b4CountProgram19.length+1)*(n+5)^7 := by
  obtain ⟨t,ht,hT⟩ := b4_count_execution19 G s hs he v z
  exact ⟨t,ht,hT.trans (b4_count_time_polynomial19 _ _)⟩

end SmallDiameterColoring.D3C65.Ordinary19
