import SmallDiameterColoring.C65GainTerminalRAM20

namespace SmallDiameterColoring.D3C65.Gain.Physical20
open Exec SIM14 SIM14.SAT SIM14.Propagation Physical19
set_option maxRecDepth 10000
set_option maxHeartbeats 3000000

theorem terminal_data_query_source20 {n : Nat} (s : Flat19 n) (a : TwoSAT.AssignmentData n) :
    TwoSAT.eraseColoring (TwoSAT.TerminalColorData.mk s.domains a).query=
      decodeTerminal (decode19 s) (TwoSAT.eraseAssignment a.query) := by
  funext u
  simp only [TwoSAT.eraseColoring,TwoSAT.TerminalColorData.query,decodeTerminal,
    (TwoSAT.viewC_spec _ _).1,terminal_view_flat20,TwoSAT.eraseAssignment]

theorem materialized_terminal_source20 {n : Nat} (s : Flat19 n) :
    materializedTerminal20 s=(terminalSATC (decode19 s)).1.map (fun a => (materializedWitness (decode19 s) a).colors) := by
  simp only [materializedTerminal20,terminalData20,Option.map_map,Function.comp_def]
  congr 1
  funext a
  rw [Sampling.materializeDataC_exact]
  have spec:=TwoSAT.materializeC_spec (TwoSAT.TerminalColorData.mk s.domains a).query (3*s.domains.length+n+13)
    (fun u => TwoSAT.TerminalColorData.query_bound _ u)
  rw [spec.1,terminal_data_query_source20]
  simp only [materializedWitness,List.finRange,List.map_ofFn,Function.comp_def]

theorem gain_materialize_execution20 {n : Nat} (answer : TwoSAT.TerminalColorData n)
    (hs : answer.state.length≤3*n) :
    BoundedRun gainTerminalProgram20 [terminalVal15 answer,.nat n] materializeBody15
      (listVal ((Sampling.materializeDataC answer).1.map colorVal15))
      (10000000000*(gainTerminalProgram20.length+1)*(n+10)^10) := by
  let p:=gainTerminalProgram20
  obtain ⟨t,run,cost⟩:=materialize_source_execution15 p gain_terminal_code20 answer hs
  have materialized : (Sampling.materializeDataC answer).2≤n*(10*n+17)+3 := by
    rw [Sampling.materializeDataC_exact]
    exact (TwoSAT.materializeC_spec answer.query (10*n+13) (by
      intro u
      have bound:=TwoSAT.TerminalColorData.query_bound answer u
      omega)).2
  have factor:=materializeFactor_polynomial15 p n
  have paid:=cost.trans (Nat.mul_le_mul factor materialized)
  have num : (100000000*(p.length+1)*(n+10)^8)*(n*(10*n+17)+3)≤10000000000*(p.length+1)*(n+10)^10 := by
    generalize p.length=P
    ring_nf
    omega
  exact ⟨t,run,paid.trans num⟩

def gainOutputCoefficient20 : Nat := gainSATCoefficient20+10000000000*(gainTerminalProgram20.length+1)+2*gainTerminalProgram20.length+100

theorem gain_materialized_terminal_execution20 {n : Nat} (s : Flat19 n) (hs : s.domains.length≤3*n)
    (bound : ∀x∈s.tables,x.1≤3*n+3 ∧ x.2≤3*n+3) (ht : s.tables.length≤9*n*n) :
    ∃ticks,Eval gainTerminalProgram20 [.nat n,stateVal s.domains,pairsVal s.tables] gainMaterializedBody20
      (match materializedTerminal20 s with | none => .nil | some colors => .pair (listVal (colors.map colorVal15)) .nil) ticks ∧
      ticks≤gainOutputCoefficient20*(n+10)^26 := by
  let p:=gainTerminalProgram20
  let env0:=[Value.nat n,stateVal s.domains,pairsVal s.tables]
  let env1:=terminalOptionVal15 (terminalData20 s)::env0
  obtain ⟨ta,term,aCost⟩:=gain_terminal_assignment_execution20 s hs bound ht
  have args : Evals p env0 [.var 0,.var 1,.var 2] [.nat n,stateVal s.domains,pairsVal s.tables] 10 :=
    Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl) (Evals.nil _)))
  have call:=Eval.call args (show lookup p 9614=some gainTerminalBody20 from rfl) term
  have post : ∃t,Eval p env1
      (.ite (.isnil (.var 0)) .nil (.letE (.call 185 [.fst (.var 0),.var 1]) (.pair (.var 0) .nil)))
      (match materializedTerminal20 s with | none => .nil | some colors => .pair (listVal (colors.map colorVal15)) .nil) t ∧
      t≤10000000000*(p.length+1)*(n+10)^10+p.length+20 := by
    cases result:terminalData20 s with
    | none =>
      have test : Eval p env1 (.isnil (.var 0)) (.nat 1) 2 := by
        simpa only [env1,result,terminalOptionVal15] using Eval.isnil_nil (Eval.var (p:=p) (env:=[Value.nil]++env0) (i:=0) rfl)
      refine ⟨5,?_,by omega⟩
      simpa only [materializedTerminal20,result,Option.map_none,Nat.size_one] using
        Eval.ite_pos (no:=.letE (.call 185 [.fst (.var 0),.var 1]) (.pair (.var 0) .nil)) (by decide : (1:Nat)≠0) test (Eval.nil env1)
    | some answer =>
      have state : answer.state=s.domains := by
        unfold terminalData20 at result
        obtain ⟨a,_,same⟩:=Option.map_eq_some_iff.mp result
        rw [←same]
      obtain ⟨tm,mat,mCost⟩:=gain_materialize_execution20 answer (by rw [state];exact hs)
      have test : Eval p env1 (.isnil (.var 0)) (.nat 0) 2 := by
        simpa only [env1,result,terminalOptionVal15] using Eval.isnil_pair (Eval.var (p:=p) (env:=[Value.pair (terminalVal15 answer) .nil]++env0) (i:=0) rfl)
      have mArgs : Evals p env1 [.fst (.var 0),.var 1] [terminalVal15 answer,.nat n] 7 := by
        have root : Eval p env1 (.var 0) (.pair (terminalVal15 answer) .nil) 1 := by
          simpa only [env1,result,terminalOptionVal15] using Eval.var (p:=p) (env:=env1) (i:=0) rfl
        exact Evals.cons (Eval.fst root) (Evals.cons (Eval.var rfl) (Evals.nil _))
      have callMat:=Eval.call mArgs (show lookup p 185=some materializeBody15 from rfl) mat
      let output:=listVal ((Sampling.materializeDataC answer).1.map colorVal15)
      have returned : Eval p (output::env1) (.pair (.var 0) .nil) (.pair output .nil) 3 := Eval.pair (Eval.var rfl) (Eval.nil _)
      have run:=Eval.ite_zero (yes:=.nil) test (Eval.letE callMat returned)
      refine ⟨2+((7+tm+p.length+1)+3+1)+1,?_,?_⟩
      · simpa only [materializedTerminal20,result,Option.map_some] using run
      · dsimp only [p] at mCost ⊢
        omega
  obtain ⟨tp,post,pCost⟩:=post
  refine ⟨(10+ta+p.length+1)+tp+1,Eval.letE call post,?_⟩
  have power : (n+10)^10≤(n+10)^26:=Nat.pow_le_pow_right (by omega) (by decide)
  have paid:=Nat.mul_le_mul_left (10000000000*(p.length+1)) power
  have one : 1≤(n+10)^26:=Nat.one_le_pow _ _ (by omega)
  have fixed : 2*p.length+100≤(2*p.length+100)*(n+10)^26 := Nat.le_mul_of_pos_right _ (by omega)
  unfold gainOutputCoefficient20
  dsimp only [p] at paid fixed ⊢
  nlinarith

def guardedOutput20 {n : Nat} (s : Flat19 n) : Option (List Color) :=
  if rejected (decode19 s)=false then materializedTerminal20 s else none

theorem guarded_output_source20 {n : Nat} (s : Flat19 n) :
    guardedOutput20 s=(terminal (decode19 s)).map TerminalWitness.colors := by
  rw [guardedOutput20,materialized_terminal_source20,terminal]
  split
  · simp only [Option.map_map,Function.comp_def]
  · rfl

theorem guarded_output_complete20 {n : Nat} (s : Flat19 n) (short : shortLists (decode19 s)) :
    (∃colors,guardedOutput20 s=some colors) ↔ ∃c,Models (decode19 s) c := by
  rw [guarded_output_source20]
  constructor
  · rintro ⟨colors,found⟩
    obtain ⟨w,hw,_⟩:=Option.map_eq_some_iff.mp found
    exact ⟨w.query,terminal_sound (decode19 s) short w hw⟩
  · intro model
    obtain ⟨w,hw,_⟩:=terminal_complete (decode19 s) short model
    exact ⟨w.colors,by rw [hw];rfl⟩

end SmallDiameterColoring.D3C65.Gain.Physical20
