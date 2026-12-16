import SmallDiameterColoring.C65SamplingLive20

namespace SmallDiameterColoring.D3C65.SamplingRAM20
open Exec D3 SIM14 SIM14.Propagation SIM14.Arithmetic SamplingCost19
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

def rejectFactor20 (P : Program) (n : Nat) : Nat := rejectFactor P n*(n*(9*n+14)+n+3)

theorem reject_eval20 {n : Nat} (P : Program) (h0:lookup P 0=some memPairBody)
    (h10:lookup P 10=some emptyAtBody) (h11:lookup P 11=some emptyScanBody)
    (h100:lookup P 100=some appendBody) (h101:lookup P 101=some rangeBody)
    (s : State n) (hs:s.length≤3*n) :
    BoundedRun P [stateVal s,.nat n] rejectBody (boolVal (reject19 s).1)
      (rejectFactor20 P n*(reject19 s).2) := by
  obtain ⟨t,ht,hT⟩:=reject_source_execution P h0 h10 h11 h100 h101 s
  have value:(rejectC s).1=(reject19 s).1 := (rejectC_spec s).1.trans (reject_value19 s).symm
  rw [value] at ht
  have paid: t≤rejectFactor20 P n := hT.trans (Nat.mul_le_mul_left _ ((rejectC_spec s).2.trans (by nlinarith)))
  have positive:1≤(reject19 s).2 := by unfold reject19;dsimp only;omega
  exact ⟨t,ht,paid.trans (by simpa only [Nat.mul_one] using Nat.mul_le_mul_left (rejectFactor20 P n) positive)⟩

theorem lost_difference20 {n : Nat} (initial current : State n)
    (restricted:Restricts (sem current) (sem initial)) :
    Controller18.lost18 initial current=mu initial-mu current := by
  have h:=Survival.lost_ternary_count initial current restricted
  unfold Controller18.lost18
  omega

def exitBody20 : Expr := .letE (.call 15 [.var 0,.var 2])
  (.letE (.call 15 [.var 2,.var 3])
    (.bin .lt (.var 1) (.bin .mul (.lit 8192) (.bin .sub (.var 1) (.var 0)))))

def exitTime20 (P : Program) (n : Nat) : Nat :=
  2*muTime P n+2*P.length+100+3*scalarCeiling (8193*n+8192)

theorem exit_eval20 {n : Nat} (P : Program) (h0:lookup P 0=some memPairBody)
    (h14:lookup P 14=some muScanBody) (h15:lookup P 15=some muBody)
    (h100:lookup P 100=some appendBody) (h101:lookup P 101=some rangeBody)
    (initial current : State n) (hi:initial.length≤3*n) (hc:current.length≤3*n)
    (restricted:Restricts (sem current) (sem initial)) :
    BoundedRun P [stateVal initial,stateVal current,.nat n] exitBody20 (boolVal (exit19 initial current).1)
      (exitTime20 P n*(exit19 initial current).2) := by
  let a:=mu initial
  let b:=mu current
  let env0:=[stateVal initial,stateVal current,Value.nat n]
  let env1:=Value.nat a::env0
  let env2:=Value.nat b::env1
  obtain ⟨ti,ei,hI⟩:=mu_source_execution P h0 h14 h100 h101 initial hi
  rw [(muC_spec initial).1] at ei
  have ai:Evals P env0 [.var 0,.var 2] [stateVal initial,.nat n] 7 :=
    Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl) (Evals.nil _))
  have initialRun:=Eval.call ai h15 ei
  obtain ⟨tc,ec,hC⟩:=mu_source_execution P h0 h14 h100 h101 current hc
  rw [(muC_spec current).1] at ec
  have ac:Evals P env1 [.var 2,.var 3] [stateVal current,.nat n] 10 :=
    Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl) (Evals.nil _))
  have currentRun:=Eval.call ac h15 ec
  have difference:=Eval.bin BinOp.sub (Eval.var (p:=P) (env:=env2) (i:=1) rfl) (Eval.var (p:=P) (env:=env2) (i:=0) rfl)
  have scaled:=Eval.bin BinOp.mul (Eval.lit (p:=P) env2 8192) difference
  have compared:=Eval.bin BinOp.lt (Eval.var (p:=P) (env:=env2) (i:=1) rfl) scaled
  have value:Value.nat (evalOp .lt a (8192*(a-b)))=boolVal (exit19 initial current).1 := by
    simp only [exit_value19,Controller18.exit18,lost_difference20 initial current restricted,a,b,evalOp,boolVal,decide_eq_true_eq]
  have size8192:(8192:Nat).size=14 := by
    have h:=Nat.size_pow (n:=13)
    norm_num at h
    exact h
  have arithmetic : Eval P env2 (.bin .lt (.var 1) (.bin .mul (.lit 8192) (.bin .sub (.var 1) (.var 0))))
      (boolVal (exit19 initial current).1)
      (20+scalarCost .sub a b+scalarCost .mul 8192 (a-b)+scalarCost .lt a (8192*(a-b))) := by
    change Eval P env2 _ (Value.nat (evalOp .lt a (8192*(a-b)))) _ at compared
    rw [value] at compared
    convert compared using 1 <;> simp only [evalOp,Nat.reduceAdd,size8192] <;> omega
  have ha:a≤n := D2.mu_le_vertices initial
  have hb:b≤n := D2.mu_le_vertices current
  have sub:scalarCost .sub a b≤scalarCeiling (8193*n+8192) := by
    apply scalarCost_bound <;> (try simp only [evalOp]) <;> omega
  have mul:scalarCost .mul 8192 (a-b)≤scalarCeiling (8193*n+8192) := by
    apply scalarCost_bound <;> (try simp only [evalOp]) <;> omega
  have lt:scalarCost .lt a (8192*(a-b))≤scalarCeiling (8193*n+8192) := by
    apply scalarCost_bound
    · omega
    · omega
    · simp only [evalOp];split <;> omega
  have positive:1≤(exit19 initial current).2 := by unfold exit19;dsimp only;omega
  refine ⟨(7+ti+P.length+1)+((10+tc+P.length+1)+(20+scalarCost .sub a b+
    scalarCost .mul 8192 (a-b)+scalarCost .lt a (8192*(a-b)))+1)+1,?_,?_⟩
  · simpa only [exitBody20,env0,env1,env2,a,b] using Eval.letE initialRun (Eval.letE currentRun arithmetic)
  · have direct:(7+ti+P.length+1)+((10+tc+P.length+1)+(20+scalarCost .sub a b+
        scalarCost .mul 8192 (a-b)+scalarCost .lt a (8192*(a-b)))+1)+1≤exitTime20 P n := by unfold exitTime20;omega
    exact direct.trans (by simpa only [Nat.mul_one] using Nat.mul_le_mul_left (exitTime20 P n) positive)

def guardEntries20 : Program := [(9480,exitBody20)]
def guardProgram20 : Program := liveProgram20++guardEntries20

theorem exit_closed_eval20 {n : Nat} (initial current : State n) (hi:initial.length≤3*n)
    (hc:current.length≤3*n) (restricted:Restricts (sem current) (sem initial)) :
    BoundedRun guardProgram20 [stateVal initial,stateVal current,.nat n] exitBody20 (boolVal (exit19 initial current).1)
      (exitTime20 guardProgram20 n*(exit19 initial current).2) := exit_eval20 guardProgram20 rfl rfl rfl rfl rfl initial current hi hc restricted

end SmallDiameterColoring.D3C65.SamplingRAM20
