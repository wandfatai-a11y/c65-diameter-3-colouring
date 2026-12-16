import SmallDiameterColoring.D2OrchestrationCode15
import SmallDiameterColoring.NodeChildBounds15

namespace SmallDiameterColoring.SIM14.D2Program15

open SAT Family15 Propagation Arithmetic

set_option maxHeartbeats 4000000

-- Proof-local composition interface for the FIXED nodeBody15, not a runtime
-- callback. The final D2 theorem must instantiate it with the concrete node
-- derivation; this file alone does not discharge that remaining obligation.
def NodeOperational15 {n : Nat} (p : Program) (g : Exec.EGraph n) (initial B : Nat) : Prop :=
  ∀ s : Exec.State n, s.length≤3*n → ∃ t,
    Eval p [edgesVal g,.nat initial,stateVal s,.nat n] nodeBody15
      (decisionVal15 (Sampling.nodeDataC g initial s).1) t ∧
    t≤B*((Sampling.nodeDataC g initial s).2+1)^2

def executeFactor15 (p : Program) (n B : Nat) := B+10*p.length+200+4*scalarCeiling (n+2)

private theorem sumSquares2_15 (a b c : Nat) :
    (a+1)^2+(b+1)^2+1≤(a+b+c+2)^2 := by ring_nf; omega

private theorem scan_from_execute15 {n : Nat} (p : Program) (g : Exec.EGraph n) (initial fuel B : Nat)
    (hex : lookup p 352=some executeBody15) (hscan : lookup p 353=some scanBody15)
    (hExec : ∀ s : Exec.State n, s.length≤3*n → BoundedRun p
      [edgesVal g,.nat initial,.nat fuel,stateVal s,.nat n] executeBody15
      (terminalOptionVal15 (Sampling.executeDataC g initial fuel s).1)
      (executeFactor15 p n B*((Sampling.executeDataC g initial fuel s).2+1)^2))
    (states : List (Exec.State n)) (hs : ∀s∈states, s.length≤3*n) :
    BoundedRun p [edgesVal g,.nat initial,.nat fuel,statesVal states,.nat n] scanBody15
      (terminalOptionVal15 (Sampling.scanChildrenDataC g initial fuel states).1)
      (executeFactor15 p n B*((Sampling.scanChildrenDataC g initial fuel states).2+1)^2) := by
  let K := executeFactor15 p n B
  induction states with
  | nil =>
    have hc : Eval p [edgesVal g,.nat initial,.nat fuel,statesVal (n := n) [],.nat n]
        (.isnil (.var 3)) (.nat 1) 5 := Eval.isnil_nil (Eval.var rfl)
    have h := Eval.ite_pos (no := .letE (.call 352 [.var 0,.var 1,.var 2,.fst (.var 3),.var 4])
      (.ite (.isnil (.var 0)) (.call 353 [.var 1,.var 2,.var 3,.snd (.var 4),.var 5]) (.var 0)))
      (by decide : (1:Nat)≠0) hc (Eval.nil _)
    refine ⟨8,?_,?_⟩
    · simpa [scanBody15,Sampling.scanChildrenDataC,terminalOptionVal15] using h
    · simp only [Sampling.scanChildrenDataC]
      unfold executeFactor15
      omega
  | cons s states ih =>
    obtain ⟨te,hte,hbe⟩ := hExec s (hs s (by simp))
    let first := Sampling.executeDataC g initial fuel s
    have hea : Evals p [edgesVal g,.nat initial,.nat fuel,statesVal (s::states),.nat n]
        [.var 0,.var 1,.var 2,.fst (.var 3),.var 4]
        [edgesVal g,.nat initial,.nat fuel,stateVal s,.nat n] 22 :=
      Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl)
        (Evals.cons (Eval.fst (Eval.var rfl)) (Evals.cons (Eval.var rfl) (Evals.nil _)))))
    have hec := Eval.call hea hex hte
    have hc : Eval p [edgesVal g,.nat initial,.nat fuel,statesVal (s::states),.nat n]
        (.isnil (.var 3)) (.nat 0) 5 := Eval.isnil_pair (Eval.var rfl)
    cases hf : first.1 with
    | some answer =>
      have hf' : (Sampling.executeDataC g initial fuel s).1=some answer := hf
      rw [hf'] at hec
      have hi : Eval p [terminalOptionVal15 (some answer),edgesVal g,.nat initial,.nat fuel,statesVal (s::states),.nat n]
          (.isnil (.var 0)) (.nat 0) 2 := Eval.isnil_pair (Eval.var rfl)
      have hfinish := Eval.ite_zero (yes := .call 353 [.var 1,.var 2,.var 3,.snd (.var 4),.var 5]) hi
        (Eval.var (p := p) (env := [terminalOptionVal15 (some answer),edgesVal g,.nat initial,.nat fuel,statesVal (s::states),.nat n]) (i := 0) rfl)
      have h := Eval.ite_zero (yes := .nil) hc (Eval.letE hec hfinish)
      refine ⟨te+p.length+34,?_,?_⟩
      · convert h using 1 <;> (try simp only [scanBody15,Sampling.scanChildrenDataC,hf',terminalOptionVal15]) <;> ring
      · simp only [Sampling.scanChildrenDataC,hf']
        change te+p.length+34≤K*(first.2+3)^2
        have hd : p.length+34≤K := by dsimp [K,executeFactor15]; omega
        have hsq : (first.2+1)^2+1≤(first.2+3)^2 := by ring_nf; omega
        have hb : te+p.length+34≤K*((first.2+1)^2+1) := by nlinarith only [hbe,hd]
        exact hb.trans (Nat.mul_le_mul_left K hsq)
    | none =>
      have hf' : (Sampling.executeDataC g initial fuel s).1=none := hf
      rw [hf'] at hec
      obtain ⟨tr,htr,hbr⟩ := ih (by intro t ht; exact hs t (by simp [ht]))
      let tail := Sampling.scanChildrenDataC g initial fuel states
      have hra : Evals p [.nil,edgesVal g,.nat initial,.nat fuel,statesVal (s::states),.nat n]
          [.var 1,.var 2,.var 3,.snd (.var 4),.var 5]
          [edgesVal g,.nat initial,.nat fuel,statesVal states,.nat n] 27 :=
        Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl)
          (Evals.cons (Eval.snd (Eval.var rfl)) (Evals.cons (Eval.var rfl) (Evals.nil _)))))
      have hrc := Eval.call hra hscan htr
      have hi : Eval p [.nil,edgesVal g,.nat initial,.nat fuel,statesVal (s::states),.nat n]
          (.isnil (.var 0)) (.nat 1) 2 := Eval.isnil_nil (Eval.var rfl)
      have hfinish := Eval.ite_pos (no := .var 0) (by decide : (1:Nat)≠0) hi hrc
      have h := Eval.ite_zero (yes := .nil) hc (Eval.letE hec hfinish)
      refine ⟨te+tr+2*p.length+62,?_,?_⟩
      · convert h using 1 <;> (try simp only [scanBody15,Sampling.scanChildrenDataC,hf',terminalOptionVal15,Nat.size_one]) <;> ring
      · simp only [Sampling.scanChildrenDataC,hf']
        change te+tr+2*p.length+62≤K*(first.2+tail.2+3)^2
        have hd : 2*p.length+62≤K := by dsimp [K,executeFactor15]; omega
        have hsq : (first.2+1)^2+(tail.2+1)^2+1≤(first.2+tail.2+3)^2 := by ring_nf; omega
        have hb : te+tr+2*p.length+62≤K*((first.2+1)^2+(tail.2+1)^2+1) := by nlinarith only [hbe,hbr,hd]
        exact hb.trans (Nat.mul_le_mul_left K hsq)

theorem execute_from_concrete_node15 {n : Nat} (p : Program) (g : Exec.EGraph n) (initial B : Nat)
    (hnode : lookup p 350=some nodeBody15) (hex : lookup p 352=some executeBody15)
    (hscan : lookup p 353=some scanBody15) (hNode : NodeOperational15 p g initial B)
    (fuel : Nat) (hf : fuel≤n+1) (s : Exec.State n) (hs : s.length≤3*n) :
    BoundedRun p [edgesVal g,.nat initial,.nat fuel,stateVal s,.nat n] executeBody15
      (terminalOptionVal15 (Sampling.executeDataC g initial fuel s).1)
      (executeFactor15 p n B*((Sampling.executeDataC g initial fuel s).2+1)^2) := by
  let K := executeFactor15 p n B
  induction fuel generalizing s with
  | zero =>
    have hc : Eval p [edgesVal g,.nat initial,.nat 0,stateVal s,.nat n] (.bin .eq (.var 2) (.lit 0)) (.nat 1)
        (4+scalarCost .eq 0 0) := by
      simpa [evalOp] using Eval.bin .eq
        (Eval.var (p := p) (rfl : ([edgesVal g,Value.nat initial,.nat 0,stateVal s,.nat n] : List Value)[2]?=some (.nat 0)))
        (Eval.lit [edgesVal g,.nat initial,.nat 0,stateVal s,.nat n] 0)
    have h := Eval.ite_pos (no := .letE (.call 350 [.var 0,.var 1,.var 3,.var 4])
      (.ite (.bin .eq (.fst (.var 0)) (.lit 0)) (.snd (.var 0))
        (.call 353 [.var 1,.var 2,.bin .sub (.var 3) (.lit 1),.snd (.var 0),.var 5])))
      (by decide : (1:Nat)≠0) hc (Eval.nil _)
    refine ⟨7+scalarCost .eq 0 0,?_,?_⟩
    · convert h using 1 <;> simp [executeBody15,Sampling.executeDataC,terminalOptionVal15] <;> ring
    · simp only [Sampling.executeDataC]
      dsimp [executeFactor15]
      norm_num [scalarCost,evalOp]
      omega
  | succ fuel ih =>
    obtain ⟨tn,htn,hbn⟩ := hNode s hs
    let node := Sampling.nodeDataC g initial s
    have hna : Evals p [edgesVal g,.nat initial,.nat (fuel+1),stateVal s,.nat n]
        [.var 0,.var 1,.var 3,.var 4] [edgesVal g,.nat initial,stateVal s,.nat n] 17 :=
      Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl) (Evals.nil _))))
    have hnc := Eval.call hna hnode htn
    have hc : Eval p [edgesVal g,.nat initial,.nat (fuel+1),stateVal s,.nat n]
        (.bin .eq (.var 2) (.lit 0)) (.nat 0) (4+scalarCost .eq (fuel+1) 0) := by
      simpa [evalOp] using Eval.bin .eq
        (Eval.var (p := p) (rfl : ([edgesVal g,Value.nat initial,.nat (fuel+1),stateVal s,.nat n] : List Value)[2]?=some (.nat (fuel+1))))
        (Eval.lit [edgesVal g,.nat initial,.nat (fuel+1),stateVal s,.nat n] 0)
    have heq : scalarCost .eq (fuel+1) 0≤scalarCeiling (n+2) := by
      apply scalarCost_bound .eq _ _ (n+2+2) <;> simp [evalOp] <;> omega
    have hs0 : scalarCost .eq 0 0≤scalarCeiling (n+2) := by
      apply scalarCost_bound .eq _ _ (n+2+2) <;> simp [evalOp] <;> omega
    have hs1 : scalarCost .eq 1 0≤scalarCeiling (n+2) := by
      apply scalarCost_bound .eq _ _ (n+2+2) <;> simp [evalOp] <;> omega
    have hsubBound : scalarCost .sub (fuel+1) 1≤scalarCeiling (n+2) := by
      apply scalarCost_bound .sub _ _ (n+2+2) <;> simp [evalOp] <;> omega
    have hBF : B≤K := by dsimp [K,executeFactor15]; omega
    have hnK : tn≤K*(node.2+1)^2 := hbn.trans (Nat.mul_le_mul_right _ hBF)
    cases hn : node.1 with
    | done answer =>
      have hn' : (Sampling.nodeDataC g initial s).1=.done answer := hn
      rw [hn'] at hnc
      let env := [decisionVal15 (.done answer),edgesVal g,Value.nat initial,.nat (fuel+1),stateVal s,.nat n]
      have htag : Eval p env (.bin .eq (.fst (.var 0)) (.lit 0)) (.nat 1) (3+scalarCost .eq 0 0) := by
        simpa [evalOp] using Eval.bin .eq (Eval.fst (Eval.var (p := p) (rfl : env[0]?=some (decisionVal15 (.done answer))))) (Eval.lit env 0)
      have hout : Eval p env (.snd (.var 0)) (terminalOptionVal15 answer) 2 := Eval.snd (Eval.var rfl)
      have hfinish := Eval.ite_pos (no := .call 353 [.var 1,.var 2,.bin .sub (.var 3) (.lit 1),.snd (.var 0),.var 5])
        (by decide : (1:Nat)≠0) htag hout
      have h := Eval.ite_zero (yes := .nil) hc (Eval.letE hnc hfinish)
      refine ⟨tn+p.length+31+scalarCost .eq (fuel+1) 0+scalarCost .eq 0 0,?_,?_⟩
      · convert h using 1 <;> (try simp only [executeBody15,Sampling.executeDataC,hn',decisionVal15,env,Nat.size_one]) <;> ring
      · simp only [Sampling.executeDataC,hn']
        change _≤K*(node.2+2)^2
        have hd : p.length+31+scalarCost .eq (fuel+1) 0+scalarCost .eq 0 0≤K := by dsimp [K,executeFactor15]; omega
        have hsq : (node.2+1)^2+1≤(node.2+2)^2 := by ring_nf; omega
        have hb : tn+p.length+31+scalarCost .eq (fuel+1) 0+scalarCost .eq 0 0≤K*((node.2+1)^2+1) := by nlinarith only [hnK,hd]
        exact hb.trans (Nat.mul_le_mul_left K hsq)
    | split children =>
      have hn' : (Sampling.nodeDataC g initial s).1=.split children := hn
      rw [hn'] at hnc
      have hchildren := Sampling.nodeDataC_child_size15 g initial s hs children hn'
      obtain ⟨tr,htr,hbr⟩ := scan_from_execute15 p g initial fuel B hex hscan
        (by intro t ht; exact ih (by omega) t ht) children hchildren
      let scanned := Sampling.scanChildrenDataC g initial fuel children
      let env := [decisionVal15 (.split children),edgesVal g,Value.nat initial,.nat (fuel+1),stateVal s,.nat n]
      have htag : Eval p env (.bin .eq (.fst (.var 0)) (.lit 0)) (.nat 0) (3+scalarCost .eq 1 0) := by
        simpa [evalOp] using Eval.bin .eq (Eval.fst (Eval.var (p := p) (rfl : env[0]?=some (decisionVal15 (.split children))))) (Eval.lit env 0)
      have hsub : Eval p env (.bin .sub (.var 3) (.lit 1)) (.nat fuel) (6+scalarCost .sub (fuel+1) 1) := by
        simpa [evalOp] using Eval.bin .sub
          (Eval.var (p := p) (rfl : env[3]?=some (.nat (fuel+1)))) (Eval.lit env 1)
      have hra : Evals p env [.var 1,.var 2,.bin .sub (.var 3) (.lit 1),.snd (.var 0),.var 5]
          [edgesVal g,.nat initial,.nat fuel,statesVal children,.nat n] (25+scalarCost .sub (fuel+1) 1) := by
        convert Evals.cons (Eval.var (p := p) (env := env) (i := 1) rfl)
          (Evals.cons (Eval.var (p := p) (env := env) (i := 2) rfl) (Evals.cons hsub
            (Evals.cons (Eval.snd (Eval.var (p := p) (env := env) (i := 0) rfl))
              (Evals.cons (Eval.var (p := p) (env := env) (i := 5) rfl) (Evals.nil env))))) using 1 <;> ring
      have hrc := Eval.call hra hscan htr
      have hfinish := Eval.ite_zero (yes := .snd (.var 0)) htag hrc
      have h := Eval.ite_zero (yes := .nil) hc (Eval.letE hnc hfinish)
      refine ⟨tn+tr+2*p.length+54+scalarCost .eq (fuel+1) 0+scalarCost .eq 1 0+scalarCost .sub (fuel+1) 1,?_,?_⟩
      · convert h using 1 <;> (try simp only [executeBody15,Sampling.executeDataC,hn',decisionVal15,env,Nat.size_one]) <;> ring
      · simp only [Sampling.executeDataC,hn']
        change _≤K*(node.2+scanned.2+2)^2
        have hd : 2*p.length+54+scalarCost .eq (fuel+1) 0+scalarCost .eq 1 0+scalarCost .sub (fuel+1) 1≤K := by dsimp [K,executeFactor15]; omega
        have hsq : (node.2+1)^2+(scanned.2+1)^2+1≤(node.2+scanned.2+2)^2 := by ring_nf; omega
        have hb : tn+tr+2*p.length+54+scalarCost .eq (fuel+1) 0+scalarCost .eq 1 0+scalarCost .sub (fuel+1) 1≤
            K*((node.2+1)^2+(scanned.2+1)^2+1) := by nlinarith only [hnK,hbr,hd]
        exact hb.trans (Nat.mul_le_mul_left K hsq)

theorem scan_from_concrete_node15 {n : Nat} (p : Program) (g : Exec.EGraph n) (initial B : Nat)
    (hnode : lookup p 350=some nodeBody15) (hex : lookup p 352=some executeBody15)
    (hscan : lookup p 353=some scanBody15) (hNode : NodeOperational15 p g initial B)
    (fuel : Nat) (hf : fuel≤n+1) (states : List (Exec.State n)) (hs : ∀s∈states, s.length≤3*n) :
    BoundedRun p [edgesVal g,.nat initial,.nat fuel,statesVal states,.nat n] scanBody15
      (terminalOptionVal15 (Sampling.scanChildrenDataC g initial fuel states).1)
      (executeFactor15 p n B*((Sampling.scanChildrenDataC g initial fuel states).2+1)^2) :=
  scan_from_execute15 p g initial fuel B hex hscan
    (fun s hs => execute_from_concrete_node15 p g initial B hnode hex hscan hNode fuel hf s hs) states hs

end SmallDiameterColoring.SIM14.D2Program15
