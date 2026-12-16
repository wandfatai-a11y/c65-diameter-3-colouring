import SmallDiameterColoring.D2Branches15
import SmallDiameterColoring.D2Article15

namespace SmallDiameterColoring.SIM14.D2Program15
open SAT Family15 Propagation Arithmetic Parameters

set_option maxHeartbeats 6000000
set_option maxRecDepth 4096
attribute [local irreducible] Sampling.compositionM0

-- Code availability only. No field supplies an answer or an Eval derivation.
structure NodeCode15 (p : Program) : Prop where
  branch : BranchCode15 p
  h109 : lookup p 109=some cutoffBody
  h110 : lookup p 110=some trialsBody
  h111 : lookup p 111=some trialPrimeBody
  h112 : lookup p 112=some findPrimeBody
  h113 : lookup p 113=some certifiedModuliBody
  h351 : lookup p 351=some branchesBody15

def nodeDirect15 (p : Program) (n : Nat) : Nat :=
  1000*(p.length+1)+Sampling.compositionM0.size+100+
    10*scalarCeiling (n+2)+10*scalarUniform15 (n+Sampling.compositionM0+2)

def nodeFactor15 (p : Program) (n : Nat) : Nat :=
  saturateFactor p n+rejectFactor p n+muTime p n+
    4*parameterUniform15 p (n+Sampling.compositionM0+2)+
    1000000000*(p.length+1)*(n+10)^8+
    1000000000000*(p.length+1)*(n+10)^14+
    1000000*(p.length+1)*(n+10)^12+branchesFactor15 p n+nodeDirect15 p n

private theorem node_pay_linear15 (u f t T : Nat) (hu : u≤f*t) (ht : t≤T) :
    u≤f*(T+1)^2 := by
  have hh : t≤(T+1)^2 := by nlinarith
  exact hu.trans (Nat.mul_le_mul_left f hh)

private theorem node_pay_square15 (u f t T : Nat) (hu : u≤f*(t+1)^2) (ht : t≤T) :
    u≤f*(T+1)^2 := hu.trans (Nat.mul_le_mul_left f (Nat.pow_le_pow_left (by omega) 2))

private theorem node_pay_constant15 (u f T : Nat) (hu : u≤f) : u≤f*(T+1)^2 := by
  have h : 1≤(T+1)^2 := Nat.one_le_pow 2 _ (by omega)
  exact hu.trans (by simpa only [Nat.mul_one] using Nat.mul_le_mul_left f h)

private theorem node_mu_le15 {n : Nat} (s : Exec.State n) : (Exec.muC s).1≤n := by
  rw [(Exec.muC_spec s).1]
  unfold Exec.mu
  exact List.countP_le_length.trans (by simp)

private theorem node_modulus_bound15 (m n : Nat) (hm : m≤n) :
    1+(Sampling.certifiedModuliC m).1≤2*n+2 := by
  have hs := Sampling.primeSearch_spec (max m 1) (by omega)
  rw [Sampling.certifiedModuliC_value]
  unfold Sampling.certifiedModuli
  have hp := hs.1.two_le
  have hh := hs.2.2
  omega

theorem node_source_execution15 {n : Nat} (p : Program) (code : NodeCode15 p)
    (g : Exec.EGraph n) (initial : Nat) (hi : initial≤n)
    (s : Exec.State n) (hs : s.length≤3*n) (he : g.edges.length≤n*n) :
    BoundedRun p [edgesVal g,.nat initial,stateVal s,.nat n] nodeBody15
      (decisionVal15 (Sampling.nodeDataC g initial s).1)
      (nodeFactor15 p n*((Sampling.nodeDataC g initial s).2+1)^2) := by
  let leaf := code.branch.full.leafCode
  let c := leaf.family
  let state := (Exec.saturateC g s).1
  have hstate : (Exec.saturateC g s).1=state := rfl
  have hlen : state.length≤3*n := by
    dsimp [state]
    rw [Exec.saturateC_result]
    exact (Exec.saturate_spec g s).2.2.1.trans hs
  have hm : (Exec.muC state).1≤n := node_mu_le15 state
  obtain ⟨ts,es,bs⟩ := saturate_source_execution p c.h0 c.h1 c.h2 c.h3 c.h4 c.h5 c.h7 c.h8 c.h9 c.h100 c.h101 g s
  obtain ⟨tr,er,br⟩ := reject_source_execution p c.h0 c.h10 c.h11 c.h100 c.h101 state
  let env0 := [edgesVal g,Value.nat initial,stateVal s,Value.nat n]
  let env1 := stateVal state::env0
  let env2 := boolVal (Exec.rejectC state).1::env1
  have esc : Eval p env0 (.call 5 [.var 0,.var 2,.var 3]) (stateVal state) (ts+p.length+13) := by
    convert Eval.call (Evals.cons (Eval.var (i := 0) rfl) (Evals.cons (Eval.var (i := 2) rfl)
      (Evals.cons (Eval.var (i := 3) rfl) (Evals.nil env0)))) c.h5 es using 1 <;> ring
  have erc : Eval p env1 (.call 12 [.var 0,.var 4]) (boolVal (Exec.rejectC state).1) (tr+p.length+10) := by
    convert Eval.call (Evals.cons (Eval.var (i := 0) rfl) (Evals.cons (Eval.var (i := 4) rfl) (Evals.nil env1))) c.h12 er using 1 <;> ring
  have hdir0 : 2*p.length+31≤nodeDirect15 p n := by unfold nodeDirect15; omega
  cases hr : (Exec.rejectC state).1 with
  | true =>
    have ec : Eval p env2 (.var 0) (.nat 1) 1 := by simpa only [env2,hr,boolVal] using (Eval.var (p := p) (i := 0) (env := env2) rfl)
    have ep : Eval p env2 (.pair (.lit 0) .nil) (.pair (.nat 0) .nil) 3 := by
      simpa only [Nat.size_zero] using Eval.pair (Eval.lit env2 0) (Eval.nil env2)
    have ef := Eval.ite_pos (no := .letE (.call 15 [.var 1,.var 5])
      (.ite (.bin .eq (.var 0) (.lit 0))
        (.pair (.lit 0) (.call 182 [.var 3,.var 2,.var 6]))
        (.letE (.call 109 [.var 4,.lit Sampling.compositionM0])
          (.ite (.bin .le (.var 1) (.var 0))
            (.pair (.lit 0) (.call 190 [.var 4,.var 3,.var 7]))
            (.letE (.call 113 [.var 1])
              (.pair (.lit 1) (.call 351 [.var 5,.var 4,.var 6,.bin .add (.lit 1) (.var 0),.var 8])))))))
      (by decide : (1:Nat)≠0) ec ep
    have hall := Eval.letE esc (Eval.letE erc ef)
    refine ⟨ts+tr+2*p.length+31,?_,?_⟩
    · convert hall using 1 <;> (try simp only [nodeBody15,Sampling.nodeDataC,hstate,hr,Bool.true_eq,ite_true,decisionVal15,terminalOptionVal15,Nat.size_one]) <;> ring
    · simp only [Sampling.nodeDataC,hstate,hr,Bool.true_eq,ite_true]
      let T := (Exec.saturateC g s).2+(Exec.rejectC state).2+2
      have hS := node_pay_linear15 ts (saturateFactor p n) (Exec.saturateC g s).2 T bs (by dsimp [T]; omega)
      have hR := node_pay_linear15 tr (rejectFactor p n) (Exec.rejectC state).2 T br (by dsimp [T]; omega)
      have hD := node_pay_constant15 (2*p.length+31) (nodeDirect15 p n) T hdir0
      change ts+tr+2*p.length+31≤nodeFactor15 p n*(T+1)^2
      unfold nodeFactor15
      simp only [Nat.add_mul]
      omega
  | false =>
    obtain ⟨tm,em,bm⟩ := mu_source_execution p c.h0 c.h14 c.h100 c.h101 state hlen
    let env3 := Value.nat (Exec.muC state).1::env2
    have emc : Eval p env2 (.call 15 [.var 1,.var 5]) (.nat (Exec.muC state).1) (tm+p.length+12) := by
      convert Eval.call (Evals.cons (Eval.var (i := 1) rfl) (Evals.cons (Eval.var (i := 5) rfl) (Evals.nil env2))) c.h15 em using 1 <;> ring
    have ez : Eval p env3 (.bin .eq (.var 0) (.lit 0))
        (.nat (if (Exec.muC state).1=0 then 1 else 0)) (2+scalarCost .eq (Exec.muC state).1 0) := by
      simpa only [evalOp,Nat.size_zero] using Eval.bin .eq (Eval.var (p := p) (env := env3) (i := 0) rfl) (Eval.lit env3 0)
    have bz : scalarCost .eq (Exec.muC state).1 0≤scalarCeiling (n+2) := by
      apply scalarCost_bound .eq _ _ (n+4) (by omega) (by omega)
      simp only [evalOp]; split <;> omega
    have erfalse : Eval p env2 (.var 0) (.nat 0) 1 := by
      simpa only [env2,hr,boolVal] using (Eval.var (p := p) (env := env2) (i := 0) rfl)
    by_cases hz : (Exec.muC state).1=0
    · obtain ⟨tt,et,bt⟩ := terminal_polynomial_execution15 p leaf.reduction g state hlen
      have etc : Eval p env3 (.call 182 [.var 3,.var 2,.var 6])
          (terminalOptionVal15 (Sampling.terminalFirstOrderC g state).1) (tt+p.length+19) := by
        convert Eval.call (Evals.cons (Eval.var (i := 3) rfl) (Evals.cons (Eval.var (i := 2) rfl)
          (Evals.cons (Eval.var (i := 6) rfl) (Evals.nil env3)))) leaf.reduction.terminal et using 1 <;> ring
      have ep := Eval.pair (Eval.lit env3 0) etc
      have ef := Eval.ite_pos (no := .letE (.call 109 [.var 4,.lit Sampling.compositionM0])
        (.ite (.bin .le (.var 1) (.var 0)) (.pair (.lit 0) (.call 190 [.var 4,.var 3,.var 7]))
          (.letE (.call 113 [.var 1]) (.pair (.lit 1)
            (.call 351 [.var 5,.var 4,.var 6,.bin .add (.lit 1) (.var 0),.var 8])))))
        (by decide : (1:Nat)≠0) (by simpa only [hz,ite_true] using ez) ep
      have hf := Eval.ite_zero (yes := .pair (.lit 0) .nil) erfalse (Eval.letE emc ef)
      have hall := Eval.letE esc (Eval.letE erc hf)
      refine ⟨ts+tr+tm+tt+4*p.length+65+scalarCost .eq (Exec.muC state).1 0,?_,?_⟩
      · convert hall using 1 <;> (try simp only [nodeBody15,Sampling.nodeDataC,hstate,hr,Bool.false_eq_true,ite_false,hz,ite_true,decisionVal15,Nat.size_zero,Nat.size_one]) <;> ring
      · simp only [Sampling.nodeDataC,hstate,hr,Bool.false_eq_true,ite_false,hz,ite_true]
        let T := (Exec.saturateC g s).2+(Exec.rejectC state).2+(Exec.muC state).2+(Sampling.terminalFirstOrderC g state).2+4
        have hS := node_pay_linear15 ts (saturateFactor p n) (Exec.saturateC g s).2 T bs (by dsimp [T]; omega)
        have hR := node_pay_linear15 tr (rejectFactor p n) (Exec.rejectC state).2 T br (by dsimp [T]; omega)
        have hM := node_pay_constant15 tm (muTime p n) T bm
        have hT := node_pay_square15 tt (1000000000*(p.length+1)*(n+10)^8) (Sampling.terminalFirstOrderC g state).2 T bt (by dsimp [T]; omega)
        have hD := node_pay_constant15 (4*p.length+65+scalarCost .eq (Exec.muC state).1 0) (nodeDirect15 p n) T (by unfold nodeDirect15; omega)
        have hfin : ts+tr+tm+tt+4*p.length+65+scalarCost .eq (Exec.muC state).1 0≤nodeFactor15 p n*(T+1)^2 := by
          unfold nodeFactor15
          simp only [Nat.add_mul]
          omega
        simpa only [hz] using hfin
    · let M := n+Sampling.compositionM0+2
      obtain ⟨_,_,_,tc,_,_,_,ec,bparam⟩ := parameter_operations_uniform15 p c.h100 c.h101
        code.branch.full.h102 code.branch.full.h103 code.branch.h104 code.branch.h105
        initial (Exec.muC state).1 Sampling.compositionM0 M (by dsimp [M]; omega)
        (by dsimp [M]; omega) (by dsimp [M]; omega)
      have bc : tc≤4*parameterUniform15 p M := by omega
      let cutoff := (D2.smallCutoffC initial Sampling.compositionM0).1
      have hcutoff : (D2.smallCutoffC initial Sampling.compositionM0).1=cutoff := rfl
      let env4 := Value.nat cutoff::env3
      have ecc : Eval p env3 (.call 109 [.var 4,.lit Sampling.compositionM0]) (.nat cutoff)
          (tc+p.length+Sampling.compositionM0.size+10) := by
        convert Eval.call (Evals.cons (Eval.var (i := 4) rfl) (Evals.cons (Eval.lit env3 Sampling.compositionM0) (Evals.nil env3))) code.h109 ec using 1 <;> ring
      have ecTest : Eval p env4 (.bin .le (.var 1) (.var 0))
          (.nat (if (Exec.muC state).1≤cutoff then 1 else 0)) (3+scalarCost .le (Exec.muC state).1 cutoff) := by
        simpa only [evalOp] using Eval.bin .le (Eval.var (p := p) (env := env4) (i := 1) rfl) (Eval.var (i := 0) rfl)
      have hcVal : cutoff≤M^20+M := by
        have hh := Nat.pow_le_pow_left ((D2.ell_le_initial09 initial).trans (show initial+2≤M by dsimp [M]; omega)) 20
        dsimp only [cutoff]
        rw [D2.smallCutoffC_value]
        unfold D2.smallCutoff
        exact max_le (by dsimp [M]; omega) (by omega)
      have bcmp : scalarCost .le (Exec.muC state).1 cutoff≤scalarUniform15 M := by
        unfold scalarUniform15 scalarCeiling
        apply scalarCost_bound .le (Exec.muC state).1 cutoff (M^20+M+5+2) (by dsimp [M] at *; omega) (by omega)
        simp only [evalOp]; split <;> omega
      by_cases hc : (Exec.muC state).1≤cutoff
      · obtain ⟨tl,el,bl⟩ := leaf_polynomial_execution15 p leaf g state hlen he
        have elc : Eval p env4 (.call 190 [.var 4,.var 3,.var 7])
            (terminalOptionVal15 (Sampling.leafFirstOrderC g state).1) (tl+p.length+22) := by
          convert Eval.call (Evals.cons (Eval.var (i := 4) rfl) (Evals.cons (Eval.var (i := 3) rfl)
            (Evals.cons (Eval.var (i := 7) rfl) (Evals.nil env4)))) leaf.leaf el using 1 <;> ring
        have eLeaf := Eval.pair (Eval.lit env4 0) elc
        have eCut := Eval.ite_pos (no := .letE (.call 113 [.var 1])
          (.pair (.lit 1) (.call 351 [.var 5,.var 4,.var 6,.bin .add (.lit 1) (.var 0),.var 8])))
          (by decide : (1:Nat)≠0) (by simpa only [hc,ite_true] using ecTest) eLeaf
        have eZero := Eval.ite_zero (yes := .pair (.lit 0) (.call 182 [.var 3,.var 2,.var 6]))
          (by simpa only [hz,ite_false] using ez) (Eval.letE ecc eCut)
        have eReject := Eval.ite_zero (yes := .pair (.lit 0) .nil) erfalse (Eval.letE emc eZero)
        have hall := Eval.letE esc (Eval.letE erc eReject)
        refine ⟨ts+tr+tm+tc+tl+5*p.length+Sampling.compositionM0.size+83+scalarCost .eq (Exec.muC state).1 0+scalarCost .le (Exec.muC state).1 cutoff,?_,?_⟩
        · convert hall using 1 <;> (try simp only [nodeBody15,Sampling.nodeDataC,hstate,hr,Bool.false_eq_true,ite_false,hz,hcutoff,hc,ite_true,decisionVal15,Nat.size_zero,Nat.size_one]) <;> ring
        · let T := (Exec.saturateC g s).2+(Exec.rejectC state).2+(Exec.muC state).2+
              (D2.smallCutoffC initial Sampling.compositionM0).2+(Sampling.leafFirstOrderC g state).2+5
          have hS := node_pay_linear15 ts (saturateFactor p n) (Exec.saturateC g s).2 T bs (by dsimp [T]; omega)
          have hR := node_pay_linear15 tr (rejectFactor p n) (Exec.rejectC state).2 T br (by dsimp [T]; omega)
          have hM := node_pay_constant15 tm (muTime p n) T bm
          have hC := node_pay_constant15 tc (4*parameterUniform15 p M) T bc
          have hL := node_pay_square15 tl (1000000000000*(p.length+1)*(n+10)^14) (Sampling.leafFirstOrderC g state).2 T bl (by dsimp [T]; omega)
          have hD := node_pay_constant15
            (5*p.length+Sampling.compositionM0.size+100+scalarCost .eq (Exec.muC state).1 0+scalarCost .le (Exec.muC state).1 cutoff)
            (nodeDirect15 p n) T (by unfold nodeDirect15; dsimp [M] at *; omega)
          have hUpper : ts+tr+tm+tc+tl+5*p.length+Sampling.compositionM0.size+100+
              scalarCost .eq (Exec.muC state).1 0+scalarCost .le (Exec.muC state).1 cutoff≤nodeFactor15 p n*(T+1)^2 := by
            unfold nodeFactor15
            dsimp [M] at hC
            simp only [Nat.add_mul]
            omega
          simp only [Sampling.nodeDataC,hstate,hr,Bool.false_eq_true,ite_false,hz,hcutoff,hc,ite_true]
          change _≤nodeFactor15 p n*(T+1)^2
          apply le_trans _ hUpper
          omega
      · obtain ⟨tp,ep,bp⟩ := certifiedModuli_source_overhead p c.h100 c.h101 code.h110 code.h111 code.h112 (Exec.muC state).1
        have bp' : tp≤1000000*(p.length+1)*(n+10)^12*(Sampling.certifiedModuliC (Exec.muC state).1).2 := by
          apply bp.trans
          exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 12))
        let q := 1+(Sampling.certifiedModuliC (Exec.muC state).1).1
        obtain ⟨tb,eb,bb⟩ := branches_source_execution15 p code.branch g state hlen he initial hi q (by dsimp [q]; omega)
          (node_modulus_bound15 _ _ hm)
        let env5 := Value.nat (Sampling.certifiedModuliC (Exec.muC state).1).1::env4
        have epc : Eval p env4 (.call 113 [.var 1]) (.nat (Sampling.certifiedModuliC (Exec.muC state).1).1) (tp+p.length+5) := by
          convert Eval.call (Evals.cons (Eval.var (i := 1) rfl) (Evals.nil env4)) code.h113 ep using 1 <;> ring
        have eAdd : Eval p env5 (.bin .add (.lit 1) (.var 0)) (.nat q)
            (3+scalarCost .add 1 (Sampling.certifiedModuliC (Exec.muC state).1).1) := by
          simpa only [evalOp,Nat.size_one] using Eval.bin .add (Eval.lit env5 1) (Eval.var (p := p) (env := env5) (i := 0) rfl)
        have ebc : Eval p env5 (.call 351 [.var 5,.var 4,.var 6,.bin .add (.lit 1) (.var 0),.var 8])
            (statesVal (Sampling.branchesDataC g state initial q (by dsimp [q]; omega)).1)
            (tb+p.length+37+scalarCost .add 1 (Sampling.certifiedModuliC (Exec.muC state).1).1) := by
          convert Eval.call (Evals.cons (Eval.var (i := 5) rfl) (Evals.cons (Eval.var (i := 4) rfl) (Evals.cons (Eval.var (i := 6) rfl)
            (Evals.cons eAdd (Evals.cons (Eval.var (i := 8) rfl) (Evals.nil env5)))))) code.h351 eb using 1 <;> ring
        have eBranch := Eval.pair (Eval.lit env5 1) ebc
        have eCut := Eval.ite_zero (yes := .pair (.lit 0) (.call 190 [.var 4,.var 3,.var 7]))
          (by simpa only [hc,ite_false] using ecTest) (Eval.letE epc eBranch)
        have eZero := Eval.ite_zero (yes := .pair (.lit 0) (.call 182 [.var 3,.var 2,.var 6]))
          (by simpa only [hz,ite_false] using ez) (Eval.letE ecc eCut)
        have eReject := Eval.ite_zero (yes := .pair (.lit 0) .nil) erfalse (Eval.letE emc eZero)
        have hall := Eval.letE esc (Eval.letE erc eReject)
        refine ⟨ts+tr+tm+tc+tp+tb+6*p.length+Sampling.compositionM0.size+104+scalarCost .eq (Exec.muC state).1 0+scalarCost .le (Exec.muC state).1 cutoff+scalarCost .add 1 (Sampling.certifiedModuliC (Exec.muC state).1).1,?_,?_⟩
        · convert hall using 1 <;> (try simp only [nodeBody15,Sampling.nodeDataC,hstate,hr,Bool.false_eq_true,ite_false,hz,hcutoff,hc,decisionVal15,q,Nat.size_zero,Nat.size_one]) <;> ring
        · let T := (Exec.saturateC g s).2+(Exec.rejectC state).2+(Exec.muC state).2+
              (D2.smallCutoffC initial Sampling.compositionM0).2+(Sampling.certifiedModuliC (Exec.muC state).1).2+
              (Sampling.branchesDataC g state initial q (by dsimp [q]; omega)).2+7
          have hS := node_pay_linear15 ts (saturateFactor p n) (Exec.saturateC g s).2 T bs (by dsimp [T]; omega)
          have hR := node_pay_linear15 tr (rejectFactor p n) (Exec.rejectC state).2 T br (by dsimp [T]; omega)
          have hM := node_pay_constant15 tm (muTime p n) T bm
          have hC := node_pay_constant15 tc (4*parameterUniform15 p M) T bc
          have hP := node_pay_linear15 tp (1000000*(p.length+1)*(n+10)^12) (Sampling.certifiedModuliC (Exec.muC state).1).2 T bp' (by dsimp [T]; omega)
          have hB := node_pay_square15 tb (branchesFactor15 p n) (Sampling.branchesDataC g state initial q (by dsimp [q]; omega)).2 T bb (by dsimp [T]; omega)
          have bAdd' : scalarCost .add 1 (Sampling.certifiedModuliC (Exec.muC state).1).1≤scalarUniform15 M := by
            have hq := node_modulus_bound15 _ _ hm
            have hMM : M≤M^20 := Nat.le_pow (by decide)
            unfold scalarUniform15 scalarCeiling
            apply scalarCost_bound .add 1 (Sampling.certifiedModuliC (Exec.muC state).1).1 (M^20+M+5+2) (by dsimp [M]; omega) (by dsimp [M] at *; omega)
            simp only [evalOp]; dsimp [M] at *; omega
          have hD := node_pay_constant15
            (6*p.length+Sampling.compositionM0.size+150+scalarCost .eq (Exec.muC state).1 0+scalarCost .le (Exec.muC state).1 cutoff+
              scalarCost .add 1 (Sampling.certifiedModuliC (Exec.muC state).1).1)
            (nodeDirect15 p n) T (by unfold nodeDirect15; dsimp [M] at *; omega)
          have hUpper : ts+tr+tm+tc+tp+tb+6*p.length+Sampling.compositionM0.size+150+
              scalarCost .eq (Exec.muC state).1 0+scalarCost .le (Exec.muC state).1 cutoff+
              scalarCost .add 1 (Sampling.certifiedModuliC (Exec.muC state).1).1≤nodeFactor15 p n*(T+1)^2 := by
            unfold nodeFactor15
            dsimp [M] at hC
            simp only [Nat.add_mul]
            omega
          simp only [Sampling.nodeDataC,hstate,hr,Bool.false_eq_true,ite_false,hz,hcutoff,hc]
          change _≤nodeFactor15 p n*(T+1)^2
          apply le_trans _ hUpper
          omega

-- The earlier proof-local contract is discharged by the concrete body above.
theorem node_operational15 {n : Nat} (p : Program) (code : NodeCode15 p)
    (g : Exec.EGraph n) (initial : Nat) (hi : initial≤n) (he : g.edges.length≤n*n) :
    NodeOperational15 p g initial (nodeFactor15 p n) := by
  intro s hs
  exact node_source_execution15 p code g initial hi s hs he

theorem complete_materialized_execution15 {n : Nat} (p : Program) (code : NodeCode15 p)
    (h13 : lookup p 13=some normalizeBody) (h350 : lookup p 350=some nodeBody15)
    (h352 : lookup p 352=some executeBody15) (h353 : lookup p 353=some scanBody15)
    (h354 : lookup p 354=some articleSolveBody15)
    (g : Exec.EGraph n) (s : Exec.State n) (hs : s.length≤3*n) (he : g.edges.length≤n*n) :
    BoundedRun p [edgesVal g,stateVal s,.nat n] articleMaterializedBody15
      (match (Sampling.articleMaterializedDataC g s).1 with
       | none => .nil | some cs => .pair (listVal (cs.map colorVal15)) .nil)
      (materializedFactor15 p n (nodeFactor15 p n)*((Sampling.articleMaterializedDataC g s).2+1)^2) :=
  materialized_from_concrete_node15 p code.branch.full.leafCode h13 h350 h352 h353 h354
    g (nodeFactor15 p n) (fun initial hi => node_operational15 p code g initial hi he) s hs he

end SmallDiameterColoring.SIM14.D2Program15
