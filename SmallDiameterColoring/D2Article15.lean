import SmallDiameterColoring.D2Executor15
import SmallDiameterColoring.LeafPrograms15

namespace SmallDiameterColoring.SIM14.D2Program15

open SAT Family15 Propagation Arithmetic

set_option maxHeartbeats 4000000

def articleFactor15 (p : Program) (n B : Nat) :=
  1000000000*(p.length+1)*(n+5)^10+1000000*(p.length+1)*(n+5)^5+
    executeFactor15 p n B+5*p.length+100+scalarCeiling (n+2)

theorem article_from_concrete_node15 {n : Nat} (p : Program) (code : LeafCode15 p)
    (hnorm : lookup p 13=some normalizeBody) (hnode : lookup p 350=some nodeBody15)
    (hex : lookup p 352=some executeBody15) (hscan : lookup p 353=some scanBody15)
    (g : Exec.EGraph n) (B : Nat) (hNode : ∀ initial≤n, NodeOperational15 p g initial B)
    (s : Exec.State n) (hs : s.length≤3*n) (he : g.edges.length≤n*n) :
    BoundedRun p [edgesVal g,stateVal s,.nat n] articleSolveBody15
      (terminalOptionVal15 (Sampling.articleSolveDataC g s).1)
      (articleFactor15 p n B*((Sampling.articleSolveDataC g s).2+1)^2) := by
  let normalized := Exec.normalizeC g s
  let K := articleFactor15 p n B
  obtain ⟨tn,htn,hbn⟩ := normalize_operational_polynomial p code.family.h0 code.family.h1 code.family.h2 code.family.h3
    code.family.h4 code.family.h5 code.family.h7 code.family.h8 code.family.h9 code.family.h10 code.family.h11 code.family.h12
    code.family.h100 code.family.h101 g s hs he
  have hna : Evals p [edgesVal g,stateVal s,.nat n] [.var 0,.var 1,.var 2] [edgesVal g,stateVal s,.nat n] 10 :=
    Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl) (Evals.nil _)))
  have hnc := Eval.call hna hnorm htn
  cases hn : normalized.1 with
  | none =>
    have hn' : (Exec.normalizeC g s).1=none := hn
    rw [hn'] at hnc
    have hi : Eval p [.nil,edgesVal g,stateVal s,.nat n] (.isnil (.var 0)) (.nat 1) 2 := Eval.isnil_nil (Eval.var rfl)
    have hfinish := Eval.ite_pos (no := .letE (.call 15 [.fst (.var 0),.var 3])
      (.call 352 [.var 2,.var 0,.bin .add (.var 0) (.lit 1),.fst (.var 1),.var 4]))
      (by decide : (1:Nat)≠0) hi (Eval.nil _)
    have h := Eval.letE hnc hfinish
    refine ⟨tn+p.length+17,?_,?_⟩
    · convert h using 1 <;> (try simp only [articleSolveBody15,Sampling.articleSolveDataC,hn',stateOptionVal,terminalOptionVal15,Nat.size_one]) <;> ring
    · have hdir : tn+p.length+17≤K := by dsimp [K,articleFactor15]; omega
      have hpos : 1≤((Sampling.articleSolveDataC g s).2+1)^2 := Nat.one_le_pow 2 _ (by omega)
      exact hdir.trans (by simpa only [Nat.mul_one] using Nat.mul_le_mul_left K hpos)
  | some t =>
    have hn' : (Exec.normalizeC g s).1=some t := hn
    rw [hn'] at hnc
    have htsat : t=Exec.saturate g s := by
      simp only [Exec.normalizeC,Exec.saturateC_result] at hn'
      split at hn'
      · contradiction
      · exact (Option.some.inj hn').symm
    have hlen : t.length≤3*n := by rw [htsat]; exact (Exec.saturate_spec g s).2.2.1.trans hs
    let initial := (Exec.muC t).1
    have hmu : initial≤n := by
      dsimp [initial]
      rw [(Exec.muC_spec t).1]
      unfold Exec.mu
      exact List.countP_le_length.trans (by simp)
    obtain ⟨tm,htm,hbm⟩ := mu_source_execution p code.family.h0 code.family.h14 code.family.h100 code.family.h101 t hlen
    have hma : Evals p [stateOptionVal (some t),edgesVal g,stateVal s,.nat n]
        [.fst (.var 0),.var 3] [stateVal t,.nat n] 9 :=
      Evals.cons (Eval.fst (Eval.var rfl)) (Evals.cons (Eval.var rfl) (Evals.nil _))
    have hmc := Eval.call hma code.family.h15 htm
    obtain ⟨te,hte,hbe⟩ := execute_from_concrete_node15 p g initial B hnode hex hscan (hNode initial hmu)
      (initial+1) (by omega) t hlen
    let env := [Value.nat initial,stateOptionVal (some t),edgesVal g,stateVal s,Value.nat n]
    have hadd : Eval p env (.bin .add (.var 0) (.lit 1)) (.nat (initial+1)) (3+scalarCost .add initial 1) := by
      simpa only [evalOp,Nat.size_one] using Eval.bin .add (Eval.var (p := p) (rfl : env[0]?=some (.nat initial))) (Eval.lit env 1)
    have hea : Evals p env [.var 2,.var 0,.bin .add (.var 0) (.lit 1),.fst (.var 1),.var 4]
        [edgesVal g,.nat initial,.nat (initial+1),stateVal t,.nat n] (21+scalarCost .add initial 1) := by
      convert Evals.cons (Eval.var (p := p) (env := env) (i := 2) rfl)
        (Evals.cons (Eval.var (p := p) (env := env) (i := 0) rfl) (Evals.cons hadd
          (Evals.cons (Eval.fst (Eval.var (p := p) (env := env) (i := 1) rfl))
            (Evals.cons (Eval.var (p := p) (env := env) (i := 4) rfl) (Evals.nil env))))) using 1 <;> ring
    have hec := Eval.call hea hex hte
    have hi : Eval p [stateOptionVal (some t),edgesVal g,stateVal s,.nat n] (.isnil (.var 0)) (.nat 0) 2 :=
      Eval.isnil_pair (Eval.var rfl)
    have hfinish := Eval.ite_zero (yes := .nil) hi (Eval.letE hmc hec)
    have h := Eval.letE hnc hfinish
    refine ⟨tn+tm+te+3*p.length+48+scalarCost .add initial 1,?_,?_⟩
    · convert h using 1 <;> (try simp only [articleSolveBody15,Sampling.articleSolveDataC,hn',stateOptionVal,terminalOptionVal15,initial,env]) <;> ring
    · have hmBound := hbm.trans (muTime_polynomial p n)
      have hscalar : scalarCost .add initial 1≤scalarCeiling (n+2) := by
        apply scalarCost_bound .add _ _ (n+2+2) <;> (try simp only [evalOp]) <;> omega
      have hF : executeFactor15 p n B≤K := by dsimp [K,articleFactor15]; omega
      let solved := Sampling.executeDataC g initial (initial+1) t
      have hbase : tn+tm+3*p.length+48+scalarCost .add initial 1≤
          K-executeFactor15 p n B := by dsimp [K,articleFactor15]; omega
      have hpos : 1≤(solved.2+1)^2 := Nat.one_le_pow 2 _ (by omega)
      have htotal : tn+tm+te+3*p.length+48+scalarCost .add initial 1≤K*(solved.2+1)^2 := by
        have hmulti := Nat.mul_le_mul_left (K-executeFactor15 p n B) hpos
        have hle := Nat.sub_add_cancel hF
        nlinarith only [hbase,hbe,hmulti,hle]
      have htBound : solved.2+1≤(Sampling.articleSolveDataC g s).2+1 := by
        simp only [Sampling.articleSolveDataC,hn']
        change solved.2+1≤normalized.2+(Exec.muC t).2+solved.2+3+1
        omega
      exact htotal.trans (Nat.mul_le_mul_left K (Nat.pow_le_pow_left htBound 2))

def materializedFactor15 (p : Program) (n B : Nat) := articleFactor15 p n B+materializeFactor15 p n+3*p.length+50

theorem materialized_from_concrete_node15 {n : Nat} (p : Program) (code : LeafCode15 p)
    (hnorm : lookup p 13=some normalizeBody) (hnode : lookup p 350=some nodeBody15)
    (hex : lookup p 352=some executeBody15) (hscan : lookup p 353=some scanBody15)
    (harticle : lookup p 354=some articleSolveBody15)
    (g : Exec.EGraph n) (B : Nat) (hNode : ∀ initial≤n, NodeOperational15 p g initial B)
    (s : Exec.State n) (hs : s.length≤3*n) (he : g.edges.length≤n*n) :
    BoundedRun p [edgesVal g,stateVal s,.nat n] articleMaterializedBody15
      (match (Sampling.articleMaterializedDataC g s).1 with | none => .nil | some cs => .pair (listVal (cs.map colorVal15)) .nil)
      (materializedFactor15 p n B*((Sampling.articleMaterializedDataC g s).2+1)^2) := by
  let K := materializedFactor15 p n B
  let source := Sampling.articleSolveDataC g s
  obtain ⟨ta,hta,hba⟩ := article_from_concrete_node15 p code hnorm hnode hex hscan g B hNode s hs he
  have haa : Evals p [edgesVal g,stateVal s,.nat n] [.var 0,.var 1,.var 2] [edgesVal g,stateVal s,.nat n] 10 :=
    Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl) (Evals.nil _)))
  have hac := Eval.call haa harticle hta
  have hAF : articleFactor15 p n B≤K := by dsimp [K,materializedFactor15]; omega
  have haK : ta≤K*(source.2+1)^2 := hba.trans (Nat.mul_le_mul_right _ hAF)
  cases ha : source.1 with
  | none =>
    have ha' : (Sampling.articleSolveDataC g s).1=none := ha
    rw [ha'] at hac
    have hi : Eval p [.nil,edgesVal g,stateVal s,.nat n] (.isnil (.var 0)) (.nat 1) 2 := Eval.isnil_nil (Eval.var rfl)
    have hfinish := Eval.ite_pos (no := .pair (.call 185 [.fst (.var 0),.var 3]) .nil) (by decide : (1:Nat)≠0) hi (Eval.nil _)
    have h := Eval.letE hac hfinish
    refine ⟨ta+p.length+17,?_,?_⟩
    · convert h using 1 <;> (try simp only [articleMaterializedBody15,Sampling.articleMaterializedDataC,ha',terminalOptionVal15,Nat.size_one]) <;> ring
    · simp only [Sampling.articleMaterializedDataC,ha']
      change ta+p.length+17≤K*(source.2+2)^2
      have hd : p.length+17≤K := by dsimp [K,materializedFactor15]; omega
      have hsq : (source.2+1)^2+1≤(source.2+2)^2 := by ring_nf; omega
      have hb : ta+p.length+17≤K*((source.2+1)^2+1) := by nlinarith only [haK,hd]
      exact hb.trans (Nat.mul_le_mul_left K hsq)
  | some answer =>
    have ha' : (Sampling.articleSolveDataC g s).1=some answer := ha
    rw [ha'] at hac
    have hlen : answer.state.length≤3*n := (Sampling.articleSolveDataC_answer_sublist15 g s answer ha').length_le.trans hs
    obtain ⟨tm,htm,hbm⟩ := materialize_source_execution15 p code.reduction answer hlen
    have hma : Evals p [terminalOptionVal15 (some answer),edgesVal g,stateVal s,.nat n] [.fst (.var 0),.var 3]
        [terminalVal15 answer,.nat n] 9 := Evals.cons (Eval.fst (Eval.var rfl)) (Evals.cons (Eval.var rfl) (Evals.nil _))
    have hmc := Eval.call hma code.reduction.materialize htm
    have hi : Eval p [terminalOptionVal15 (some answer),edgesVal g,stateVal s,.nat n] (.isnil (.var 0)) (.nat 0) 2 := Eval.isnil_pair (Eval.var rfl)
    have hfinish := Eval.ite_zero (yes := .nil) hi (Eval.pair hmc (Eval.nil _))
    have h := Eval.letE hac hfinish
    refine ⟨ta+tm+2*p.length+27,?_,?_⟩
    · convert h using 1 <;> (try simp only [articleMaterializedBody15,Sampling.articleMaterializedDataC,ha',terminalOptionVal15]) <;> ring
    · let mat := Sampling.materializeDataC answer
      have hMF : materializeFactor15 p n≤K := by dsimp [K,materializedFactor15]; omega
      have hmK : tm≤K*(mat.2+1)^2 := hbm.trans (Nat.mul_le_mul hMF (by nlinarith : mat.2≤(mat.2+1)^2))
      have hd : 2*p.length+27≤K := by dsimp [K,materializedFactor15]; omega
      have hsq : (source.2+1)^2+(mat.2+1)^2+1≤(source.2+mat.2+3)^2 := by ring_nf; omega
      have hb : ta+tm+2*p.length+27≤K*((source.2+1)^2+(mat.2+1)^2+1) := by nlinarith only [haK,hmK,hd]
      simp only [Sampling.articleMaterializedDataC,ha']
      exact hb.trans (Nat.mul_le_mul_left K hsq)

theorem materializedFactor_upper15 (p : Program) (n B : Nat) :
    materializedFactor15 p n B≤B+1000000000000*(p.length+1)*(n+10)^14 := by
  have hm := materializeFactor_polynomial15 p n
  have hp : articleFactor15 p n B+100000000*(p.length+1)*(n+10)^8+3*p.length+50≤
      B+1000000000000*(p.length+1)*(n+10)^14 := by
    simp only [articleFactor15,executeFactor15,scalarCeiling]
    ring_nf
    omega
  unfold materializedFactor15
  omega

end SmallDiameterColoring.SIM14.D2Program15
