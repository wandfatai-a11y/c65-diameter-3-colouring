import SmallDiameterColoring.D2OrchestrationCode15
import SmallDiameterColoring.FullFamilyTop15
import SmallDiameterColoring.RulesCatalog15
import SmallDiameterColoring.ParameterUniform15

namespace SmallDiameterColoring.SIM14.D2Program15
open SAT Family15 Propagation Arithmetic Parameters
set_option maxHeartbeats 8000000
set_option maxRecDepth 2048

-- Availability of finite procedure bodies only; no assumed execution or answer.
structure BranchCode15 (p : Program) : Prop where
  full : FullFamilyCode15 p
  b2 : B2ChildCode15 p
  h18 : lookup p 18=some b1ChildrenBody
  h19 : lookup p 19=some b1TrialsBody
  h21 : lookup p 21=some degreeScanBody15
  h22 : lookup p 22=some degreeBody15
  h23 : lookup p 23=some findB1ScanBody15
  h24 : lookup p 24=some findB1Body15
  h31 : lookup p 31=some destCountScanBody15
  h32 : lookup p 32=some destCountBody15
  h36 : lookup p 36=some findB2ScanBody15
  h37 : lookup p 37=some findB2Body15
  h40 : lookup p 40=some b2ChildrenBody15
  h41 : lookup p 41=some b1StatesBody15
  h42 : lookup p 42=some b1BranchBody15
  h104 : lookup p 104=some logBody
  h105 : lookup p 105=some ellBody
  h108 : lookup p 108=some eBody
  h299 : lookup p 299=some fullFamilyBody15

def branchesFactor15 (p : Program) (n : Nat) : Nat :=
  muTime p n+4*parameterUniform15 p (n+Sampling.compositionM0+2)+
  100000000*(p.length+1)*(n+n^2+5)^8+
  1000000000000*(p.length+1)*(n+5)^12*((n+2)^3*n^2+5)^4+
  (1000000000000*(p.length+1)*(n+5)^10+4*(p.length+30)+3*p.length+100)+
  100000000000000*(p.length+1)*(n+5)^12+
  fullFamilyFactor15 p n+candidatesFactor p n (n+1)+1000*(p.length+1)

private theorem branches_pay_constant15 (u f T : Nat) (hu : u≤f) : u≤f*(T+1)^2 := by
  have hh : 1≤(T+1)^2 := Nat.one_le_pow 2 _ (by omega)
  exact hu.trans (by simpa only [Nat.mul_one] using Nat.mul_le_mul_left f hh)

private theorem branches_pay_linear15 (u f t T : Nat) (hu : u≤f*t) (ht : t≤T) :
    u≤f*(T+1)^2 := by
  exact hu.trans (Nat.mul_le_mul_left f (show t≤(T+1)^2 by nlinarith))

private theorem full_family_lengths15 {n : Nat} (g : Exec.EGraph n) (s : Exec.State n)
    (q : Nat) (hp : 0<q) : ∀vs∈(Sampling.fullFamilyC g s q hp).1,vs.length≤n+1 := by
  unfold Sampling.fullFamilyC
  exact prepared_family_seed_bound g s _ _ _ _ _ _ _ _

private theorem branches_source_execution_core15 {n : Nat} (p : Program) (code : BranchCode15 p)
    (g : Exec.EGraph n) (s : Exec.State n) (hs : s.length≤3*n) (he : g.edges.length≤n*n)
    (initial : Nat) (hi : initial≤n) (q : Nat) (hp : 0<q) (hq : q≤2*n+2)
    (hfull : BoundedRun p [edgesVal g,stateVal s,.nat q,.nat n] fullFamilyBody15
      (familyVal (Sampling.fullFamilyC g s q hp).1)
      (fullFamilyFactor15 p n*(Sampling.fullFamilyC g s q hp).2)) :
    BoundedRun p [edgesVal g,stateVal s,.nat initial,.nat q,.nat n] branchesBody15
      (statesVal (Sampling.branchesDataC g s initial q hp).1)
      (branchesFactor15 p n*((Sampling.branchesDataC g s initial q hp).2+1)^2) := by
  let c := code.full.leafCode.family
  let b := code.b2
  let m := Exec.muC s
  let d := D2.DC m.1
  let first := Exec.findB1C g s d.1
  let e := D2.EC initial m.1
  let second := Exec.findB2C g s e.1
  have hm : m.1≤n := by rw [(Exec.muC_spec s).1]; exact D2.mu_le_vertices s
  have vals := Sampling.parameter_values_bound09 n initial m.1 0 hi hm
  have hD : d.1≤n^2 := vals.2.2.1
  have hE : e.1≤(n+2)^3*n^2 := vals.2.2.2.1
  have hDs : d.1.size≤n^2 := (Nat.size_le.2 d.1.lt_two_pow_self).trans hD
  have hEs : e.1.size≤(n+2)^3*n^2 := (Nat.size_le.2 e.1.lt_two_pow_self).trans hE
  obtain ⟨tm,em,bm⟩ := mu_source_execution p c.h0 c.h14 c.h100 c.h101 s hs
  obtain ⟨tr,td,te,tc,er,ed,ee,ec,bparams⟩ := parameter_operations_uniform15 p c.h100 c.h101
    code.full.h102 code.full.h103 code.h104 code.h105 initial m.1 Sampling.compositionM0
    (n+Sampling.compositionM0+2) (by omega) (by omega) (by omega)
  obtain ⟨tf,ef,bf⟩ := findB1_source_execution15 p b.h0 b.h14 b.h20 code.h21 code.h22 code.h23
    b.h100 b.h101 g s hs he d.1
  have bf' : tf≤100000000*(p.length+1)*(n+n^2+5)^8 := by
    apply (bf.trans (findB1Time_polynomial15 p n d.1)).trans
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 8)
  let env0 := [edgesVal g,stateVal s,Value.nat initial,Value.nat q,Value.nat n]
  let env1 := Value.nat m.1::env0
  let env2 := Value.nat d.1::env1
  let env3 := vertexOptionVal15 first.1::env2
  have cm : Eval p env0 (.call 15 [.var 1,.var 4]) (.nat m.1) (tm+p.length+11) := by
    convert Eval.call (Evals.cons (Eval.var (i := 1) rfl) (Evals.cons (Eval.var (i := 4) rfl) (Evals.nil env0))) c.h15 em using 1 <;> ring
  have cd : Eval p env1 (.call 107 [.var 0]) (.nat d.1) (td+p.length+4) := by
    convert Eval.call (Evals.cons (Eval.var (i := 0) rfl) (Evals.nil env1)) code.full.h107 ed using 1 <;> ring
  have cf : Eval p env2 (.call 24 [.var 2,.var 3,.var 0,.var 6]) (vertexOptionVal15 first.1) (tf+p.length+21) := by
    convert Eval.call (Evals.cons (Eval.var (i := 2) rfl) (Evals.cons (Eval.var (i := 3) rfl)
      (Evals.cons (Eval.var (i := 0) rfl) (Evals.cons (Eval.var (i := 6) rfl) (Evals.nil env2))))) code.h24 ef using 1 <;> ring
  cases hf : first.1 with
  | some v =>
    have hf' : (Exec.findB1C g s (D2.DC (Exec.muC s).1).1).1=some v := hf
    obtain ⟨tb,eb,bb⟩ := b1Branch_source_execution15 p b.h0 b.h1 b.h2 b.h3 b.h4 b.h5 b.h7 b.h8 b.h9 b.h10 b.h11 b.h12
      b.h16 b.h17 code.h18 code.h19 code.h41 b.h100 b.h101 g s hs he v
    have ev : Eval p env3 (.var 0) (.pair (.nat v.val) .nil) 1 := by
      simpa only [env3,hf,vertexOptionVal15,Option.map_some,natOptionVal15] using (Eval.var (p := p) (env := env3) (i := 0) rfl)
    have cb : Eval p env3 (.call 42 [.var 3,.var 4,.fst (.var 0),.var 7])
        (statesVal ((Exec.b1ChildrenC g s v).1.map Prod.snd)) (tb+p.length+25) := by
      convert Eval.call (Evals.cons (Eval.var (i := 3) rfl) (Evals.cons (Eval.var (i := 4) rfl)
        (Evals.cons (Eval.fst ev) (Evals.cons (Eval.var (i := 7) rfl) (Evals.nil env3))))) code.h42 eb using 1 <;> ring
    have hall := Eval.letE cm (Eval.letE cd (Eval.letE cf (Eval.ite_zero (yes :=
      .letE (.call 108 [.var 5,.var 2]) (.letE (.call 37 [.var 4,.var 5,.var 0,.var 8])
      (.ite (.isnil (.var 0)) (.letE (.call 299 [.var 5,.var 6,.var 8,.var 9])
      (.call 262 [.var 6,.var 7,.var 0,.var 10])) (.call 40 [.var 5,.var 6,.fst (.var 0),.var 9]))))
      (Eval.isnil_pair ev) cb)))
    have src : Sampling.branchesDataC g s initial q hp=
        ((Exec.b1ChildrenC g s v).1.map Prod.snd,
         m.2+d.2+first.2+(Exec.b1ChildrenC g s v).2+
          (Costed.mapM (fun pair => Costed.ret pair.2) (Exec.b1ChildrenC g s v).1).2+4) := by
      simp only [Sampling.branchesDataC,hf',Costed.mapM_value]
      rfl
    rw [src]
    refine ⟨tm+td+tf+tb+4*p.length+67,?_,?_⟩
    · convert hall using 1 <;> (try simp only [branchesBody15]) <;> ring
    · let T := m.2+d.2+first.2+(Exec.b1ChildrenC g s v).2+
          (Costed.mapM (fun pair => Costed.ret pair.2) (Exec.b1ChildrenC g s v).1).2+4
      have hM := branches_pay_constant15 tm (muTime p n) T bm
      have hP := branches_pay_constant15 td (4*parameterUniform15 p (n+Sampling.compositionM0+2)) T (by omega)
      have hF := branches_pay_constant15 tf _ T bf'
      have hB := branches_pay_constant15 tb _ T bb
      have hDirect := branches_pay_constant15 (4*p.length+67) (1000*(p.length+1)) T (by omega)
      change tm+td+tf+tb+4*p.length+67≤branchesFactor15 p n*(T+1)^2
      have combined := Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add hM hP) hF) hB) hDirect
      rw [←Nat.add_mul,←Nat.add_mul,←Nat.add_mul,←Nat.add_mul] at combined
      have hsum : muTime p n+4*parameterUniform15 p (n+Sampling.compositionM0+2)+
          100000000*(p.length+1)*(n+n^2+5)^8+
          (1000000000000*(p.length+1)*(n+5)^10+4*(p.length+30)+3*p.length+100)+
          1000*(p.length+1)≤branchesFactor15 p n := by unfold branchesFactor15; omega
      have hcombined := combined.trans (Nat.mul_le_mul_right ((T+1)^2) hsum)
      convert hcombined using 1 <;> ring
  | none =>
    have hf' : (Exec.findB1C g s (D2.DC (Exec.muC s).1).1).1=none := hf
    obtain ⟨ts,es,bs⟩ := findB2_source_execution15 p b.h0 b.h14 b.h20 b.h25 b.h26 b.h27 b.h28 b.h29
      code.h31 code.h32 code.h36 b.h100 b.h101 g s hs he e.1
    have bs' : ts≤1000000000000*(p.length+1)*(n+5)^12*((n+2)^3*n^2+5)^4 := by
      apply (bs.trans (findB2Time_polynomial15 p n e.1)).trans
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 4)
    let env4 := Value.nat e.1::env3
    let env5 := vertexOptionVal15 second.1::env4
    have ev : Eval p env3 (.var 0) .nil 1 := by
      simpa only [env3,hf,vertexOptionVal15,Option.map_none,natOptionVal15] using (Eval.var (p := p) (env := env3) (i := 0) rfl)
    have ce : Eval p env3 (.call 108 [.var 5,.var 2]) (.nat e.1) (te+p.length+13) := by
      convert Eval.call (Evals.cons (Eval.var (i := 5) rfl) (Evals.cons (Eval.var (i := 2) rfl) (Evals.nil env3))) code.h108 ee using 1 <;> ring
    have cs : Eval p env4 (.call 37 [.var 4,.var 5,.var 0,.var 8]) (vertexOptionVal15 second.1) (ts+p.length+27) := by
      convert Eval.call (Evals.cons (Eval.var (i := 4) rfl) (Evals.cons (Eval.var (i := 5) rfl)
        (Evals.cons (Eval.var (i := 0) rfl) (Evals.cons (Eval.var (i := 8) rfl) (Evals.nil env4))))) code.h37 es using 1 <;> ring
    cases hz : second.1 with
    | some v =>
      have hz' : (Exec.findB2C g s (D2.EC initial (Exec.muC s).1).1).1=some v := hz
      obtain ⟨tb,eb,bb⟩ := b2Children_counter_overhead15 p b g s hs he v
      have ev2 : Eval p env5 (.var 0) (.pair (.nat v.val) .nil) 1 := by
        simpa only [env5,hz,vertexOptionVal15,Option.map_some,natOptionVal15] using (Eval.var (p := p) (env := env5) (i := 0) rfl)
      have cb : Eval p env5 (.call 40 [.var 5,.var 6,.fst (.var 0),.var 9])
          (statesVal (Exec.b2ChildrenC g s v).1) (tb+p.length+31) := by
        convert Eval.call (Evals.cons (Eval.var (i := 5) rfl) (Evals.cons (Eval.var (i := 6) rfl)
          (Evals.cons (Eval.fst ev2) (Evals.cons (Eval.var (i := 9) rfl) (Evals.nil env5))))) code.h40 eb using 1 <;> ring
      have hall := Eval.letE cm (Eval.letE cd (Eval.letE cf (Eval.ite_pos (no := .call 42 [.var 3,.var 4,.fst (.var 0),.var 7])
        (by decide : (1:Nat)≠0) (Eval.isnil_nil ev) (Eval.letE ce (Eval.letE cs
        (Eval.ite_zero (yes := .letE (.call 299 [.var 5,.var 6,.var 8,.var 9]) (.call 262 [.var 6,.var 7,.var 0,.var 10]))
        (Eval.isnil_pair ev2) cb))))))
      have src : Sampling.branchesDataC g s initial q hp=
          ((Exec.b2ChildrenC g s v).1,m.2+d.2+first.2+e.2+second.2+(Exec.b2ChildrenC g s v).2+5) := by
        simp only [Sampling.branchesDataC,hf',hz']
        rfl
      rw [src]
      refine ⟨tm+td+tf+te+ts+tb+6*p.length+119,?_,?_⟩
      · convert hall using 1 <;> (try simp only [branchesBody15,Nat.size_one]) <;> ring
      · let T := m.2+d.2+first.2+e.2+second.2+(Exec.b2ChildrenC g s v).2+5
        have hM := branches_pay_constant15 tm (muTime p n) T bm
        have hP := branches_pay_constant15 (td+te) (4*parameterUniform15 p (n+Sampling.compositionM0+2)) T (by omega)
        have hF := branches_pay_constant15 tf _ T bf'
        have hS := branches_pay_constant15 ts _ T bs'
        have hB := branches_pay_linear15 tb _ _ T bb (by dsimp [T]; omega)
        have hDirect := branches_pay_constant15 (6*p.length+119) (1000*(p.length+1)) T (by omega)
        change tm+td+tf+te+ts+tb+6*p.length+119≤branchesFactor15 p n*(T+1)^2
        have combined := Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add hM hP) hF) hS) hB) hDirect
        rw [←Nat.add_mul,←Nat.add_mul,←Nat.add_mul,←Nat.add_mul,←Nat.add_mul] at combined
        have hsum : muTime p n+4*parameterUniform15 p (n+Sampling.compositionM0+2)+
            100000000*(p.length+1)*(n+n^2+5)^8+
            1000000000000*(p.length+1)*(n+5)^12*((n+2)^3*n^2+5)^4+
            100000000000000*(p.length+1)*(n+5)^12+1000*(p.length+1)≤branchesFactor15 p n := by
          unfold branchesFactor15; omega
        have hcombined := combined.trans (Nat.mul_le_mul_right ((T+1)^2) hsum)
        convert hcombined using 1 <;> ring
    | none =>
      have hz' : (Exec.findB2C g s (D2.EC initial (Exec.muC s).1).1).1=none := hz
      let family := Sampling.fullFamilyC g s q hp
      let children := Sampling.candidatesDataC g s family.1
      obtain ⟨ta,ea,ba⟩ := hfull
      obtain ⟨tk,ek,bk⟩ := candidates_body_execution p c g s family.1 (n+1) (full_family_lengths15 g s q hp) hs he
      let env6 := familyVal family.1::env5
      have ev2 : Eval p env5 (.var 0) .nil 1 := by
        simpa only [env5,hz,vertexOptionVal15,Option.map_none,natOptionVal15] using (Eval.var (p := p) (env := env5) (i := 0) rfl)
      have ca : Eval p env5 (.call 299 [.var 5,.var 6,.var 8,.var 9]) (familyVal family.1) (ta+p.length+38) := by
        convert Eval.call (Evals.cons (Eval.var (i := 5) rfl) (Evals.cons (Eval.var (i := 6) rfl)
          (Evals.cons (Eval.var (i := 8) rfl) (Evals.cons (Eval.var (i := 9) rfl) (Evals.nil env5))))) code.h299 ea using 1 <;> ring
      have ck : Eval p env6 (.call 262 [.var 6,.var 7,.var 0,.var 10]) (statesVal children.1) (tk+p.length+33) := by
        convert Eval.call (Evals.cons (Eval.var (i := 6) rfl) (Evals.cons (Eval.var (i := 7) rfl)
          (Evals.cons (Eval.var (i := 0) rfl) (Evals.cons (Eval.var (i := 10) rfl) (Evals.nil env6))))) c.h262 ek using 1 <;> ring
      have hall := Eval.letE cm (Eval.letE cd (Eval.letE cf (Eval.ite_pos (no := .call 42 [.var 3,.var 4,.fst (.var 0),.var 7])
        (by decide : (1:Nat)≠0) (Eval.isnil_nil ev) (Eval.letE ce (Eval.letE cs
        (Eval.ite_pos (no := .call 40 [.var 5,.var 6,.fst (.var 0),.var 9])
        (by decide : (1:Nat)≠0) (Eval.isnil_nil ev2) (Eval.letE ca ck)))))))
      have src : Sampling.branchesDataC g s initial q hp=
          (children.1,m.2+d.2+first.2+e.2+second.2+family.2+children.2+6) := by
        simp only [Sampling.branchesDataC,hf',hz']
        rfl
      rw [src]
      refine ⟨tm+td+tf+te+ts+ta+tk+7*p.length+161,?_,?_⟩
      · convert hall using 1 <;> (try simp only [branchesBody15,Nat.size_one]) <;> ring
      · let T := m.2+d.2+first.2+e.2+second.2+family.2+children.2+6
        have hM := branches_pay_constant15 tm (muTime p n) T bm
        have hP := branches_pay_constant15 (td+te) (4*parameterUniform15 p (n+Sampling.compositionM0+2)) T (by omega)
        have hF := branches_pay_constant15 tf _ T bf'
        have hS := branches_pay_constant15 ts _ T bs'
        have hA := branches_pay_linear15 ta _ _ T ba (by dsimp [T,family]; omega)
        have hK := branches_pay_linear15 tk _ _ T bk (by dsimp [T,children]; omega)
        have hDirect := branches_pay_constant15 (7*p.length+161) (1000*(p.length+1)) T (by omega)
        change tm+td+tf+te+ts+ta+tk+7*p.length+161≤branchesFactor15 p n*(T+1)^2
        have combined := Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add hM hP) hF) hS) hA) hK) hDirect
        rw [←Nat.add_mul,←Nat.add_mul,←Nat.add_mul,←Nat.add_mul,←Nat.add_mul,←Nat.add_mul] at combined
        have hsum : muTime p n+4*parameterUniform15 p (n+Sampling.compositionM0+2)+
            100000000*(p.length+1)*(n+n^2+5)^8+
            1000000000000*(p.length+1)*(n+5)^12*((n+2)^3*n^2+5)^4+
            fullFamilyFactor15 p n+candidatesFactor p n (n+1)+1000*(p.length+1)≤branchesFactor15 p n := by
          unfold branchesFactor15; omega
        have hcombined := combined.trans (Nat.mul_le_mul_right ((T+1)^2) hsum)
        convert hcombined using 1 <;> ring

-- Closed composition: the helper's full-family execution is supplied by the
-- actual reified procedure299, so no operational hypothesis remains here.
theorem branches_source_execution15 {n : Nat} (p : Program) (code : BranchCode15 p)
    (g : Exec.EGraph n) (s : Exec.State n) (hs : s.length≤3*n) (he : g.edges.length≤n*n)
    (initial : Nat) (hi : initial≤n) (q : Nat) (hp : 0<q) (hq : q≤2*n+2) :
    BoundedRun p [edgesVal g,stateVal s,.nat initial,.nat q,.nat n] branchesBody15
      (statesVal (Sampling.branchesDataC g s initial q hp).1)
      (branchesFactor15 p n*((Sampling.branchesDataC g s initial q hp).2+1)^2) :=
  branches_source_execution_core15 p code g s hs he initial hi q hp hq
    (full_family_source_execution15 p code.full g s hs he q hp hq)

end SmallDiameterColoring.SIM14.D2Program15
