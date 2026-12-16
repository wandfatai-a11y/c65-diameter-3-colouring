import SmallDiameterColoring.FullFamilyInterface15
import SmallDiameterColoring.PreparedFamilyBounds15

set_option maxHeartbeats 8000000

namespace SmallDiameterColoring.SIM14.Family15
open Arithmetic Parameters Propagation

def fullFamilyActualFactor15 (P : Program) (n q D R left right : Nat) : Nat :=
  SAT.ternaryVerticesFactor15 P n+1000000*(P.length+1)*(n+5)^5+
    (cubeBudget P n+P.length+4)+
    (cubeBudget P (n^2)+(2+2*(1+scalarCeiling ((n+1)^2)))+P.length+3)+
    doubleSeedsFactor P q+preparedFamilyFactor P n D R q left right+
    1000+100*P.length+10*scalarCeiling (samplingArithmeticCap15 n (2*n+2))

def fullFamilySourceFactor15 {n : Nat} (P : Program) (s : Exec.State n) (q : Nat) : Nat :=
  let m := (Exec.muC s).1
  let d := (D2.DC m).1
  let r := (D2.RC m).1
  fullFamilyActualFactor15 P n q d r
    (Sampling.ceilDiv (q*4096*r) m) (Sampling.ceilDiv (q*4096*d) m)

private theorem pay_six15 (F t1 t2 t3 t4 t5 t6 a1 a2 a3 a4 a5 a6 extra : Nat)
    (h1 : t1≤F*a1) (h2 : t2≤F*a2) (h3 : t3≤F*a3) (h4 : t4≤F*a4)
    (h5 : t5≤F*a5) (h6 : t6≤F*a6) (he : extra≤F) :
    t1+t2+t3+t4+t5+t6+extra≤F*(a1+a2+a3+a4+a5+a6+15) := by
  simp only [Nat.mul_add]
  omega

theorem full_family_actual_execution15 {n : Nat} (P : Program) (code : FullFamilyCode15 P)
    (g : Exec.EGraph n) (s : Exec.State n) (hs : s.length≤3*n) (he : g.edges.length≤n*n)
    (q : Nat) (hp : 0<q) (hq : q≤2*n+2) :
    BoundedRun P [edgesVal g,stateVal s,.nat q,.nat n] fullFamilyBody15
      (familyVal (Sampling.fullFamilyC g s q hp).1)
      (fullFamilySourceFactor15 P s q*(Sampling.fullFamilyC g s q hp).2) := by
  let labels := Sampling.familyTernaryVerticesC s
  let measure := Exec.muC s
  let degree := D2.DC measure.1
  let root := D2.RC measure.1
  let pairs := Sampling.doubleSeedsC q
  let left := Sampling.ceilDiv (q*4096*root.1) measure.1
  let right := Sampling.ceilDiv (q*4096*degree.1) measure.1
  let result := Sampling.fullFamilyPreparedC g s labels.1 degree.1 root.1 q hp pairs.1 left right
  let F := fullFamilyActualFactor15 P n q degree.1 root.1 left right
  have hsource : Sampling.fullFamilyC g s q hp=
      (result.1,labels.2+measure.2+degree.2+root.2+pairs.2+result.2+15) := rfl
  have hm : measure.1≤n := by
    dsimp only [measure]
    rw [(Exec.muC_spec _).1]
    exact D2.mu_le_vertices s
  have vals := Sampling.parameter_values_bound09 n 0 measure.1 0 (by omega) hm
  have hD : degree.1≤n^2 := vals.2.2.1
  have hR : root.1≤n := vals.2.1
  have hn2 : n≤n^2 := Nat.le_pow (by decide)
  obtain ⟨tl,el,bl⟩ := SAT.ternaryVertices_execution15 P code.leafCode s hs
  change Eval P [stateVal s,.nat n] SAT.ternaryVerticesBody15 (vertexListVal labels.1) tl at el
  change tl≤SAT.ternaryVerticesFactor15 P n*labels.2 at bl
  obtain ⟨tm,em,bm⟩ := mu_source_counter_overhead P code.leafCode.family.h0 code.leafCode.family.h14
    code.h100 code.h101 s hs
  obtain ⟨td,ed,bd⟩ := d_body_execution P code.h100 code.h101 code.h102 code.h103 measure.1
  obtain ⟨tr,er,br⟩ := r_body_execution P code.h100 code.h101 code.h102 code.h103 measure.1
  obtain ⟨tp,ep,bp⟩ := double_seeds_body_execution P code.h100 code.h101 code.h281 code.h282 code.h283 code.h284 code.h285 q
  have hlabels : labels.1.length≤n := SAT.ternaryVertices_length15 s
  obtain ⟨tz,ez,bz⟩ := prepared_family_body_execution P code.toPreparedFamilyCode g s labels.1 degree.1 root.1 q hp
    pairs.1 left right hs he hlabels
  let env0 := [edgesVal g,stateVal s,Value.nat q,.nat n]
  let env1 := vertexListVal labels.1::env0
  let env2 := Value.nat measure.1::env1
  let env3 := Value.nat degree.1::env2
  let env4 := Value.nat root.1::env3
  let env5 := listVal (pairs.1.map doubleSeedVal)::env4
  let env6 := Value.nat left::env5
  let env7 := Value.nat right::env6
  have argsL : Evals P env0 [.var 1,.var 3] [stateVal s,.nat n] 9 :=
    Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl) (Evals.nil _))
  have callL := Eval.call argsL code.leafCode.ternaryVertices el
  have argsM : Evals P env1 [.var 2,.var 4] [stateVal s,.nat n] 11 :=
    Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl) (Evals.nil _))
  have callM := Eval.call argsM code.leafCode.family.h15 em
  have argsD : Evals P env2 [.var 0] [.nat measure.1] 3 := Evals.cons (Eval.var rfl) (Evals.nil _)
  have callD := Eval.call argsD code.h107 ed
  have argsR : Evals P env3 [.var 1] [.nat measure.1] 4 := Evals.cons (Eval.var rfl) (Evals.nil _)
  have callR := Eval.call argsR code.h106 er
  have argsP : Evals P env4 [.var 6] [.nat q] 9 := Evals.cons (Eval.var rfl) (Evals.nil _)
  have callP := Eval.call argsP code.h286 ep
  have runLeft := ceil_vars_execution15 P env5 7 1 3 q root.1 measure.1 rfl rfl rfl
  have runRight := ceil_vars_execution15 P env6 8 3 4 q degree.1 measure.1 rfl rfl rfl
  have argsZ : Evals P env7 [.var 7,.var 8,.var 6,.var 4,.var 3,.var 9,.var 2,.var 1,.var 0,.var 10]
      [edgesVal g,stateVal s,vertexListVal labels.1,.nat degree.1,.nat root.1,.nat q,
        listVal (pairs.1.map doubleSeedVal),.nat left,.nat right,.nat n] 71 :=
    Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl)
      (Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl)
        (Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl)
          (Evals.cons (Eval.var rfl) (Evals.nil _))))))))))
  have callZ := Eval.call argsZ code.h297 ez
  have complete := Eval.letE callL (Eval.letE callM (Eval.letE callD (Eval.letE callR
    (Eval.letE callP (Eval.letE runLeft (Eval.letE runRight callZ))))))
  refine ⟨tl+tm+td+tr+tp+tz+6*P.length+193+cutScalar15 q root.1 measure.1+cutScalar15 q degree.1 measure.1,?_,?_⟩
  · rw [hsource]
    convert complete using 1 <;>
      (try simp only [fullFamilyBody15,env0,env1,env2,env3,env4,env5,env6,env7,labels,measure,degree,root,pairs,left,right,result]) <;> ring
  · have bDcube := cubeBudget_mono P (measure.1^2) (n^2) (Nat.pow_le_pow_left hm 2)
    have bRcube := cubeBudget_mono P measure.1 n hm
    have bPow := powTime_bound 0 measure.1 (n+1) 2 (by omega) (by omega)
    have tdPure : td≤cubeBudget P (n^2)+(2+2*(1+scalarCeiling ((n+1)^2)))+P.length+3 := by
      simp only [Nat.zero_add] at bPow
      omega
    have trPure : tr≤cubeBudget P n+P.length+4 := by omega
    have dpos : 1≤degree.2 := by dsimp only [degree,D2.DC]; omega
    have rpos : 1≤root.2 := by dsimp only [root,D2.RC,D2.cubeCeilC]; omega
    have FL : SAT.ternaryVerticesFactor15 P n≤F := by dsimp only [F]; unfold fullFamilyActualFactor15; omega
    have FM : 1000000*(P.length+1)*(n+5)^5≤F := by dsimp only [F]; unfold fullFamilyActualFactor15; omega
    have FD : cubeBudget P (n^2)+(2+2*(1+scalarCeiling ((n+1)^2)))+P.length+3≤F := by dsimp only [F]; unfold fullFamilyActualFactor15; omega
    have FR : cubeBudget P n+P.length+4≤F := by dsimp only [F]; unfold fullFamilyActualFactor15; omega
    have FP : doubleSeedsFactor P q≤F := by dsimp only [F]; unfold fullFamilyActualFactor15; omega
    have FZ : preparedFamilyFactor P n degree.1 root.1 q left right≤F := by dsimp only [F]; unfold fullFamilyActualFactor15; omega
    have bL' := bl.trans (Nat.mul_le_mul_right labels.2 FL)
    have bM' := bm.trans (Nat.mul_le_mul_right measure.2 FM)
    have bD' := tdPure.trans ((Nat.le_mul_of_pos_right _ dpos).trans (Nat.mul_le_mul_right degree.2 FD))
    have bR' := trPure.trans ((Nat.le_mul_of_pos_right _ rpos).trans (Nat.mul_le_mul_right root.2 FR))
    have bP' := bp.trans (Nat.mul_le_mul_right pairs.2 FP)
    have bZ' := bz.trans (Nat.mul_le_mul_right result.2 FZ)
    have cap := samplingArithmeticCap_mono15 n q (2*n+2) hq
    have mono := scalarCeiling_mono (samplingArithmeticCap15 n q) (samplingArithmeticCap15 n (2*n+2)) cap
    have cl := cutScalar_bound15 n q root.1 measure.1 (hR.trans hn2) hm
    have cr := cutScalar_bound15 n q degree.1 measure.1 hD hm
    have cl' : cutScalar15 q root.1 measure.1≤5*scalarCeiling (samplingArithmeticCap15 n (2*n+2)) := by omega
    have cr' : cutScalar15 q degree.1 measure.1≤5*scalarCeiling (samplingArithmeticCap15 n (2*n+2)) := by omega
    have overhead : 6*P.length+193+cutScalar15 q root.1 measure.1+cutScalar15 q degree.1 measure.1≤F := by
      dsimp only [F]
      unfold fullFamilyActualFactor15
      omega
    rw [hsource]
    change _≤F*(labels.2+measure.2+degree.2+root.2+pairs.2+result.2+15)
    have pay := pay_six15 F tl tm td tr tp tz labels.2 measure.2 degree.2 root.2 pairs.2 result.2
      (6*P.length+193+cutScalar15 q root.1 measure.1+cutScalar15 q degree.1 measure.1)
      bL' bM' bD' bR' bP' bZ' overhead
    simpa only [Nat.add_assoc] using pay

theorem fullFamilySourceFactor_uniform15 {n : Nat} (P : Program) (s : Exec.State n)
    (q : Nat) (hq : q≤2*n+2) : fullFamilySourceFactor15 P s q≤fullFamilyFactor15 P n := by
  let m := (Exec.muC s).1
  let d := (D2.DC m).1
  let r := (D2.RC m).1
  let left := Sampling.ceilDiv (q*4096*r) m
  let right := Sampling.ceilDiv (q*4096*d) m
  let cap := samplingArithmeticCap15 n (2*n+2)
  have hm : m≤n := by dsimp only [m]; rw [(Exec.muC_spec _).1]; exact D2.mu_le_vertices s
  have vals := Sampling.parameter_values_bound09 n 0 m 0 (by omega) hm
  have hd : d≤n^2 := vals.2.2.1
  have hr : r≤n := vals.2.1
  have hcap := samplingArithmeticCap_mono15 n q (2*n+2) hq
  have hn2 : n≤n^2 := Nat.le_pow (by decide)
  have hleft : left≤cap := (cutoff_value_bound15 n q r m (hr.trans hn2) hm).trans hcap
  have hright : right≤cap := (cutoff_value_bound15 n q d m hd hm).trans hcap
  have hp := preparedFamilyFactor_caps P n d r q (2*n+2) left right cap
    (by simpa only [pow_two] using hd) hr hq hleft hright
  have hp' : preparedFamilyFactor P n d r q left right≤preparedFamilyFactor P n (n^2) n (2*n+2) cap cap := by
    simpa only [pow_two] using hp
  clear hp
  dsimp only [cap] at hp'
  have hs := doubleSeedsFactor_mono15 P q (2*n+2) hq
  change fullFamilyActualFactor15 P n q d r left right≤fullFamilyFactor15 P n
  unfold fullFamilyActualFactor15 fullFamilyFactor15
  omega

theorem full_family_source_execution15 {n : Nat} (P : Program) (code : FullFamilyCode15 P)
    (g : Exec.EGraph n) (s : Exec.State n) (hs : s.length≤3*n) (he : g.edges.length≤n*n)
    (q : Nat) (hp : 0<q) (hq : q≤2*n+2) :
    BoundedRun P [edgesVal g,stateVal s,.nat q,.nat n] fullFamilyBody15
      (familyVal (Sampling.fullFamilyC g s q hp).1)
      (fullFamilyFactor15 P n*(Sampling.fullFamilyC g s q hp).2) := by
  obtain ⟨t,et,ht⟩ := full_family_actual_execution15 P code g s hs he q hp hq
  exact ⟨t,et,ht.trans (Nat.mul_le_mul_right _ (fullFamilySourceFactor_uniform15 P s q hq))⟩

theorem fullFamilyFactor_polynomial15 (P : Program) (n : Nat) :
    fullFamilyFactor15 P n≤10^35*(P.length+1)*(n+10)^40 := by
  have ternary : SAT.ternaryVerticesFactor15 P n≤1000000000000*(P.length+1)*(n+10)^14 := by
    apply le_trans (show SAT.ternaryVerticesFactor15 P n≤SAT.leafFactor15 P n by unfold SAT.leafFactor15; omega)
    exact SAT.leafFactor_polynomial15 P n
  have cbR := cubeBudget_polynomial P n
  have cbD := cubeBudget_polynomial P (n^2)
  have seed := doubleSeedsFactor_polynomial P (2*n+2)
  have prep := preparedFamilyFactor_uniform P n (n^2) n (2*n+2)
    (samplingArithmeticCap15 n (2*n+2)) (samplingArithmeticCap15 n (2*n+2))
    (by simp [pow_two]) (by rfl) (by rfl) (by rfl) (by rfl)
  change preparedFamilyFactor P n (n^2) n (2*n+2)
    (samplingArithmeticCap15 n (2*n+2)) (samplingArithmeticCap15 n (2*n+2))≤_ at prep
  have prep' : preparedFamilyFactor P n (n^2) n (2*n+2)
      (samplingArithmeticCap15 n (2*n+2)) (samplingArithmeticCap15 n (2*n+2)) ≤
      10^30*(P.length+1)*(n+5)^32 := by norm_num at ⊢; exact prep
  have raw : fullFamilyFactor15 P n≤
      1000000000000*(P.length+1)*(n+10)^14+1000000*(P.length+1)*(n+5)^5+
      (100000*(P.length+1)*(n+5)^12+P.length+4)+
      (100000*(P.length+1)*(n^2+5)^12+(2+2*(1+scalarCeiling ((n+1)^2)))+P.length+3)+
      1000000*(P.length+1)*(2*n+2+5)^5+10^30*(P.length+1)*(n+5)^32+
      1000+100*P.length+10*scalarCeiling (samplingArithmeticCap15 n (2*n+2)) := by
    unfold fullFamilyFactor15
    gcongr
  apply raw.trans
  unfold scalarCeiling samplingArithmeticCap15
  ring_nf
  omega

end SmallDiameterColoring.SIM14.Family15
