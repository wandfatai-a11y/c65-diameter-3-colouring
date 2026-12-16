import SmallDiameterColoring.C65GainComputedSelector21
import SmallDiameterColoring.C65GainRuleSelectorCosts21

namespace SmallDiameterColoring.D3C65.Gain.Physical21
open Exec D3 Physical19 Physical20 Phase18 Parameters18 SIM14 SIM14.Propagation SIM14.Catalog20 SIM14.Family15
open SIM14.Arithmetic SIM14.Parameters Ordinary20
set_option maxRecDepth 12000
set_option maxHeartbeats 200000
attribute [local irreducible] deltaTime20 longTime20 selectRuleFee21

private theorem computed_selector_scale21 (A B P X : Nat) :
    P*(A*P^4*(B*X))=(A*B)*(P^5*X) :=by ring

theorem computed_rule_polynomial21 {n : Nat} (s : Flat19 n)
    (hl:s.domains.length≤3*n) (ht:s.tables.length≤9*n*n) :
    computedRuleFee21 s≤10^140*(computedRuleProgram21.length+1)^5*(n+20)^54 := by
  let p:=computedRuleProgram21;let m:=mu s.domains;let z:=n+20
  let Q:=(p.length+1)^5*z^54
  have hm:m≤n :=by unfold m mu;exact List.countP_le_length.trans (by simp)
  have pos:1≤z :=by dsimp only [z];omega
  have powers (a b : Nat) (h:a≤b):z^a≤z^b:=Nat.pow_le_pow_right pos h
  have ppowers (a b : Nat) (h:a≤b):(p.length+1)^a≤(p.length+1)^b:=Nat.pow_le_pow_right (by omega) h
  have ps:selectRuleProgram21.length≤p.length :=by
    dsimp only [p,computedRuleProgram21];simp only [List.length_append];omega
  have oneQ:1≤Q:=Nat.mul_le_mul (Nat.one_le_pow _ _ (by omega)) (Nat.one_le_pow _ _ pos)
  have pSmall:p.length≤Q :=by
    have one: p.length+1≤(p.length+1)^5 :=by simpa only [pow_one] using ppowers 1 5 (by decide)
    exact Nat.le_trans (by omega) (one.trans (Nat.le_mul_of_pos_right _ (Nat.one_le_pow _ _ pos)))
  have threshold:=thresholds_time_polynomial20 p m
  have parameterBase:(m+10)^18≤z^54 :=
    (Nat.pow_le_pow_left (by dsimp only [z];omega) 18).trans (powers 18 54 (by decide))
  have parameterQ:(p.length+1)*(m+10)^18≤Q :=
    Nat.mul_le_mul (by simpa only [pow_one] using ppowers 1 5 (by decide)) parameterBase
  have c13:(10:Nat)^13=10000000000000 :=by norm_num
  have c6:(10:Nat)^6=1000000 :=by norm_num
  have d:deltaTime20 p m≤10^13*Q :=by
    rw [c13]
    apply threshold.2.2.1.trans
    simpa only [Nat.mul_assoc] using Nat.mul_le_mul_left (10000000000000) parameterQ
  have e:longTime20 p m≤10^13*Q :=by
    rw [c13]
    apply threshold.2.2.2.trans
    simpa only [Nat.mul_assoc] using Nat.mul_le_mul_left (10000000000000) parameterQ
  have measured:muTime p n≤10^6*Q :=by
    rw [c6]
    apply (muTime_polynomial p n).trans
    have base:(n+5)^5≤z^54 :=
      (Nat.pow_le_pow_left (by dsimp only [z];omega) 5).trans (powers 5 54 (by decide))
    simpa only [Q,Nat.mul_assoc] using Nat.mul_le_mul_left (1000000)
      (Nat.mul_le_mul (by simpa only [pow_one] using ppowers 1 5 (by decide)) base)
  have sizes:=threshold_size_bounds20 m
  have sizeMono:(m+10)^2≤z^2:=Nat.pow_le_pow_left (by dsimp only [z];omega) 2
  have base:n+(delta18 m).size+(longThreshold18 m).size+10≤201*z^2 :=by
    dsimp only [z] at sizeMono ⊢
    nlinarith
  have selected:=rule_select_polynomial21 s (delta18 m) (longThreshold18 m) hl ht
  have selectedBase:(n+(delta18 m).size+(longThreshold18 m).size+10)^26≤201^26*z^52 :=by
    apply (Nat.pow_le_pow_left base 26).trans
    exact le_of_eq (by rw [Nat.mul_pow,←Nat.pow_mul])
  have selectedPrice:selectRuleFee21 s (delta18 m) (longThreshold18 m)≤
      10^65*(p.length+1)^4*(201^26*z^52) :=by
    apply selected.trans
    gcongr
  have composed:(p.length+1)*selectRuleFee21 s (delta18 m) (longThreshold18 m)≤10^130*Q :=by
    have coefficient:(10:Nat)^65*201^26≤10^130 :=by norm_num
    calc
      _≤(p.length+1)*(10^65*(p.length+1)^4*(201^26*z^52)):=Nat.mul_le_mul_left _ selectedPrice
      _≤(p.length+1)*(10^65*(p.length+1)^4*(201^26*z^54)):=Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (powers 52 54 (by decide))))
      _=(10^65*201^26)*Q:=computed_selector_scale21 _ _ _ _
      _≤10^130*Q:=Nat.mul_le_mul_right _ coefficient
  suffices computedRuleFee21 s≤10^140*Q by
    simpa only [Q,p,z,Nat.mul_assoc] using this
  unfold computedRuleFee21
  change muTime p n+deltaTime20 p m+longTime20 p m+
    (p.length+1)*selectRuleFee21 s (delta18 m) (longThreshold18 m)+4*p.length+100≤_
  omega

theorem computed_rule_closed_polynomial_execution21 {n : Nat} (s : Flat19 n)
    (hl:s.domains.length≤3*n) (ht:s.tables.length≤9*n*n)
    (bound:∀z∈s.tables,z.1≤3*n+3 ∧ z.2≤3*n+3) :
    BoundedRun computedRuleProgram21 [.nat n,stateVal s.domains,pairsVal s.tables] computedRuleBody21
      (ruleOptionVal21 (selectRule18 (decode19 s)))
      (10^140*(computedRuleProgram21.length+1)^5*(n+20)^54) :=by
  obtain ⟨t,ev,paid⟩:=computed_rule_execution21 s hl ht bound
  exact ⟨t,ev,paid.trans (computed_rule_polynomial21 s hl ht)⟩

end SmallDiameterColoring.D3C65.Gain.Physical21
