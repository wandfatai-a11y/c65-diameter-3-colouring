import SmallDiameterColoring.C65GainPreliminaryDispatcher21
import SmallDiameterColoring.C65GainComputedSelectorCosts21

namespace SmallDiameterColoring.D3C65.Gain.Physical21
open Exec D3 Physical19 Physical20 Phase18 Control21 SIM14 SIM14.Propagation SIM14.Catalog20 SIM14.Family15
set_option maxRecDepth 12000
set_option maxHeartbeats 100000
attribute [local irreducible] computedRuleFee21

private theorem dispatcher_scale21 (A P X : Nat) : P*(A*(P^5*X))=A*(P^6*X) :=by ring
private theorem dispatcher_distribute21 (A B C P L X Y Z : Nat) :
  P*(A*X+B*Y+C*L*Z)=A*(P*X)+B*(P*Y)+C*(P*L*Z) :=by ring

def preliminaryUniformFee21 (n : Nat) : Nat :=
  10^160*(preliminaryDispatcherProgram21.length+b4Program21.length+computedRuleProgram21.length+10)^8*(n+20)^56

theorem preliminary_dispatcher_polynomial21 {n : Nat} (s : Flat19 n)
    (canonical:CanonicalFlat21 s) : preliminaryDispatcherFee21 s≤preliminaryUniformFee21 n := by
  let p:=preliminaryDispatcherProgram21.length+b4Program21.length+computedRuleProgram21.length+10
  let z:=n+20
  let Q:=p^8*z^56
  have ppos:1≤p:=by dsimp only [p];omega
  have zpos:1≤z:=by dsimp only [z];omega
  have pp (a b : Nat) (h:a≤b):p^a≤p^b:=Nat.pow_le_pow_right ppos h
  have zz (a b : Nat) (h:a≤b):z^a≤z^b:=Nat.pow_le_pow_right zpos h
  have one:1≤Q:=Nat.mul_le_mul (Nat.one_le_pow _ _ ppos) (Nat.one_le_pow _ _ zpos)
  have plen:preliminaryDispatcherProgram21.length+1≤p:=by dsimp only [p];omega
  have blen:b4Program21.length+1≤p:=by dsimp only [p];omega
  have clen:computedRuleProgram21.length+1≤p:=by dsimp only [p];omega
  have pQ:p≤Q:=by
    have h:p≤p^8:=by simpa only [pow_one] using pp 1 8 (by decide)
    exact h.trans (Nat.le_mul_of_pos_right _ (Nat.one_le_pow _ _ zpos))
  have base (k : Nat) (h:k≤56):(n+10)^k≤z^56:=
    (Nat.pow_le_pow_left (by dsimp only [z];omega) k).trans (zz k 56 h)
  have b1:(n+10)^16≤Q:= (base 16 (by decide)).trans (Nat.le_mul_of_pos_left _ (Nat.one_le_pow _ _ ppos))
  have path:(n+10)^22≤Q:= (base 22 (by decide)).trans (Nat.le_mul_of_pos_left _ (Nat.one_le_pow _ _ ppos))
  have b4:(b4Program21.length+1)*(n+10)^36≤Q:=by
    exact Nat.mul_le_mul (blen.trans (by simpa only [pow_one] using pp 1 8 (by decide))) (base 36 (by decide))
  have select:=computed_rule_polynomial21 s canonical.1 canonical.2.1
  have power:(computedRuleProgram21.length+1)^5≤p^5:=Nat.pow_le_pow_left clen 5
  have cost:(preliminaryDispatcherProgram21.length+1)*computedRuleFee21 s≤10^140*Q:=by
    have h:computedRuleFee21 s≤10^140*(p^5*z^54):=by
      apply select.trans
      simpa only [z,Nat.mul_assoc] using Nat.mul_le_mul_left (10^140) (Nat.mul_le_mul_right ((n+20)^54) power)
    calc
      _≤p*(10^140*(p^5*z^54)):=Nat.mul_le_mul plen h
      _=10^140*(p^6*z^54):=dispatcher_scale21 _ _ _
      _≤10^140*Q:=Nat.mul_le_mul_left _ (Nat.mul_le_mul (pp 6 8 (by decide)) (zz 54 56 (by decide)))
  have branchScale:(preliminaryDispatcherProgram21.length+1)*preliminaryBranchBudget21 n≤10^110*Q:=by
    have b1':(n+10)^16≤z^56:=base 16 (by decide)
    have path':(n+10)^22≤z^56:=base 22 (by decide)
    have b4':(n+10)^36≤z^56:=base 36 (by decide)
    have q1:(preliminaryDispatcherProgram21.length+1)*(n+10)^16≤Q:=Nat.mul_le_mul (plen.trans (by simpa only [pow_one] using pp 1 8 (by decide))) b1'
    have q2:(preliminaryDispatcherProgram21.length+1)*(n+10)^22≤Q:=Nat.mul_le_mul (plen.trans (by simpa only [pow_one] using pp 1 8 (by decide))) path'
    have q3:(preliminaryDispatcherProgram21.length+1)*(b4Program21.length+1)*(n+10)^36≤Q:=by
      have h:(preliminaryDispatcherProgram21.length+1)*(b4Program21.length+1)≤p^2:=by simpa only [pow_two] using Nat.mul_le_mul plen blen
      exact Nat.mul_le_mul (h.trans (pp 2 8 (by decide))) b4'
    have a:=Nat.mul_le_mul_left (10^40) q1
    have b:=Nat.mul_le_mul_left (10^50) q2
    have c:=Nat.mul_le_mul_left (10^90) q3
    unfold preliminaryBranchBudget21
    calc
      _=10^40*((preliminaryDispatcherProgram21.length+1)*(n+10)^16)+10^50*((preliminaryDispatcherProgram21.length+1)*(n+10)^22)+10^90*((preliminaryDispatcherProgram21.length+1)*(b4Program21.length+1)*(n+10)^36):=dispatcher_distribute21 _ _ _ _ _ _ _ _
      _≤10^110*Q:=by omega
  suffices preliminaryDispatcherFee21 s≤10^160*Q by simpa only [preliminaryUniformFee21,Q,p,z,Nat.mul_assoc] using this
  unfold preliminaryDispatcherFee21 preliminaryChosenBudget21
  have length:preliminaryDispatcherProgram21.length≤Q:=by omega
  omega

theorem preliminary_dispatcher_uniform_execution21 {n : Nat} (s : Flat19 n) (canonical:CanonicalFlat21 s) :
    ∃out,BoundedRun preliminaryDispatcherProgram21 [.nat n,stateVal s.domains,pairsVal s.tables]
      preliminaryDispatcherBody21 (preliminaryOptionVal21 out) (preliminaryUniformFee21 n) ∧ PreliminaryDispatchRep21 s out :=by
  obtain ⟨out,⟨t,ev,paid⟩,rep⟩:=preliminary_dispatcher_execution21 s canonical
  exact ⟨out,⟨t,ev,paid.trans (preliminary_dispatcher_polynomial21 s canonical)⟩,rep⟩
end SmallDiameterColoring.D3C65.Gain.Physical21
