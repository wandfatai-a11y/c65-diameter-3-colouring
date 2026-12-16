import SmallDiameterColoring.C65GainRuleSelector21
import SmallDiameterColoring.C65GainClassFinderCosts21

namespace SmallDiameterColoring.D3C65.Gain.Physical21
open Exec D3 Physical19 Physical20 Phase18 SIM14 SIM14.Propagation SIM14.Catalog20 SIM14.Family15
set_option maxRecDepth 12000
set_option maxHeartbeats 200000

theorem rule_select_polynomial21 {n : Nat} (s : Flat19 n) (D E : Nat)
    (hl:s.domains.length≤3*n) (ht:s.tables.length≤9*n*n) :
    selectRuleFee21 s D E≤10^65*(selectRuleProgram21.length+1)^4*(n+D.size+E.size+10)^26 := by
  let p:=selectRuleProgram21;let z:=n+D.size+E.size
  let Q:=(p.length+1)^3*(z+10)^24
  let R:=(p.length+1)^4*(z+10)^26
  have pos:1≤z+10 := by omega
  have pc:classFindProgram21.length≤p.length := by
    dsimp only [p,selectRuleProgram21];simp only [List.length_append];omega
  have pp:pathFindProgram21.length≤p.length := by
    dsimp only [p,selectRuleProgram21];simp only [List.length_append];omega
  have powers (a b : Nat) (h:a≤b):(z+10)^a≤(z+10)^b:=Nat.pow_le_pow_right pos h
  have poly (a b : Nat) (h:a≤b):(p.length+1)^a≤(p.length+1)^b:=Nat.pow_le_pow_right (by omega) h
  have b1:=gain_find_b1_polynomial20 s D
  have path:=path_find_polynomial21 s E hl
  have cls:=class_find_polynomial21 s ht E
  have baseB:(n+D.size+10)^12≤(z+10)^24 :=
    (Nat.pow_le_pow_left (by dsimp only [z];omega) 12).trans (powers 12 24 (by decide))
  have baseP:(n+E.size+10)^18≤(z+10)^24 :=
    (Nat.pow_le_pow_left (by dsimp only [z];omega) 18).trans (powers 18 24 (by decide))
  have baseC:(n+E.size+10)^24≤(z+10)^24 :=Nat.pow_le_pow_left (by dsimp only [z];omega) 24
  have pP:(pathFindProgram21.length+1)^2≤(p.length+1)^3 :=
    (Nat.pow_le_pow_left (by omega) 2).trans (poly 2 3 (by decide))
  have pC:(classFindProgram21.length+1)^3≤(p.length+1)^3 :=Nat.pow_le_pow_left (by omega) 3
  have bSmall:(z+10)^24≤Q :=Nat.le_mul_of_pos_left _ (Nat.one_le_pow _ _ (by omega))
  have B:gainFindB1Fee20 s D≤10^30*Q :=b1.trans (Nat.mul_le_mul_left _ (baseB.trans bSmall))
  have P:pathFindFee21 s E≤10^40*Q := by
    apply path.trans
    simpa only [Q,Nat.mul_assoc] using Nat.mul_le_mul_left (10^40) (Nat.mul_le_mul pP baseP)
  have C:classFindFee21 s E≤10^55*Q := by
    apply cls.trans
    simpa only [Q,Nat.mul_assoc] using Nat.mul_le_mul_left (10^55) (Nat.mul_le_mul pC baseC)
  have algebra:(p.length+1)*Q=(p.length+1)^4*(z+10)^24 := by
    dsimp only [Q]
    rw [←Nat.mul_assoc,←pow_succ']
  have prod:(p.length+1)*Q≤R := by
    rw [algebra]
    exact Nat.mul_le_mul_left _ (powers 24 26 (by decide))
  have oneR:1≤R:=Nat.mul_le_mul (Nat.one_le_pow _ _ (by omega)) (Nat.one_le_pow _ _ pos)
  have p4:p.length+1≤(p.length+1)^4 := by simpa only [pow_one] using poly 1 4 (by decide)
  have pSmall:p.length≤R := Nat.le_trans (by omega) (p4.trans (Nat.le_mul_of_pos_right _ (Nat.one_le_pow _ _ pos)))
  let A:=10^30+10^40+10^55
  have sum:gainFindB1Fee20 s D+pathFindFee21 s E+classFindFee21 s E≤A*Q := by dsimp only [A];omega
  have scaled:(p.length+1)*(gainFindB1Fee20 s D+pathFindFee21 s E+classFindFee21 s E)≤A*R := by
    calc
      _≤(p.length+1)*(A*Q):=Nat.mul_le_mul_left _ sum
      _=A*((p.length+1)*Q):=Nat.mul_left_comm _ _ _
      _≤A*R:=Nat.mul_le_mul_left _ prod
  have coeff:A+303≤10^65 := by dsimp only [A];norm_num
  suffices selectRuleFee21 s D E≤10^65*R by
    simpa only [R,p,z,Nat.mul_assoc] using this
  unfold selectRuleFee21
  change (p.length+1)*(gainFindB1Fee20 s D+pathFindFee21 s E+classFindFee21 s E)+3*p.length+300≤_
  calc
    _≤(A+303)*R:=by omega
    _≤10^65*R:=Nat.mul_le_mul_right _ coeff

end SmallDiameterColoring.D3C65.Gain.Physical21
