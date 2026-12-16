import SmallDiameterColoring.C65GainLeafExecution21

namespace SmallDiameterColoring.D3C65.Gain.Control21
open Exec SIM14 SIM14.Propagation SIM14.Family15 SIM14.SAT SIM14.Arithmetic
open SamplingRAM20 SamplingCost19 Physical19 Physical20
set_option maxRecDepth 12000
set_option maxHeartbeats 2500000

theorem gain_leaf_ternaries_polynomial21 {n : Nat} (s : Flat19 n) (hl:s.domains.length≤3*n) :
    ternariesFactor20 gainLeafProgram21 n*(ternaries19 s.domains).2≤
      10^15*(gainLeafProgram21.length+1)*(n+10)^16 := by
  have source: (ternaries19 s.domains).2≤ternariesBudget19 n (3*n) := by
    apply (ternaries_bound19 s.domains).trans
    unfold ternariesBudget19 ternaryBudget19
    gcongr
  apply (Nat.mul_le_mul_left _ source).trans
  have hr:=rangeTime_bound gainLeafProgram21 n
  have cross:=Nat.mul_le_mul_right (ternariesBudget19 n (3*n)) hr
  simp only [ternariesFactor20,adapterFactor20,ternaryFactor20,loopFactor,memFactor,eqBudget,
    ternariesBudget19,ternaryBudget19,pairFee19,indexBits19,bitTariff19,rangeBudget19,scalarCeiling] at cross ⊢
  generalize gainLeafProgram21.length=K at cross ⊢
  ring_nf at cross ⊢
  omega

def gainLeafCoefficient21 : Nat :=
  10^15*(gainLeafProgram21.length+1)+(10*gainLeafProgram21.length+200)+gainLeafFindCoefficient21+
    (3*gainLeafProgram21.length+100)

theorem gain_leaf_fee_polynomial21 {n : Nat} (s : Flat19 n) (hl:s.domains.length≤3*n) :
    gainLeafFee21 s≤gainLeafCoefficient21*(n+10)^28*(3^(mu s.domains)+1) := by
  let P:=gainLeafProgram21
  let seeds:=Sampling.ternaryVertices s.domains
  let gs:=(Sampling.coloringsDataC seeds).1
  let Z:=(n+10)^28
  let Q:=3^(mu s.domains)+1
  have zpos:1≤Z:=Nat.one_le_pow _ _ (by omega)
  have qpos:1≤Q:=Nat.succ_le_succ (Nat.zero_le (3^(mu s.domains)))
  have hv:seeds.length≤n := by
    have h:=ternaries_length19 s.domains
    rw [ternaries_value19] at h
    exact h
  have seedMeasure:seeds.length=mu s.domains:=Sampling.ternaryVertices_length s.domains
  have guessCount:gs.length=3^(mu s.domains) := by
    rw [Sampling.coloringsDataC_length,seedMeasure]
  have low16:(n+10)^16≤Z:=Nat.pow_le_pow_right (by omega) (by decide)
  have low26:(n+10)^26≤Z:=Nat.pow_le_pow_right (by omega) (by decide)
  have low1:n+1≤Z := by
    have h:(n+10)^1≤(n+10)^28:=Nat.pow_le_pow_right (by omega) (by decide)
    simp only [pow_one] at h
    omega
  have term:ternariesFactor20 P n*(ternaries19 s.domains).2≤10^15*(P.length+1)*Z*Q := by
    apply (gain_leaf_ternaries_polynomial21 s hl).trans
    exact (Nat.mul_le_mul_left _ low16).trans (Nat.le_mul_of_pos_right _ (by omega))
  have generation:coloringsTime P seeds.length≤(10*P.length+200)*Z*Q := by
    apply (coloringsTime_bound P seeds.length).trans
    rw [seedMeasure]
    have a:seeds.length+1≤Z:=by omega
    have b:3^(mu s.domains)≤Q:=Nat.le_succ _
    have bound:=Nat.mul_le_mul (Nat.mul_le_mul a b) (Nat.le_refl (10*P.length+200))
    simpa only [seedMeasure,Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using bound
  have find:(gs.length+1)*gainLeafFindStep21 n≤gainLeafFindCoefficient21*Z*Q := by
    rw [gainLeafFindStep21,guessCount]
    have h:=Nat.mul_le_mul_left ((3^(mu s.domains)+1)*gainLeafFindCoefficient21) low26
    simpa only [Q,Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using h
  have fixed:3*P.length+100≤(3*P.length+100)*Z*Q :=
    (Nat.le_mul_of_pos_right _ (by omega)).trans (Nat.le_mul_of_pos_right _ (by omega))
  change _≤gainLeafCoefficient21*Z*Q
  have total:=Nat.add_le_add (Nat.add_le_add (Nat.add_le_add term generation) find) fixed
  calc
    gainLeafFee21 s=ternariesFactor20 P n*(ternaries19 s.domains).2+coloringsTime P seeds.length+
      (gs.length+1)*gainLeafFindStep21 n+(3*P.length+100) := by
        unfold gainLeafFee21
        dsimp only [P,seeds,gs]
        omega
    _≤10^15*(P.length+1)*Z*Q+(10*P.length+200)*Z*Q+gainLeafFindCoefficient21*Z*Q+
      (3*P.length+100)*Z*Q := total
    _=gainLeafCoefficient21*Z*Q := by
      simp only [P,gainLeafCoefficient21,Nat.add_mul,Nat.add_assoc]

end SmallDiameterColoring.D3C65.Gain.Control21
