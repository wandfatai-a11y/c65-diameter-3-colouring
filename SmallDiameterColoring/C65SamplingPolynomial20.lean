import SmallDiameterColoring.C65SamplingBudget20

namespace SmallDiameterColoring.D3C65.SamplingRAM20
open Exec D3 SIM14 SIM14.Propagation SIM14.Family15 SIM14.Arithmetic SamplingCost19 GeometryRAM20
set_option maxRecDepth 12000
set_option maxHeartbeats 15000000

def seedExtraFactor20 (P : Program) (n p j : Nat) : Nat :=
  (factorialFactor20 P+loopFactor P (weightFactor20 P n)+3*P.length+100)+sampleFactor20 P n p j+
    muTime P n+factorialFactor20 P+2+scoredFamilyFactor20 P n+6*P.length+200

theorem seed_factor_split20 (P : Program) (n L e p j : Nat) :
    seedFamilyFactor20 P n L e p j=pathsRAMBudget20 P n L e+seedExtraFactor20 P n p j := by
  unfold seedFamilyFactor20 preparationFactor20 seedExtraFactor20
  omega

theorem seed_extra_mono20 (P : Program) (n p j M : Nat) (hn : n≤M) (hp : p≤M) (hj : j≤M) :
    seedExtraFactor20 P n p j≤seedExtraFactor20 P M M M := by
  have hr:=range_time_monotone20 P hn
  have hsize:=Nat.size_le_size hj
  simp only [seedExtraFactor20,factorialFactor20,weightFactor20,sampleFactor20,scoredFamilyFactor20,markRowsFactor20,markRowFactor20,markedFactor20,markPointFactor20,trimFactor20,cutoffFactor20,endpointFactor20,sumFactor20,ternariesFactor20,adapterFactor20,ternaryFactor20,SIM14.Family15.sampleFactor,affineFactor,idxFactor,thresholdCost,muTime,muScanStep,loopFactor,degreeFactor20,memFactor,eqBudget,scalarCeiling]
  gcongr

theorem seed_extra_uniform20 (P : Program) (M : Nat) (hM : 1≤M) :
    seedExtraFactor20 P M M M≤1000000000000000000000000000000*(P.length+1)*M^16 := by
  have hr:=range_power20 P M hM
  have size : M.size≤2*M := (size_linear19 M).trans (by omega)
  simp only [seedExtraFactor20,factorialFactor20,weightFactor20,sampleFactor20,scoredFamilyFactor20,markRowsFactor20,markRowFactor20,markedFactor20,markPointFactor20,trimFactor20,cutoffFactor20,endpointFactor20,sumFactor20,ternariesFactor20,adapterFactor20,ternaryFactor20,SIM14.Family15.sampleFactor,affineFactor,idxFactor,thresholdCost,muTime,muScanStep,loopFactor,degreeFactor20,memFactor,eqBudget,scalarCeiling]
  generalize hR : rangeTime P M=R at hr ⊢
  generalize hS : M.size=B at size ⊢
  generalize hP : P.length=K at hr ⊢
  have b0 : B^0≤(2*M)^0 := Nat.pow_le_pow_left size 0
  have q0_0:=Nat.mul_le_mul_left (M^0) b0
  have q0_1:=Nat.mul_le_mul_left (M^1) b0
  have q0_2:=Nat.mul_le_mul_left (M^2) b0
  have q0_3:=Nat.mul_le_mul_left (M^3) b0
  have q0_4:=Nat.mul_le_mul_left (M^4) b0
  have q0_5:=Nat.mul_le_mul_left (M^5) b0
  have q0_6:=Nat.mul_le_mul_left (M^6) b0
  have q0_7:=Nat.mul_le_mul_left (M^7) b0
  have q0_8:=Nat.mul_le_mul_left (M^8) b0
  have q0_9:=Nat.mul_le_mul_left (M^9) b0
  have q0_10:=Nat.mul_le_mul_left (M^10) b0
  have q0_11:=Nat.mul_le_mul_left (M^11) b0
  have q0_12:=Nat.mul_le_mul_left (M^12) b0
  have b1 : B^1≤(2*M)^1 := Nat.pow_le_pow_left size 1
  have q1_0:=Nat.mul_le_mul_left (M^0) b1
  have q1_1:=Nat.mul_le_mul_left (M^1) b1
  have q1_2:=Nat.mul_le_mul_left (M^2) b1
  have q1_3:=Nat.mul_le_mul_left (M^3) b1
  have q1_4:=Nat.mul_le_mul_left (M^4) b1
  have q1_5:=Nat.mul_le_mul_left (M^5) b1
  have q1_6:=Nat.mul_le_mul_left (M^6) b1
  have q1_7:=Nat.mul_le_mul_left (M^7) b1
  have q1_8:=Nat.mul_le_mul_left (M^8) b1
  have q1_9:=Nat.mul_le_mul_left (M^9) b1
  have q1_10:=Nat.mul_le_mul_left (M^10) b1
  have q1_11:=Nat.mul_le_mul_left (M^11) b1
  have q1_12:=Nat.mul_le_mul_left (M^12) b1
  have b2 : B^2≤(2*M)^2 := Nat.pow_le_pow_left size 2
  have q2_0:=Nat.mul_le_mul_left (M^0) b2
  have q2_1:=Nat.mul_le_mul_left (M^1) b2
  have q2_2:=Nat.mul_le_mul_left (M^2) b2
  have q2_3:=Nat.mul_le_mul_left (M^3) b2
  have q2_4:=Nat.mul_le_mul_left (M^4) b2
  have q2_5:=Nat.mul_le_mul_left (M^5) b2
  have q2_6:=Nat.mul_le_mul_left (M^6) b2
  have q2_7:=Nat.mul_le_mul_left (M^7) b2
  have q2_8:=Nat.mul_le_mul_left (M^8) b2
  have q2_9:=Nat.mul_le_mul_left (M^9) b2
  have q2_10:=Nat.mul_le_mul_left (M^10) b2
  have q2_11:=Nat.mul_le_mul_left (M^11) b2
  have q2_12:=Nat.mul_le_mul_left (M^12) b2
  have b3 : B^3≤(2*M)^3 := Nat.pow_le_pow_left size 3
  have q3_0:=Nat.mul_le_mul_left (M^0) b3
  have q3_1:=Nat.mul_le_mul_left (M^1) b3
  have q3_2:=Nat.mul_le_mul_left (M^2) b3
  have q3_3:=Nat.mul_le_mul_left (M^3) b3
  have q3_4:=Nat.mul_le_mul_left (M^4) b3
  have q3_5:=Nat.mul_le_mul_left (M^5) b3
  have q3_6:=Nat.mul_le_mul_left (M^6) b3
  have q3_7:=Nat.mul_le_mul_left (M^7) b3
  have q3_8:=Nat.mul_le_mul_left (M^8) b3
  have q3_9:=Nat.mul_le_mul_left (M^9) b3
  have q3_10:=Nat.mul_le_mul_left (M^10) b3
  have q3_11:=Nat.mul_le_mul_left (M^11) b3
  have q3_12:=Nat.mul_le_mul_left (M^12) b3
  have h0 : M^0≤M^16 := Nat.pow_le_pow_right hM (by decide)
  have p0:=Nat.mul_le_mul_left K h0
  have h1 : M^1≤M^16 := Nat.pow_le_pow_right hM (by decide)
  have p1:=Nat.mul_le_mul_left K h1
  have h2 : M^2≤M^16 := Nat.pow_le_pow_right hM (by decide)
  have p2:=Nat.mul_le_mul_left K h2
  have h3 : M^3≤M^16 := Nat.pow_le_pow_right hM (by decide)
  have p3:=Nat.mul_le_mul_left K h3
  have h4 : M^4≤M^16 := Nat.pow_le_pow_right hM (by decide)
  have p4:=Nat.mul_le_mul_left K h4
  have h5 : M^5≤M^16 := Nat.pow_le_pow_right hM (by decide)
  have p5:=Nat.mul_le_mul_left K h5
  have h6 : M^6≤M^16 := Nat.pow_le_pow_right hM (by decide)
  have p6:=Nat.mul_le_mul_left K h6
  have h7 : M^7≤M^16 := Nat.pow_le_pow_right hM (by decide)
  have p7:=Nat.mul_le_mul_left K h7
  have h8 : M^8≤M^16 := Nat.pow_le_pow_right hM (by decide)
  have p8:=Nat.mul_le_mul_left K h8
  have h9 : M^9≤M^16 := Nat.pow_le_pow_right hM (by decide)
  have p9:=Nat.mul_le_mul_left K h9
  have h10 : M^10≤M^16 := Nat.pow_le_pow_right hM (by decide)
  have p10:=Nat.mul_le_mul_left K h10
  have h11 : M^11≤M^16 := Nat.pow_le_pow_right hM (by decide)
  have p11:=Nat.mul_le_mul_left K h11
  have h12 : M^12≤M^16 := Nat.pow_le_pow_right hM (by decide)
  have p12:=Nat.mul_le_mul_left K h12
  have h13 : M^13≤M^16 := Nat.pow_le_pow_right hM (by decide)
  have p13:=Nat.mul_le_mul_left K h13
  have h14 : M^14≤M^16 := Nat.pow_le_pow_right hM (by decide)
  have p14:=Nat.mul_le_mul_left K h14
  have h15 : M^15≤M^16 := Nat.pow_le_pow_right hM (by decide)
  have p15:=Nat.mul_le_mul_left K h15
  have h16 : M^16≤M^16 := Nat.pow_le_pow_right hM (by decide)
  have p16:=Nat.mul_le_mul_left K h16
  ring_nf at hr q0_0 q0_1 q0_2 q0_3 q0_4 q0_5 q0_6 q0_7 q0_8 q0_9 q0_10 q0_11 q0_12 q1_0 q1_1 q1_2 q1_3 q1_4 q1_5 q1_6 q1_7 q1_8 q1_9 q1_10 q1_11 q1_12 q2_0 q2_1 q2_2 q2_3 q2_4 q2_5 q2_6 q2_7 q2_8 q2_9 q2_10 q2_11 q2_12 q3_0 q3_1 q3_2 q3_3 q3_4 q3_5 q3_6 q3_7 q3_8 q3_9 q3_10 q3_11 q3_12 h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 ⊢
  omega

def seedFactorConstant20 : Nat :=
  1000000000000000000000000000000000000000000000000000000000000000000000000+1000000000000000000000000000000

theorem seed_factor_uniform20 (P : Program) (n L e p j M : Nat) (hM : 1≤M)
    (hn : n≤M) (hL : L≤M) (he : e≤M) (hp : p≤M) (hj : j≤M) :
    seedFamilyFactor20 P n L e p j≤seedFactorConstant20*(P.length+1)*M^60 := by
  have paths:=Nat.le_trans (paths_budget_mono20 P n L e M hn hL he) (paths_budget_uniform20 P M hM)
  have extra:=Nat.le_trans (seed_extra_mono20 P n p j M hn hp hj) (seed_extra_uniform20 P M hM)
  have power : M^16≤M^60 := Nat.pow_le_pow_right hM (by decide)
  have promote:=Nat.mul_le_mul_left (1000000000000000000000000000000*(P.length+1)) power
  rw [seed_factor_split20]
  apply Nat.le_trans (Nat.add_le_add paths (Nat.le_trans extra promote))
  unfold seedFactorConstant20
  exact le_of_eq (by ring)

theorem seed_factor_physical20 (P : Program) (n N L e p j : Nat)
    (hn : n≤N) (hl : L≤3*N) (he : e≤N*N) (hp : p≤2*N) (hj : j≤2*N) :
    seedFamilyFactor20 P n L e p j≤seedFactorConstant20*(P.length+1)*(N+100)^120 := by
  have bounds:=scale_bounds19 N
  have nm:=hn.trans bounds.2.1
  have lm:=hl.trans bounds.2.2.1
  have em:=he.trans bounds.2.2.2.1
  have pm:p≤physicalScale19 N := hp.trans (by have:=bounds.2.2.1;omega)
  have jm:j≤physicalScale19 N := hj.trans (by have:=bounds.2.2.1;omega)
  have bound:=seed_factor_uniform20 P n L e p j (physicalScale19 N) bounds.1 nm lm em pm jm
  simpa only [physicalScale19,←Nat.pow_mul] using bound

private theorem seed_cost_product20 (Z A B C : Nat) :
    (A*C*Z^120)*(B*Z^48)=A*B*C*Z^168 := by ring

theorem seed_family_polynomial_eval20 {n p : Nat} (P : Program) (code : SeedFamilyCode20 P)
    (G : EGraph n) (s : State n) (hs : s.length≤3*n) (heG : G.edges.length≤n*n)
    (hp : 0<p) (j : Nat) (seed : Sampling.Seed p) (N : Nat) (hn : n≤N) (hl : s.length≤3*N)
    (he : G.edges.length≤N*N) (hpN : p≤2*N) (hjN : j≤2*N) :
    BoundedRun P [edgesVal G,stateVal s,.nat n,.nat p,seedVal seed,.nat j] seedFamilyBody20
      (.pair (rowsVal20 (seedFamily20 G s hp j seed).1.1) (.nat (seedFamily20 G s hp j seed).1.2))
      (seedFactorConstant20*(preludeConstant19+10)*(P.length+1)*(N+100)^168) := by
  obtain ⟨t,ev,bt⟩:=seed_family_eval20 P code G s hs heG hp j seed
  have factor:=seed_factor_physical20 P n N s.length G.edges.length p j hn hl he hpN hjN
  have source:=seed_family_physical_budget20 G s hp j seed N hn hl he hpN hjN
  refine ⟨t,ev,Nat.le_trans bt ?_⟩
  exact Nat.le_trans (Nat.mul_le_mul factor source) (le_of_eq (seed_cost_product20 _ _ _ _))

end SmallDiameterColoring.D3C65.SamplingRAM20
