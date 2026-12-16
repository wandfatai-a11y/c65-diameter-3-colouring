import SmallDiameterColoring.C65OrdinaryB4Find20
import SmallDiameterColoring.C65GeometryPolynomial20

namespace SmallDiameterColoring.D3C65.Ordinary20
open Exec D3 SIM14 SIM14.Propagation SIM14.Arithmetic SIM14.Family15
open Ordinary19 SamplingCost19 SamplingRAM20 GeometryRAM20
set_option maxRecDepth 12000
set_option maxHeartbeats 10000000

def b4Entries20 : Program := [(9200,b4EdgeBody19),(9201,b4ExistsBody19),(9202,b4DestinationBody19),
  (9203,b4CountScanBody19),(9204,b4CountBody19),(9840,b4EligibleBody20),(9841,b4AdapterBody20),
  (9842,b4FilterBody20),(9843,b4FindBody20)]

def b4Program20 : Program := geometryProgram20++b4Entries20

theorem b4_program_length20 : b4Program20.length=201 := by rfl

theorem b4_code20 : B4Code20 b4Program20 := by constructor <;> rfl

theorem b4_find_closed_eval20 {n : Nat} (G : EGraph n) (s : State n) (hs : s.length≤3*n)
    (he : G.edges.length≤n*n) (d e : Nat) :
    BoundedRun b4Program20 [edgesVal G,stateVal s,.nat d,.nat e,.nat n] b4FindBody20
      (pairOptionVal20 (b4Find20 G s d e)) (b4FindTime20 b4Program20 n s.length G.edges.length d e) :=
  b4_find_eval20 b4Program20 b4_code20 rfl rfl rfl G s hs he d e

def b4EligibleEnvelope20 (P : Program) (Z : Nat) : Nat :=
  2*ternaryFactor20 P Z*ternaryBudget19 Z (3*Z)+100000000*(P.length+1)*(Z+5)^7+
    edgeFactor20 P Z*edgeBudget19 Z (Z*Z)+(1+(2*Z+3)^3)+(1+(2*Z+3)^3)+
    scalarCeiling (Z+3)+10*P.length+2000

theorem b4_eligible_envelope_uniform20 (P : Program) (Z : Nat) (hZ : 1≤Z) :
    b4EligibleEnvelope20 P Z≤100000000000000000000*(P.length+1)*Z^12 := by
  simp only [b4EligibleEnvelope20,ternaryFactor20,edgeFactor20,ternaryBudget19,edgeBudget19,
    pairFee19,indexBits19,bitTariff19,memFactor,eqBudget,scalarCeiling]
  generalize P.length=K
  have h0 : Z^0≤Z^12 := Nat.pow_le_pow_right hZ (by decide)
  have p0:=Nat.mul_le_mul_left K h0
  have h1 : Z^1≤Z^12 := Nat.pow_le_pow_right hZ (by decide)
  have p1:=Nat.mul_le_mul_left K h1
  have h2 : Z^2≤Z^12 := Nat.pow_le_pow_right hZ (by decide)
  have p2:=Nat.mul_le_mul_left K h2
  have h3 : Z^3≤Z^12 := Nat.pow_le_pow_right hZ (by decide)
  have p3:=Nat.mul_le_mul_left K h3
  have h4 : Z^4≤Z^12 := Nat.pow_le_pow_right hZ (by decide)
  have p4:=Nat.mul_le_mul_left K h4
  have h5 : Z^5≤Z^12 := Nat.pow_le_pow_right hZ (by decide)
  have p5:=Nat.mul_le_mul_left K h5
  have h6 : Z^6≤Z^12 := Nat.pow_le_pow_right hZ (by decide)
  have p6:=Nat.mul_le_mul_left K h6
  have h7 : Z^7≤Z^12 := Nat.pow_le_pow_right hZ (by decide)
  have p7:=Nat.mul_le_mul_left K h7
  have h8 : Z^8≤Z^12 := Nat.pow_le_pow_right hZ (by decide)
  have p8:=Nat.mul_le_mul_left K h8
  have h9 : Z^9≤Z^12 := Nat.pow_le_pow_right hZ (by decide)
  have p9:=Nat.mul_le_mul_left K h9
  have h10 : Z^10≤Z^12 := Nat.pow_le_pow_right hZ (by decide)
  have p10:=Nat.mul_le_mul_left K h10
  have h11 : Z^11≤Z^12 := Nat.pow_le_pow_right hZ (by decide)
  have p11:=Nat.mul_le_mul_left K h11
  have h12 : Z^12≤Z^12 := Nat.pow_le_pow_right hZ (by decide)
  have p12:=Nat.mul_le_mul_left K h12
  ring_nf at h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 ⊢
  omega

theorem b4_eligible_time_polynomial20 (P : Program) (n L k d e : Nat)
    (hL : L≤3*n) (hk : k≤n*n) :
    b4EligibleTime20 P n L k d e≤100000000000000000000*(P.length+1)*(n+d.size+e.size+10)^12 := by
  let Z:=n+d.size+e.size+10
  have hn : n≤Z := by dsimp [Z];omega
  have hl : L≤3*Z := hL.trans (Nat.mul_le_mul_left 3 hn)
  have he : k≤Z*Z := hk.trans (Nat.mul_self_le_mul_self hn)
  have a : 2*ternaryFactor20 P n*ternaryBudget19 n L≤2*ternaryFactor20 P Z*ternaryBudget19 Z (3*Z) := by
    unfold ternaryFactor20 ternaryBudget19 memFactor eqBudget pairFee19 indexBits19 bitTariff19
    gcongr
  have b:= (b4_count_time_polynomial19 P n).trans
    (show 100000000*(P.length+1)*(n+5)^7≤100000000*(P.length+1)*(Z+5)^7 from by gcongr)
  have c : edgeFactor20 P n*edgeBudget19 n k≤edgeFactor20 P Z*edgeBudget19 Z (Z*Z) := by
    unfold edgeFactor20 edgeBudget19 memFactor eqBudget pairFee19 indexBits19 bitTariff19
    gcongr
  have dfee : thresholdTariff15 n d≤1+(2*Z+3)^3 := by
    unfold thresholdTariff15
    gcongr <;> dsimp [Z] <;> omega
  have efee : thresholdTariff15 n e≤1+(2*Z+3)^3 := by
    unfold thresholdTariff15
    gcongr <;> dsimp [Z] <;> omega
  have f : scalarCeiling (n+3)≤scalarCeiling (Z+3) := by unfold scalarCeiling;gcongr
  have envelope : b4EligibleTime20 P n L k d e≤b4EligibleEnvelope20 P Z := by
    unfold b4EligibleTime20 b4EligibleEnvelope20
    omega
  exact envelope.trans (b4_eligible_envelope_uniform20 P Z (by dsimp [Z];omega))

def b4FinderEnvelope20 (P : Program) (Z : Nat) : Nat :=
  1000000*(P.length+1)*Z^5+pairFactor20 P*pairsBudget19 Z+2*P.length+20+
    loopFactor P 1*(Z*Z*(100000000000000000000*(P.length+1)*Z^12+P.length+44)+1)+2*P.length+100

theorem b4_finder_envelope_uniform20 (P : Program) (Z : Nat) (hZ : 1≤Z) :
    b4FinderEnvelope20 P Z≤10000000000000000000000000000000000000000*(P.length+1)^2*Z^18 := by
  simp only [b4FinderEnvelope20,pairFactor20,pairRowFactor20,loopFactor,pairsBudget19,rangeBudget19,scalarCeiling]
  generalize P.length=K
  have h0 : Z^0≤Z^18 := Nat.pow_le_pow_right hZ (by decide)
  have p0_0:=Nat.mul_le_mul_left (K^0) h0
  have p1_0:=Nat.mul_le_mul_left (K^1) h0
  have p2_0:=Nat.mul_le_mul_left (K^2) h0
  have h1 : Z^1≤Z^18 := Nat.pow_le_pow_right hZ (by decide)
  have p0_1:=Nat.mul_le_mul_left (K^0) h1
  have p1_1:=Nat.mul_le_mul_left (K^1) h1
  have p2_1:=Nat.mul_le_mul_left (K^2) h1
  have h2 : Z^2≤Z^18 := Nat.pow_le_pow_right hZ (by decide)
  have p0_2:=Nat.mul_le_mul_left (K^0) h2
  have p1_2:=Nat.mul_le_mul_left (K^1) h2
  have p2_2:=Nat.mul_le_mul_left (K^2) h2
  have h3 : Z^3≤Z^18 := Nat.pow_le_pow_right hZ (by decide)
  have p0_3:=Nat.mul_le_mul_left (K^0) h3
  have p1_3:=Nat.mul_le_mul_left (K^1) h3
  have p2_3:=Nat.mul_le_mul_left (K^2) h3
  have h4 : Z^4≤Z^18 := Nat.pow_le_pow_right hZ (by decide)
  have p0_4:=Nat.mul_le_mul_left (K^0) h4
  have p1_4:=Nat.mul_le_mul_left (K^1) h4
  have p2_4:=Nat.mul_le_mul_left (K^2) h4
  have h5 : Z^5≤Z^18 := Nat.pow_le_pow_right hZ (by decide)
  have p0_5:=Nat.mul_le_mul_left (K^0) h5
  have p1_5:=Nat.mul_le_mul_left (K^1) h5
  have p2_5:=Nat.mul_le_mul_left (K^2) h5
  have h6 : Z^6≤Z^18 := Nat.pow_le_pow_right hZ (by decide)
  have p0_6:=Nat.mul_le_mul_left (K^0) h6
  have p1_6:=Nat.mul_le_mul_left (K^1) h6
  have p2_6:=Nat.mul_le_mul_left (K^2) h6
  have h7 : Z^7≤Z^18 := Nat.pow_le_pow_right hZ (by decide)
  have p0_7:=Nat.mul_le_mul_left (K^0) h7
  have p1_7:=Nat.mul_le_mul_left (K^1) h7
  have p2_7:=Nat.mul_le_mul_left (K^2) h7
  have h8 : Z^8≤Z^18 := Nat.pow_le_pow_right hZ (by decide)
  have p0_8:=Nat.mul_le_mul_left (K^0) h8
  have p1_8:=Nat.mul_le_mul_left (K^1) h8
  have p2_8:=Nat.mul_le_mul_left (K^2) h8
  have h9 : Z^9≤Z^18 := Nat.pow_le_pow_right hZ (by decide)
  have p0_9:=Nat.mul_le_mul_left (K^0) h9
  have p1_9:=Nat.mul_le_mul_left (K^1) h9
  have p2_9:=Nat.mul_le_mul_left (K^2) h9
  have h10 : Z^10≤Z^18 := Nat.pow_le_pow_right hZ (by decide)
  have p0_10:=Nat.mul_le_mul_left (K^0) h10
  have p1_10:=Nat.mul_le_mul_left (K^1) h10
  have p2_10:=Nat.mul_le_mul_left (K^2) h10
  have h11 : Z^11≤Z^18 := Nat.pow_le_pow_right hZ (by decide)
  have p0_11:=Nat.mul_le_mul_left (K^0) h11
  have p1_11:=Nat.mul_le_mul_left (K^1) h11
  have p2_11:=Nat.mul_le_mul_left (K^2) h11
  have h12 : Z^12≤Z^18 := Nat.pow_le_pow_right hZ (by decide)
  have p0_12:=Nat.mul_le_mul_left (K^0) h12
  have p1_12:=Nat.mul_le_mul_left (K^1) h12
  have p2_12:=Nat.mul_le_mul_left (K^2) h12
  have h13 : Z^13≤Z^18 := Nat.pow_le_pow_right hZ (by decide)
  have p0_13:=Nat.mul_le_mul_left (K^0) h13
  have p1_13:=Nat.mul_le_mul_left (K^1) h13
  have p2_13:=Nat.mul_le_mul_left (K^2) h13
  have h14 : Z^14≤Z^18 := Nat.pow_le_pow_right hZ (by decide)
  have p0_14:=Nat.mul_le_mul_left (K^0) h14
  have p1_14:=Nat.mul_le_mul_left (K^1) h14
  have p2_14:=Nat.mul_le_mul_left (K^2) h14
  have h15 : Z^15≤Z^18 := Nat.pow_le_pow_right hZ (by decide)
  have p0_15:=Nat.mul_le_mul_left (K^0) h15
  have p1_15:=Nat.mul_le_mul_left (K^1) h15
  have p2_15:=Nat.mul_le_mul_left (K^2) h15
  have h16 : Z^16≤Z^18 := Nat.pow_le_pow_right hZ (by decide)
  have p0_16:=Nat.mul_le_mul_left (K^0) h16
  have p1_16:=Nat.mul_le_mul_left (K^1) h16
  have p2_16:=Nat.mul_le_mul_left (K^2) h16
  have h17 : Z^17≤Z^18 := Nat.pow_le_pow_right hZ (by decide)
  have p0_17:=Nat.mul_le_mul_left (K^0) h17
  have p1_17:=Nat.mul_le_mul_left (K^1) h17
  have p2_17:=Nat.mul_le_mul_left (K^2) h17
  have h18 : Z^18≤Z^18 := Nat.pow_le_pow_right hZ (by decide)
  have p0_18:=Nat.mul_le_mul_left (K^0) h18
  have p1_18:=Nat.mul_le_mul_left (K^1) h18
  have p2_18:=Nat.mul_le_mul_left (K^2) h18
  ring_nf at h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 p0_0 p1_0 p2_0 p0_1 p1_1 p2_1 p0_2 p1_2 p2_2 p0_3 p1_3 p2_3 p0_4 p1_4 p2_4 p0_5 p1_5 p2_5 p0_6 p1_6 p2_6 p0_7 p1_7 p2_7 p0_8 p1_8 p2_8 p0_9 p1_9 p2_9 p0_10 p1_10 p2_10 p0_11 p1_11 p2_11 p0_12 p1_12 p2_12 p0_13 p1_13 p2_13 p0_14 p1_14 p2_14 p0_15 p1_15 p2_15 p0_16 p1_16 p2_16 p0_17 p1_17 p2_17 p0_18 p1_18 p2_18 ⊢
  omega

theorem b4_find_time_polynomial20 (P : Program) (n L k d e : Nat) (hL : L≤3*n) (hk : k≤n*n) :
    b4FindTime20 P n L k d e≤10000000000000000000000000000000000000000*(P.length+1)^2*(n+d.size+e.size+10)^18 := by
  let Z:=n+d.size+e.size+10
  have hn : n≤Z := by dsimp [Z];omega
  have hZ : 1≤Z := by dsimp [Z];omega
  have range : rangeTime P n≤1000000*(P.length+1)*Z^5 :=
    (range_time_monotone20 P hn).trans (range_power20 P Z hZ)
  have pairs : pairsBudget19 n≤pairsBudget19 Z := by
    unfold pairsBudget19 rangeBudget19 scalarCeiling
    gcongr
  have pred : b4EligibleTime20 P n L k d e≤100000000000000000000*(P.length+1)*Z^12 := by
    simpa only [Z] using b4_eligible_time_polynomial20 P n L k d e hL hk
  have visits : n*n≤Z*Z := Nat.mul_self_le_mul_self hn
  have scan := Nat.mul_le_mul visits
    (Nat.add_le_add_right (Nat.add_le_add_right pred P.length) 44)
  have envelope : b4FindTime20 P n L k d e≤b4FinderEnvelope20 P Z := by
    have pairCost:=Nat.mul_le_mul_left (pairFactor20 P) pairs
    have scanned:=Nat.mul_le_mul_left (loopFactor P 1) (Nat.add_le_add_right scan 1)
    unfold b4FindTime20 pairsRAMBudget20 b4FinderEnvelope20
    omega
  exact envelope.trans (b4_finder_envelope_uniform20 P Z hZ)

theorem b4_find_closed_polynomial20 {n : Nat} (G : EGraph n) (s : State n) (hs : s.length≤3*n)
    (he : G.edges.length≤n*n) (d e : Nat) :
    BoundedRun b4Program20 [edgesVal G,stateVal s,.nat d,.nat e,.nat n] b4FindBody20
      (pairOptionVal20 (b4Find20 G s d e))
      (10000000000000000000000000000000000000000*202^2*(n+d.size+e.size+10)^18) := by
  obtain ⟨t,ev,bt⟩:=b4_find_closed_eval20 G s hs he d e
  refine ⟨t,ev,bt.trans ?_⟩
  simpa only [b4_program_length20] using b4_find_time_polynomial20 b4Program20 n s.length G.edges.length d e hs he

end SmallDiameterColoring.D3C65.Ordinary20
