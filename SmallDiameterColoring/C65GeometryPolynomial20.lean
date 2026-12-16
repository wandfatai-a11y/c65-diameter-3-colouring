import SmallDiameterColoring.C65GeometrySelected20

namespace SmallDiameterColoring.D3C65.GeometryRAM20
open Exec D3 SIM14 SIM14.Propagation SIM14.Arithmetic SIM14.Family15 SamplingCost19 SamplingRAM20
set_option maxRecDepth 12000
set_option maxHeartbeats 15000000

theorem range_time_monotone20 (P : Program) : Monotone (rangeTime P) := by
  apply monotone_nat_of_le_succ
  intro n
  simp only [rangeTime]
  omega

theorem range_power20 (P : Program) (M : Nat) (hM : 1≤M) :
    rangeTime P M≤1000000*(P.length+1)*M^5 := by
  have hr:=rangeTime_bound P M
  unfold scalarCeiling at hr
  have h0 : M^0≤M^5 := Nat.pow_le_pow_right hM (by decide)
  have hP : 0≤P.length := Nat.zero_le _
  have h1 : M^1≤M^5 := Nat.pow_le_pow_right hM (by decide)
  have hP : 0≤P.length := Nat.zero_le _
  have h2 : M^2≤M^5 := Nat.pow_le_pow_right hM (by decide)
  have hP : 0≤P.length := Nat.zero_le _
  have h3 : M^3≤M^5 := Nat.pow_le_pow_right hM (by decide)
  have hP : 0≤P.length := Nat.zero_le _
  have h4 : M^4≤M^5 := Nat.pow_le_pow_right hM (by decide)
  have hP : 0≤P.length := Nat.zero_le _
  have h5 : M^5≤M^5 := Nat.pow_le_pow_right hM (by decide)
  have hP : 0≤P.length := Nat.zero_le _
  have p0:=Nat.mul_le_mul_left P.length h0
  have p1:=Nat.mul_le_mul_left P.length h1
  have p2:=Nat.mul_le_mul_left P.length h2
  have p3:=Nat.mul_le_mul_left P.length h3
  have p4:=Nat.mul_le_mul_left P.length h4
  have p5:=Nat.mul_le_mul_left P.length h5
  ring_nf at p0 p1 p2 p3 p4 p5 hr ⊢
  simp only [Nat.pow_zero,Nat.pow_one,Nat.mul_one,Nat.one_mul] at h0 h1 p0 p1
  omega

theorem paths_budget_mono20 (P : Program) (n L e M : Nat) (hn : n≤M) (hL : L≤M) (he : e≤M) :
    pathsRAMBudget20 P n L e≤pathsRAMBudget20 P M M M := by
  have hr:=range_time_monotone20 P hn
  simp only [pathsRAMBudget20,canonicalRAMBudget20,canonicalTestRAMBudget20,exactRAMBudget20,pairsRAMBudget20,radiusRAMBudget20,rawRAMBudget20,orientedRAMBudget20,loopFactor,interiorAdapterFactor20,interiorFactor20,witnessFactor20,witnessBudget20,pairFactor20,pairRowFactor20,edgeFactor20,ternaryFactor20,memFactor,eqBudget,degreeFactor20,pairsBudget19,rangeBudget19,testBudget19,exactBudget19,radiusBudget19,rawBudget19,orientedBudget19,degreeBudget19,interiorBudget19,ternaryBudget19,edgeBudget19,pairFee19,indexBits19,bitTariff19,scalarCeiling]
  gcongr <;> first | exact hr | assumption | omega

theorem paths_budget_uniform20 (P : Program) (M : Nat) (hM : 1≤M) :
    pathsRAMBudget20 P M M M≤1000000000000000000000000000000000000000000000000000000000000000000000000*(P.length+1)*M^60 := by
  have hr:=range_power20 P M hM
  simp only [pathsRAMBudget20,canonicalRAMBudget20,canonicalTestRAMBudget20,exactRAMBudget20,pairsRAMBudget20,radiusRAMBudget20,rawRAMBudget20,orientedRAMBudget20,loopFactor,interiorAdapterFactor20,interiorFactor20,witnessFactor20,witnessBudget20,pairFactor20,pairRowFactor20,edgeFactor20,ternaryFactor20,memFactor,eqBudget,degreeFactor20,pairsBudget19,rangeBudget19,testBudget19,exactBudget19,radiusBudget19,rawBudget19,orientedBudget19,degreeBudget19,interiorBudget19,ternaryBudget19,edgeBudget19,pairFee19,indexBits19,bitTariff19,scalarCeiling]
  generalize hR : rangeTime P M=R at hr ⊢
  generalize hP : P.length=K at hr ⊢
  have r0 : R*M^0≤1000000*(K+1)*M^5 := by
    calc
      _≤(1000000*(K+1)*M^5)*M^0 := Nat.mul_le_mul_right _ hr
      _=_ := by ring
  have r1 : R*M^1≤1000000*(K+1)*M^6 := by
    calc
      _≤(1000000*(K+1)*M^5)*M^1 := Nat.mul_le_mul_right _ hr
      _=_ := by ring
  have r2 : R*M^2≤1000000*(K+1)*M^7 := by
    calc
      _≤(1000000*(K+1)*M^5)*M^2 := Nat.mul_le_mul_right _ hr
      _=_ := by ring
  have r3 : R*M^3≤1000000*(K+1)*M^8 := by
    calc
      _≤(1000000*(K+1)*M^5)*M^3 := Nat.mul_le_mul_right _ hr
      _=_ := by ring
  have r4 : R*M^4≤1000000*(K+1)*M^9 := by
    calc
      _≤(1000000*(K+1)*M^5)*M^4 := Nat.mul_le_mul_right _ hr
      _=_ := by ring
  have r5 : R*M^5≤1000000*(K+1)*M^10 := by
    calc
      _≤(1000000*(K+1)*M^5)*M^5 := Nat.mul_le_mul_right _ hr
      _=_ := by ring
  have r6 : R*M^6≤1000000*(K+1)*M^11 := by
    calc
      _≤(1000000*(K+1)*M^5)*M^6 := Nat.mul_le_mul_right _ hr
      _=_ := by ring
  have r7 : R*M^7≤1000000*(K+1)*M^12 := by
    calc
      _≤(1000000*(K+1)*M^5)*M^7 := Nat.mul_le_mul_right _ hr
      _=_ := by ring
  have r8 : R*M^8≤1000000*(K+1)*M^13 := by
    calc
      _≤(1000000*(K+1)*M^5)*M^8 := Nat.mul_le_mul_right _ hr
      _=_ := by ring
  have r9 : R*M^9≤1000000*(K+1)*M^14 := by
    calc
      _≤(1000000*(K+1)*M^5)*M^9 := Nat.mul_le_mul_right _ hr
      _=_ := by ring
  have r10 : R*M^10≤1000000*(K+1)*M^15 := by
    calc
      _≤(1000000*(K+1)*M^5)*M^10 := Nat.mul_le_mul_right _ hr
      _=_ := by ring
  have r11 : R*M^11≤1000000*(K+1)*M^16 := by
    calc
      _≤(1000000*(K+1)*M^5)*M^11 := Nat.mul_le_mul_right _ hr
      _=_ := by ring
  have r12 : R*M^12≤1000000*(K+1)*M^17 := by
    calc
      _≤(1000000*(K+1)*M^5)*M^12 := Nat.mul_le_mul_right _ hr
      _=_ := by ring
  have r13 : R*M^13≤1000000*(K+1)*M^18 := by
    calc
      _≤(1000000*(K+1)*M^5)*M^13 := Nat.mul_le_mul_right _ hr
      _=_ := by ring
  have r14 : R*M^14≤1000000*(K+1)*M^19 := by
    calc
      _≤(1000000*(K+1)*M^5)*M^14 := Nat.mul_le_mul_right _ hr
      _=_ := by ring
  have r15 : R*M^15≤1000000*(K+1)*M^20 := by
    calc
      _≤(1000000*(K+1)*M^5)*M^15 := Nat.mul_le_mul_right _ hr
      _=_ := by ring
  have r16 : R*M^16≤1000000*(K+1)*M^21 := by
    calc
      _≤(1000000*(K+1)*M^5)*M^16 := Nat.mul_le_mul_right _ hr
      _=_ := by ring
  have r17 : R*M^17≤1000000*(K+1)*M^22 := by
    calc
      _≤(1000000*(K+1)*M^5)*M^17 := Nat.mul_le_mul_right _ hr
      _=_ := by ring
  have r18 : R*M^18≤1000000*(K+1)*M^23 := by
    calc
      _≤(1000000*(K+1)*M^5)*M^18 := Nat.mul_le_mul_right _ hr
      _=_ := by ring
  have r19 : R*M^19≤1000000*(K+1)*M^24 := by
    calc
      _≤(1000000*(K+1)*M^5)*M^19 := Nat.mul_le_mul_right _ hr
      _=_ := by ring
  have r20 : R*M^20≤1000000*(K+1)*M^25 := by
    calc
      _≤(1000000*(K+1)*M^5)*M^20 := Nat.mul_le_mul_right _ hr
      _=_ := by ring
  have r21 : R*M^21≤1000000*(K+1)*M^26 := by
    calc
      _≤(1000000*(K+1)*M^5)*M^21 := Nat.mul_le_mul_right _ hr
      _=_ := by ring
  have r22 : R*M^22≤1000000*(K+1)*M^27 := by
    calc
      _≤(1000000*(K+1)*M^5)*M^22 := Nat.mul_le_mul_right _ hr
      _=_ := by ring
  have r23 : R*M^23≤1000000*(K+1)*M^28 := by
    calc
      _≤(1000000*(K+1)*M^5)*M^23 := Nat.mul_le_mul_right _ hr
      _=_ := by ring
  have r24 : R*M^24≤1000000*(K+1)*M^29 := by
    calc
      _≤(1000000*(K+1)*M^5)*M^24 := Nat.mul_le_mul_right _ hr
      _=_ := by ring
  have h0 : M^0≤M^60 := Nat.pow_le_pow_right hM (by decide)
  have p0:=Nat.mul_le_mul_left K h0
  have h1 : M^1≤M^60 := Nat.pow_le_pow_right hM (by decide)
  have p1:=Nat.mul_le_mul_left K h1
  have h2 : M^2≤M^60 := Nat.pow_le_pow_right hM (by decide)
  have p2:=Nat.mul_le_mul_left K h2
  have h3 : M^3≤M^60 := Nat.pow_le_pow_right hM (by decide)
  have p3:=Nat.mul_le_mul_left K h3
  have h4 : M^4≤M^60 := Nat.pow_le_pow_right hM (by decide)
  have p4:=Nat.mul_le_mul_left K h4
  have h5 : M^5≤M^60 := Nat.pow_le_pow_right hM (by decide)
  have p5:=Nat.mul_le_mul_left K h5
  have h6 : M^6≤M^60 := Nat.pow_le_pow_right hM (by decide)
  have p6:=Nat.mul_le_mul_left K h6
  have h7 : M^7≤M^60 := Nat.pow_le_pow_right hM (by decide)
  have p7:=Nat.mul_le_mul_left K h7
  have h8 : M^8≤M^60 := Nat.pow_le_pow_right hM (by decide)
  have p8:=Nat.mul_le_mul_left K h8
  have h9 : M^9≤M^60 := Nat.pow_le_pow_right hM (by decide)
  have p9:=Nat.mul_le_mul_left K h9
  have h10 : M^10≤M^60 := Nat.pow_le_pow_right hM (by decide)
  have p10:=Nat.mul_le_mul_left K h10
  have h11 : M^11≤M^60 := Nat.pow_le_pow_right hM (by decide)
  have p11:=Nat.mul_le_mul_left K h11
  have h12 : M^12≤M^60 := Nat.pow_le_pow_right hM (by decide)
  have p12:=Nat.mul_le_mul_left K h12
  have h13 : M^13≤M^60 := Nat.pow_le_pow_right hM (by decide)
  have p13:=Nat.mul_le_mul_left K h13
  have h14 : M^14≤M^60 := Nat.pow_le_pow_right hM (by decide)
  have p14:=Nat.mul_le_mul_left K h14
  have h15 : M^15≤M^60 := Nat.pow_le_pow_right hM (by decide)
  have p15:=Nat.mul_le_mul_left K h15
  have h16 : M^16≤M^60 := Nat.pow_le_pow_right hM (by decide)
  have p16:=Nat.mul_le_mul_left K h16
  have h17 : M^17≤M^60 := Nat.pow_le_pow_right hM (by decide)
  have p17:=Nat.mul_le_mul_left K h17
  have h18 : M^18≤M^60 := Nat.pow_le_pow_right hM (by decide)
  have p18:=Nat.mul_le_mul_left K h18
  have h19 : M^19≤M^60 := Nat.pow_le_pow_right hM (by decide)
  have p19:=Nat.mul_le_mul_left K h19
  have h20 : M^20≤M^60 := Nat.pow_le_pow_right hM (by decide)
  have p20:=Nat.mul_le_mul_left K h20
  have h21 : M^21≤M^60 := Nat.pow_le_pow_right hM (by decide)
  have p21:=Nat.mul_le_mul_left K h21
  have h22 : M^22≤M^60 := Nat.pow_le_pow_right hM (by decide)
  have p22:=Nat.mul_le_mul_left K h22
  have h23 : M^23≤M^60 := Nat.pow_le_pow_right hM (by decide)
  have p23:=Nat.mul_le_mul_left K h23
  have h24 : M^24≤M^60 := Nat.pow_le_pow_right hM (by decide)
  have p24:=Nat.mul_le_mul_left K h24
  have h25 : M^25≤M^60 := Nat.pow_le_pow_right hM (by decide)
  have p25:=Nat.mul_le_mul_left K h25
  have h26 : M^26≤M^60 := Nat.pow_le_pow_right hM (by decide)
  have p26:=Nat.mul_le_mul_left K h26
  have h27 : M^27≤M^60 := Nat.pow_le_pow_right hM (by decide)
  have p27:=Nat.mul_le_mul_left K h27
  have h28 : M^28≤M^60 := Nat.pow_le_pow_right hM (by decide)
  have p28:=Nat.mul_le_mul_left K h28
  have h29 : M^29≤M^60 := Nat.pow_le_pow_right hM (by decide)
  have p29:=Nat.mul_le_mul_left K h29
  have h30 : M^30≤M^60 := Nat.pow_le_pow_right hM (by decide)
  have p30:=Nat.mul_le_mul_left K h30
  have h31 : M^31≤M^60 := Nat.pow_le_pow_right hM (by decide)
  have p31:=Nat.mul_le_mul_left K h31
  have h32 : M^32≤M^60 := Nat.pow_le_pow_right hM (by decide)
  have p32:=Nat.mul_le_mul_left K h32
  have h33 : M^33≤M^60 := Nat.pow_le_pow_right hM (by decide)
  have p33:=Nat.mul_le_mul_left K h33
  have h34 : M^34≤M^60 := Nat.pow_le_pow_right hM (by decide)
  have p34:=Nat.mul_le_mul_left K h34
  have h35 : M^35≤M^60 := Nat.pow_le_pow_right hM (by decide)
  have p35:=Nat.mul_le_mul_left K h35
  have h36 : M^36≤M^60 := Nat.pow_le_pow_right hM (by decide)
  have p36:=Nat.mul_le_mul_left K h36
  have h37 : M^37≤M^60 := Nat.pow_le_pow_right hM (by decide)
  have p37:=Nat.mul_le_mul_left K h37
  have h38 : M^38≤M^60 := Nat.pow_le_pow_right hM (by decide)
  have p38:=Nat.mul_le_mul_left K h38
  have h39 : M^39≤M^60 := Nat.pow_le_pow_right hM (by decide)
  have p39:=Nat.mul_le_mul_left K h39
  have h40 : M^40≤M^60 := Nat.pow_le_pow_right hM (by decide)
  have p40:=Nat.mul_le_mul_left K h40
  have h41 : M^41≤M^60 := Nat.pow_le_pow_right hM (by decide)
  have p41:=Nat.mul_le_mul_left K h41
  have h42 : M^42≤M^60 := Nat.pow_le_pow_right hM (by decide)
  have p42:=Nat.mul_le_mul_left K h42
  have h43 : M^43≤M^60 := Nat.pow_le_pow_right hM (by decide)
  have p43:=Nat.mul_le_mul_left K h43
  have h44 : M^44≤M^60 := Nat.pow_le_pow_right hM (by decide)
  have p44:=Nat.mul_le_mul_left K h44
  have h45 : M^45≤M^60 := Nat.pow_le_pow_right hM (by decide)
  have p45:=Nat.mul_le_mul_left K h45
  have h46 : M^46≤M^60 := Nat.pow_le_pow_right hM (by decide)
  have p46:=Nat.mul_le_mul_left K h46
  have h47 : M^47≤M^60 := Nat.pow_le_pow_right hM (by decide)
  have p47:=Nat.mul_le_mul_left K h47
  have h48 : M^48≤M^60 := Nat.pow_le_pow_right hM (by decide)
  have p48:=Nat.mul_le_mul_left K h48
  have h49 : M^49≤M^60 := Nat.pow_le_pow_right hM (by decide)
  have p49:=Nat.mul_le_mul_left K h49
  have h50 : M^50≤M^60 := Nat.pow_le_pow_right hM (by decide)
  have p50:=Nat.mul_le_mul_left K h50
  have h51 : M^51≤M^60 := Nat.pow_le_pow_right hM (by decide)
  have p51:=Nat.mul_le_mul_left K h51
  have h52 : M^52≤M^60 := Nat.pow_le_pow_right hM (by decide)
  have p52:=Nat.mul_le_mul_left K h52
  have h53 : M^53≤M^60 := Nat.pow_le_pow_right hM (by decide)
  have p53:=Nat.mul_le_mul_left K h53
  have h54 : M^54≤M^60 := Nat.pow_le_pow_right hM (by decide)
  have p54:=Nat.mul_le_mul_left K h54
  have h55 : M^55≤M^60 := Nat.pow_le_pow_right hM (by decide)
  have p55:=Nat.mul_le_mul_left K h55
  have h56 : M^56≤M^60 := Nat.pow_le_pow_right hM (by decide)
  have p56:=Nat.mul_le_mul_left K h56
  have h57 : M^57≤M^60 := Nat.pow_le_pow_right hM (by decide)
  have p57:=Nat.mul_le_mul_left K h57
  have h58 : M^58≤M^60 := Nat.pow_le_pow_right hM (by decide)
  have p58:=Nat.mul_le_mul_left K h58
  have h59 : M^59≤M^60 := Nat.pow_le_pow_right hM (by decide)
  have p59:=Nat.mul_le_mul_left K h59
  have h60 : M^60≤M^60 := Nat.pow_le_pow_right hM (by decide)
  have p60:=Nat.mul_le_mul_left K h60
  ring_nf at r0 r1 r2 r3 r4 r5 r6 r7 r8 r9 r10 r11 r12 r13 r14 r15 r16 r17 r18 r19 r20 r21 r22 r23 r24 p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 p32 p33 p34 p35 p36 p37 p38 p39 p40 p41 p42 p43 p44 p45 p46 p47 p48 p49 p50 p51 p52 p53 p54 p55 p56 p57 p58 p59 p60 h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22 h23 h24 h25 h26 h27 h28 h29 h30 h31 h32 h33 h34 h35 h36 h37 h38 h39 h40 h41 h42 h43 h44 h45 h46 h47 h48 h49 h50 h51 h52 h53 h54 h55 h56 h57 h58 h59 h60 ⊢

  omega

theorem selected_paths_polynomial_eval20 {n : Nat} (G : EGraph n) (s : State n)
    (hs : s.length≤3*n) (he : G.edges.length≤n*n) :
    BoundedRun geometryProgram20 [edgesVal G,stateVal s,.nat n] selectedPathsBody20
      (listVal ((SmallDiameterColoring.C65.Geometry17.selectedPaths G s).map routeVal20))
      (1000000000000000000000000000000000000000000000000000000000000000000000000*193*
        (n+s.length+G.edges.length+100)^60) := by
  obtain ⟨t,ev,bt⟩:=selected_paths_closed_eval20 G s hs he
  have mono:=paths_budget_mono20 geometryProgram20 n s.length G.edges.length
    (n+s.length+G.edges.length+100) (by omega) (by omega) (by omega)
  have uniform:=paths_budget_uniform20 geometryProgram20 (n+s.length+G.edges.length+100) (by omega)
  refine ⟨t,ev,bt.trans (mono.trans ?_)⟩
  simpa only [geometry_program_length20] using uniform

end SmallDiameterColoring.D3C65.GeometryRAM20
