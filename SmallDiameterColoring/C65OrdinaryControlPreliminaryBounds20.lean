import SmallDiameterColoring.C65OrdinaryControlPreliminary20

namespace SmallDiameterColoring.D3C65.OrdinaryControl20
open Exec Solver18 Ordinary20 SIM14 SIM14.Propagation SIM14.Arithmetic SIM14.Family15
open SamplingCost19 GeometryRAM20
set_option maxRecDepth 2000
set_option maxHeartbeats 2000000

theorem native_edge_time_polynomial20 (P : Program) (n edges : Nat) (he : edges≤n*n) :
    edgeFactor20 P n*edgeBudget19 n edges+2*scalarCeiling (n+3)+3*P.length+1000≤
      1000000000000*(P.length+1)^2*(n+20)^8 := by
  have edge : edgeBudget19 n edges≤edgeBudget19 n (n*n) := by unfold edgeBudget19;gcongr
  apply (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right
    (Nat.mul_le_mul_left (edgeFactor20 P n) edge) (2*scalarCeiling (n+3))) (3*P.length)) 1000).trans
  unfold edgeFactor20 edgeBudget19 memFactor eqBudget scalarCeiling pairFee19 bitTariff19 indexBits19
  generalize P.length=K
  ring_nf
  omega

attribute [local irreducible] nativeEqualityTime20 nativePreliminaryTime20 preliminaryTrialCoefficient20

theorem native_equality_time_polynomial20 (P : Program) (n edges : Nat) (he : edges≤n*n) :
    nativeEqualityTime20 P n edges≤(10:Nat)^96*(P.length+1)^2*(n+20)^40 := by
  let Q := (P.length+1)^2*(n+20)^40
  have square : P.length+1≤(P.length+1)^2 := by nlinarith
  have positive : 1≤n+20 := by omega
  have smaller : (P.length+1)*(n+10)^36≤Q := Nat.mul_le_mul square
    ((Nat.pow_le_pow_left (by omega : n+10≤n+20) 36).trans (Nat.pow_le_pow_right positive (by decide : 36≤40)))
  have core : (P.length+1)*(10:Nat)^95*(n+10)^36≤(10:Nat)^95*Q := by
    rw [Nat.mul_comm (P.length+1) ((10:Nat)^95),Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ smaller
  have rest : edgeFactor20 P n*edgeBudget19 n edges+2*scalarCeiling (n+3)+3*P.length+1000≤1000000000000*Q := by
    apply (native_edge_time_polynomial20 P n edges he).trans
    calc
      _=1000000000000*((P.length+1)^2*(n+20)^8) := Nat.mul_assoc _ _ _
      _≤1000000000000*Q := Nat.mul_le_mul_left 1000000000000
        (Nat.mul_le_mul_left ((P.length+1)^2) (Nat.pow_le_pow_right positive (by decide : 8≤40)))
  have result : nativeEqualityTime20 P n edges≤(10:Nat)^96*Q := by
    unfold nativeEqualityTime20
    have h := Nat.add_le_add core rest
    omega
  calc
    _≤(10:Nat)^96*Q := result
    _=(10:Nat)^96*(P.length+1)^2*(n+20)^40 := (Nat.mul_assoc _ _ _).symm

def nativePreliminaryCoefficient20 : Nat := preliminaryTrialCoefficient20+(10:Nat)^96+100000

theorem native_preliminary_time_polynomial20 (P : Program) (n edges : Nat) (he : edges≤n*n) :
    nativePreliminaryTime20 P n edges≤nativePreliminaryCoefficient20*(P.length+1)^2*(n+20)^40 := by
  let Q := (P.length+1)^2*(n+20)^40
  have square : P.length+1≤(P.length+1)^2 := by nlinarith
  have one : 1≤(n+20)^40 := Nat.one_le_pow _ _ (by omega)
  have oneQ : 1≤Q := by
    have prod := Nat.mul_le_mul (show 1≤(P.length+1)^2 by nlinarith) one
    exact prod
  have pQ : P.length≤Q := by
    have h := square.trans (Nat.le_mul_of_pos_right ((P.length+1)^2) one)
    dsimp [Q]
    omega
  have base : (P.length+1)*(n+20)^40≤Q := Nat.mul_le_mul_right _ square
  have frontBound : (P.length+1)*preliminaryTrialCoefficient20*(n+20)^40≤preliminaryTrialCoefficient20*Q := by
    rw [Nat.mul_comm (P.length+1) preliminaryTrialCoefficient20,Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ base
  have equality : nativeEqualityTime20 P n edges≤(10:Nat)^96*Q := by
    have bound := native_equality_time_polynomial20 P n edges he
    rw [Nat.mul_assoc ((10:Nat)^96) ((P.length+1)^2) ((n+20)^40)] at bound
    exact bound
  have loops : 25*loopFactor P 15+appendTime P 6+9*P.length+10000≤100000*Q := by
    unfold loopFactor appendTime
    omega
  have result : nativePreliminaryTime20 P n edges≤nativePreliminaryCoefficient20*Q := by
    unfold nativePreliminaryTime20 nativePreliminaryCoefficient20
    have sum := Nat.add_le_add (Nat.add_le_add frontBound equality) loops
    rw [Nat.add_mul (preliminaryTrialCoefficient20+(10:Nat)^96) 100000 Q,
      Nat.add_mul preliminaryTrialCoefficient20 ((10:Nat)^96) Q]
    omega
  calc
    _≤nativePreliminaryCoefficient20*Q := result
    _=nativePreliminaryCoefficient20*(P.length+1)^2*(n+20)^40 := (Nat.mul_assoc _ _ _).symm

theorem native_preliminary_polynomial_execution20 (P : Program) (code : NativePreliminaryCode20 P)
    (p : Problem18) (canonical : Ordinary19.Canonical19 p) :
    BoundedRun P [edgesVal p.graph,stateVal p.state,.nat p.vertices] nativePreliminaryBody20
      (nativePreliminaryOptionVal20 p)
      (nativePreliminaryCoefficient20*(P.length+1)^2*(p.vertices+20)^40) := by
  obtain ⟨t,run,bound⟩ := native_preliminary_execution20 P code p canonical
  exact ⟨t,run,bound.trans (native_preliminary_time_polynomial20 P _ _ canonical.2)⟩

end SmallDiameterColoring.D3C65.OrdinaryControl20
