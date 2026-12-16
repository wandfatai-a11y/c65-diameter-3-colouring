import SmallDiameterColoring.C65OrdinaryThresholdBounds20
import SmallDiameterColoring.C65OrdinaryParameterCatalog20

namespace SmallDiameterColoring.D3C65.Ordinary20
open Exec Preliminary18 Parameters18 SIM14 SIM14.Propagation
set_option maxRecDepth 12000
set_option maxHeartbeats 2000000

theorem delta_eq20 (m : Nat) : delta18 m=(m+q18 m-1)/q18 m := rfl
theorem long_eq20 (m : Nat) : longThreshold18 m=(m*ell18 m+q18 m-1)/q18 m := rfl

attribute [local irreducible] q18 ell18 sqrtLoopTime20 computedSelectorTime20 ellTime20 qTime20 deltaTime20 longTime20 selectorTime20

theorem threshold_size_bounds20 (m : Nat) :
    (delta18 m).size≤100*(m+10)^2 ∧ (longThreshold18 m).size≤100*(m+10)^2 := by
  have h := parameter_sizes20 m
  have hsum : m+q18 m≤100*(m+10)^2 := by nlinarith [h.2.2.1]
  have htsum : m*ell18 m+q18 m≤100*(m+10)^2 := by nlinarith [h.1,h.2.2.1]
  have d : delta18 m≤100*(m+10)^2 := by
    rw [delta_eq20]
    exact (Nat.div_le_self _ _).trans (by omega)
  have e : longThreshold18 m≤100*(m+10)^2 := by
    rw [long_eq20]
    exact (Nat.div_le_self _ _).trans (by omega)
  have sd : (delta18 m).size≤delta18 m := Nat.size_le.mpr Nat.lt_two_pow_self
  have se : (longThreshold18 m).size≤longThreshold18 m := Nat.size_le.mpr Nat.lt_two_pow_self
  exact ⟨sd.trans d,se.trans e⟩

theorem computed_selector_time_polynomial20 (P : Program) (n L edges m : Nat)
    (hL : L≤3*n) (he : edges≤n*n) (hm : m≤n) :
    computedSelectorTime20 P n L edges m≤(10:Nat)^96*(P.length+1)^2*(n+20)^40 := by
  let Q := (P.length+1)^2*(n+20)^40
  have positive : 1≤n+20 := by omega
  have powers (a b : Nat) (h : a≤b) : (n+20)^a≤(n+20)^b := Nat.pow_le_pow_right positive h
  have square : P.length+1≤(P.length+1)^2 := by nlinarith
  have oneQ : 1≤Q := by dsimp [Q];have := Nat.one_le_pow 40 (n+20) positive;nlinarith
  have pQ : P.length≤Q := by
    have h := Nat.le_mul_of_pos_right ((P.length+1)^2) (Nat.one_le_pow 40 (n+20) positive)
    dsimp [Q]
    omega
  have thresholds := thresholds_time_polynomial20 P m
  have smallBase : (m+10)^18≤(n+20)^40 :=
    (Nat.pow_le_pow_left (by omega : m+10≤n+20) 18).trans (powers 18 40 (by decide))
  have parameterQ : (P.length+1)*(m+10)^18≤Q := Nat.mul_le_mul square smallBase
  have d : deltaTime20 P m≤10000000000000*Q := by
    apply thresholds.2.2.1.trans
    simpa only [Nat.mul_assoc] using Nat.mul_le_mul_left 10000000000000 parameterQ
  have e : longTime20 P m≤10000000000000*Q := by
    apply thresholds.2.2.2.trans
    simpa only [Nat.mul_assoc] using Nat.mul_le_mul_left 10000000000000 parameterQ
  have measure : muTime P n≤1000000*Q := by
    apply (muTime_polynomial P n).trans
    simpa only [Q,Nat.mul_assoc] using Nat.mul_le_mul_left 1000000
      (Nat.mul_le_mul square ((Nat.pow_le_pow_left (by omega : n+5≤n+20) 5).trans (powers 5 40 (by decide))))
  have sizes := threshold_size_bounds20 m
  have base : n+(delta18 m).size+(longThreshold18 m).size+10≤201*(n+20)^2 := by
    have mono : (m+10)^2≤(n+20)^2 := Nat.pow_le_pow_left (by omega) 2
    nlinarith
  have selected := selector_time_polynomial20 P n L edges (delta18 m) (longThreshold18 m) hL he
  have selectedBase : (n+(delta18 m).size+(longThreshold18 m).size+10)^20≤201^20*(n+20)^40 := by
    apply (Nat.pow_le_pow_left base 20).trans
    exact le_of_eq (by rw [mul_pow,←pow_mul])
  have selectedQ : selectorTime20 P n L edges (delta18 m) (longThreshold18 m)≤(10:Nat)^95*Q := by
    apply selected.trans
    calc
      _≤(10:Nat)^42*(P.length+1)^2*(201^20*(n+20)^40) := Nat.mul_le_mul_left _ selectedBase
      _≤(10:Nat)^95*Q := by
        have coeff : (10:Nat)^42*201^20≤(10:Nat)^95 := by norm_num
        calc
          _=((10:Nat)^42*201^20)*Q := by
            change (10:Nat)^42*(P.length+1)^2*(201^20*(n+20)^40)=
              ((10:Nat)^42*201^20)*((P.length+1)^2*(n+20)^40)
            exact mul_mul_mul_comm _ _ _ _
          _≤(10:Nat)^95*Q := Nat.mul_le_mul_right Q coeff
  have result : computedSelectorTime20 P n L edges m≤(10:Nat)^96*Q := by
    unfold computedSelectorTime20
    change muTime P n+deltaTime20 P m+longTime20 P m+selectorTime20 P n L edges (delta18 m) (longThreshold18 m)+4*P.length+46≤_
    change muTime P n≤1000000*Q at measure
    change deltaTime20 P m≤10000000000000*Q at d
    change longTime20 P m≤10000000000000*Q at e
    omega
  simpa only [Q,Nat.mul_assoc] using result

theorem computed_selector_closed_polynomial_eval20 {n : Nat} (G : EGraph n) (s : State n)
    (hs : s.length≤3*n) (he : G.edges.length≤n*n) :
    BoundedRun parameterProgram20 [edgesVal G,stateVal s,.nat n] computedSelectorBody20
      (choiceOptionVal20 (select18 G s)) ((10:Nat)^96*(parameterProgram20.length+1)^2*(n+20)^40) := by
  obtain ⟨t,run,bound⟩ := parameterized_selector_closed_eval20 G s hs he
  have measure : mu s≤n := by
    unfold mu
    exact List.countP_le_length.trans (by simp)
  exact ⟨t,run,bound.trans (computed_selector_time_polynomial20 _ _ _ _ _ hs he measure)⟩

end SmallDiameterColoring.D3C65.Ordinary20
