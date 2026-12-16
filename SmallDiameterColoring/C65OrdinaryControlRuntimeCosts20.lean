import SmallDiameterColoring.C65OrdinaryControlAuxCosts20
import SmallDiameterColoring.C65OrdinaryControlCounts20
import SmallDiameterColoring.C65OrdinaryNodeCosts20

namespace SmallDiameterColoring.D3C65.OrdinaryControl20
open Exec SIM14 Solver18 Ordinary19
set_option maxRecDepth 12000
set_option maxHeartbeats 1000000

def runtimeScale20 (P : Program) (N : Nat) : Nat :=(P.length+1)^2*(N+100)^170

def auxiliaryCoefficient20 : Nat :=rejectCoefficient20+1000000+2*scanCoefficient20

def runtimeCoefficient20 : Nat :=nodeEventCoefficient20+auxiliaryCoefficient20+Ordinary20.leafOutputCoefficient20+1

def runtimeK20 (P : Program) (initial : Problem18) : Nat :=runtimeCoefficient20*runtimeScale20 P (inputSize18 initial)

private theorem runtime_regroup20 (a b c d : Nat) :a*b*c*d=a*(b*c)*d:=by ring
private theorem runtime_two_products20 (a b X Y : Nat) :a*X*Y+b*X*Y=(a+b)*X*Y:=by ring
private theorem runtime_three_products20 (a b c X Y : Nat) :a*X*Y+b*X*Y+c*X*Y=(a+b+c)*X*Y:=by ring
private theorem runtime_two_coeff20 (a b c : Nat) :a+b≤a+b+c+1:=by omega
private theorem runtime_three_coeff20 (a b c : Nat) :a+b+c≤a+b+c+1:=by omega

private theorem runtime_drop_extra20 (R O F B : Nat) (h:R+O+(0+1)*F≤B) :R+O≤B:=by
  simp only [Nat.zero_add,Nat.one_mul] at h
  omega
private theorem runtime_expanding_order20 (R N O F : Nat) :R+N+O+F=N+(R+O+F):=by omega
private theorem runtime_terminal_order20 (R N O L : Nat) :R+N+O+L=(N+(R+O))+L:=by omega

theorem reachable_fuel_input20 {initial : Problem18} {fuel : Nat} {p : Problem18}
    (reachable:Reachable18 initial fuel p) :fuel≤ inputSize18 initial+1 :=by
  have fuelBound:fuel≤ initial.measure+1 :=by
    induction reachable with
    | root =>exact Nat.le_refl _
    | child k p bs b previous rejected computed member ih =>omega
  have measure:initial.measure≤ inputSize18 initial :=by
    have vertices:=D2.mu_le_vertices initial.state
    unfold inputSize18
    change mu initial.state≤_
    omega
  omega

theorem promote_runtime_scale20 (P : Program) (N k c F : Nat) (hk:k≤170)
    (bound:F≤c*(P.length+1)*(N+100)^k) :F≤c*runtimeScale20 P N :=by
  have code:P.length+1≤(P.length+1)^2:=Nat.le_self_pow (by decide:(2:Nat)≠0) _
  have power:(N+100)^k≤(N+100)^170:=Nat.pow_le_pow_right (by omega) hk
  have scaled:=Nat.mul_le_mul_left c (Nat.mul_le_mul code power)
  exact bound.trans (by simpa only [runtimeScale20,Nat.mul_assoc] using scaled)

theorem reachable_auxiliary_bounds20 {initial : Problem18} (hp:Admissible18 initial)
    {fuel : Nat} {p : Problem18} (reachable:Reachable18 initial fuel p) (P : Program) :
    rejectFee20 P p≤rejectCoefficient20*runtimeScale20 P (inputSize18 initial) ∧
    solveOverhead20 P fuel≤1000000*runtimeScale20 P (inputSize18 initial) ∧
    scanFee20 P p.vertices≤scanCoefficient20*runtimeScale20 P (inputSize18 initial) :=by
  have sizes:=reachable_input_size_bounds18 hp reachable
  exact ⟨promote_runtime_scale20 P _ 18 _ _ (by decide) (reject_fee_polynomial20 P p _ sizes.1 sizes.2.1),
    promote_runtime_scale20 P _ 3 _ _ (by decide) (solve_overhead_polynomial20 P fuel _ (reachable_fuel_input20 reachable)),
    promote_runtime_scale20 P _ 8 _ _ (by decide) (scan_fee_polynomial20 P p.vertices _ sizes.1)⟩

theorem auxiliary_charge_price20 (r o f A R O F E len : Nat)
    (hr:R≤r*A) (ho:O≤o*A) (hf:F≤f*A) (he:1≤E) (hlen:len≤E) :
    R+O+(len+1)*F≤(r+o+2*f)*A*E^4 :=by
  have length:len+1≤2*E:=by omega
  have frames:=Nat.mul_le_mul length hf
  have old:=Nat.mul_le_mul_left (r*A+o*A) he
  simp only [Nat.mul_one] at old
  have powered:E≤E^4 :=by
    simpa only [pow_one] using Nat.pow_le_pow_right (show 0<E by omega) (show 1≤4 by decide)
  calc
    R+O+(len+1)*F≤(r*A+o*A)+(2*E)*(f*A):=Nat.add_le_add (Nat.add_le_add hr ho) frames
    _≤(r*A+o*A)*E+(2*E)*(f*A):=Nat.add_le_add_right old _
    _=(r+o+2*f)*A*E:=by ring
    _≤(r+o+2*f)*A*E^4:=Nat.mul_le_mul_left _ powered

theorem reachable_auxiliary_charge20 {initial : Problem18} (hp:Admissible18 initial)
    {fuel : Nat} {p : Problem18} (reachable:Reachable18 initial fuel p) (P : Program)
    (bs : List (NativeBranch20 p)) (computed:nativeExpansion20 p=some bs) :
    rejectFee20 P p+solveOverhead20 P fuel+(bs.length+1)*scanFee20 P p.vertices≤
      auxiliaryCoefficient20*runtimeScale20 P (inputSize18 initial)*(directEvents18 p)^4 :=by
  have bounds:=reachable_auxiliary_bounds20 hp reachable P
  exact auxiliary_charge_price20 _ _ _ _ _ _ _ _ _ bounds.1 bounds.2.1 bounds.2.2
    (native_direct_events_positive20 p) (native_children_direct_count20 p bs computed)

theorem expanding_charge_event_bound20 {initial : Problem18} (hp:Admissible18 initial)
    (canonical:Canonical19 initial) {fuel : Nat} {p : Problem18}
    (reachable:Reachable18 initial fuel p) (P : Program)
    (bs : List (NativeBranch20 p)) (computed:nativeExpansion20 p=some bs) :
    expandingCharge20 P (nodeTariff20 P) fuel p bs≤runtimeK20 P initial*(directEvents18 p)^4 :=by
  have node0:=node_tariff_event_bound20 hp canonical reachable P
  have node:nodeTariff20 P p≤nodeEventCoefficient20*runtimeScale20 P (inputSize18 initial)*(directEvents18 p)^4 :=
    node0.trans (le_of_eq (runtime_regroup20 _ _ _ _))
  have aux:=reachable_auxiliary_charge20 hp reachable P bs computed
  have total:=Nat.add_le_add node aux
  have coefficient:nodeEventCoefficient20+auxiliaryCoefficient20≤runtimeCoefficient20 :=
    runtime_two_coeff20 _ _ _
  have scaled:=Nat.mul_le_mul_right ((directEvents18 p)^4)
    (Nat.mul_le_mul_right (runtimeScale20 P (inputSize18 initial)) coefficient)
  apply (le_of_eq ?_).trans (total.trans ?_)
  · exact runtime_expanding_order20 _ _ _ _
  · exact (le_of_eq (runtime_two_products20 _ _ _ _)).trans scaled

theorem reachable_leaf_scale20 {initial : Problem18} (hp:Admissible18 initial)
    {fuel : Nat} {p : Problem18} (reachable:Reachable18 initial fuel p) (P : Program) :
    leafFee20 P p≤Ordinary20.leafOutputCoefficient20*runtimeScale20 P (inputSize18 initial)*(1+3^p.measure)^4 :=by
  have sizes:=reachable_input_size_bounds18 hp reachable
  have leaf:=leaf_fee_polynomial20 P p (inputSize18 initial) sizes.1
  have code:P.length+1≤(P.length+1)^2:=Nat.le_self_pow (by decide:(2:Nat)≠0) _
  have power:(inputSize18 initial+100)^32≤(inputSize18 initial+100)^170:=
    Nat.pow_le_pow_right (by omega) (by decide)
  have scaled:=Nat.mul_le_mul_right ((1+3^p.measure)^4)
    (Nat.mul_le_mul_left Ordinary20.leafOutputCoefficient20 (Nat.mul_le_mul code power))
  exact leaf.trans (by simpa only [runtimeScale20,Nat.mul_assoc] using scaled)

theorem terminal_charge_event_bound20 {initial : Problem18} (hp:Admissible18 initial)
    (canonical:Canonical19 initial) {fuel : Nat} {p : Problem18}
    (reachable:Reachable18 initial fuel p) (P : Program) (computed:nativeExpansion20 p=none) :
    rejectFee20 P p+nodeTariff20 P p+solveOverhead20 P fuel+leafFee20 P p≤
      runtimeK20 P initial*(1+3^p.measure)^4 :=by
  have source:expansion18 p=none:=by rw [←native_expansion_source20,computed];rfl
  have small:=reachable_terminal_small18 hp reachable source
  have event:directEvents18 p=1+3^p.measure:=by simp only [directEvents18,small,Bool.false_eq_true,ite_false]
  have bounds:=reachable_auxiliary_bounds20 hp reachable P
  have extra:=auxiliary_charge_price20 _ _ _ _ _ _ _ _ 0 bounds.1 bounds.2.1 bounds.2.2
    (native_direct_events_positive20 p) (Nat.zero_le _)
  have aux:rejectFee20 P p+solveOverhead20 P fuel≤
      auxiliaryCoefficient20*runtimeScale20 P (inputSize18 initial)*(directEvents18 p)^4:=by
    exact runtime_drop_extra20 _ _ _ _ extra
  have node0:=node_tariff_event_bound20 hp canonical reachable P
  have node:nodeTariff20 P p≤nodeEventCoefficient20*runtimeScale20 P (inputSize18 initial)*(directEvents18 p)^4 :=
    node0.trans (le_of_eq (runtime_regroup20 _ _ _ _))
  have leaf:=reachable_leaf_scale20 hp reachable P
  rw [event] at aux node
  have total:=Nat.add_le_add (Nat.add_le_add node aux) leaf
  have coefficient:nodeEventCoefficient20+auxiliaryCoefficient20+Ordinary20.leafOutputCoefficient20≤runtimeCoefficient20 :=
    runtime_three_coeff20 _ _ _
  have scaled:=Nat.mul_le_mul_right ((1+3^p.measure)^4)
    (Nat.mul_le_mul_right (runtimeScale20 P (inputSize18 initial)) coefficient)
  apply (le_of_eq ?_).trans (total.trans ?_)
  · exact runtime_terminal_order20 _ _ _ _
  · exact (le_of_eq (runtime_three_products20 _ _ _ _ _)).trans scaled

/-- No operational fee remains supplied in this concrete, state-sensitive bound. -/
theorem solve_price_global_bound20 {initial : Problem18} (hp:Admissible18 initial)
    (canonical:Canonical19 initial) (P : Program) {fuel : Nat} {p : Problem18}
    (reachable:Reachable18 initial fuel p) :
    solvePrice20 P (nodeTariff20 P) fuel p≤runtimeK20 P initial*(eventWork18 fuel p)^4 :=by
  apply solve_price_event_accounting20 P (nodeTariff20 P) initial hp (runtimeK20 P initial)
  · intro k p reached computed
    exact terminal_charge_event_bound20 hp canonical reached P computed
  · intro k p reached bs computed
    exact expanding_charge_event_bound20 hp canonical reached P bs computed
  · exact reachable

end SmallDiameterColoring.D3C65.OrdinaryControl20
