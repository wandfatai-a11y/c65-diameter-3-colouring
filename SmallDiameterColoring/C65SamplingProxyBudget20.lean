import SmallDiameterColoring.C65SamplingWholeSource20
import SmallDiameterColoring.C65SamplingChooseBudget20
import SmallDiameterColoring.C65ConcreteMacroCosts19

namespace SmallDiameterColoring.D3C65.SamplingRAM20
open Exec D3 SamplingCost19 Parameters18 Controller18 Solver18
set_option maxHeartbeats 1000000
set_option maxRecDepth 12000

theorem proxy_additive_budget20 {n p : Nat} (G : EGraph n) (s : State n) (hp:0<p) (j C B : Nat)
    (hc:(chooseSeedC20 G s hp j).2≤C) (hb:∀seed,(seedFamily20 G s hp j seed).2≤B) :
    (sampleForestC20 G s hp j).2≤(sampleForestC19 G s hp j).2+C+B+2 := by
  unfold sampleForestC20 sampleForestC19
  dsimp only
  rw [choose_seed_value20]
  cases winner:(chooseSeed19 G s hp j).1 with
  | none =>dsimp only;omega
  | some seed =>
    dsimp only
    rw [seed_family_rows_value20]
    have family:=hb seed
    omega

def proxyOverhead20 : Nat :=13*(preludeConstant19+30)

theorem proxy_polynomial_additive20 {n p : Nat} (G : EGraph n) (s : State n) (hp:0<p)
    (j N : Nat) (hn:n≤N) (hl:s.length≤3*N) (he:G.edges.length≤N*N) (hpN:p≤2*N) (hjN:j≤2*N) :
    (sampleForestC20 G s hp j).2≤(sampleForestC19 G s hp j).2+proxyOverhead20*(N+100)^50 := by
  have choose:=choose_seed_physical_budget20 G s hp j N hn hl he hpN hjN
  have family:=fun seed=>seed_family_physical_budget20 G s hp j seed N hn hl he hpN hjN
  have raw:=proxy_additive_budget20 G s hp j _ _ choose family
  have powMono:(N+100)^48≤(N+100)^50 := Nat.pow_le_pow_right (by omega) (by decide)
  have familyMono:=Nat.mul_le_mul_left (preludeConstant19+10) powMono
  have positive:1≤(N+100)^50 :=Nat.one_le_pow _ _ (by omega)
  have bound : 10*(preludeConstant19+30)*(N+100)^50+(preludeConstant19+10)*(N+100)^48+2≤
      proxyOverhead20*(N+100)^50 := by
    unfold proxyOverhead20
    nlinarith
  omega

theorem additive_to_events20 (c d x y v : Nat) (xy:x≤y) (hv:1≤v) :
    c*x*v+d*y≤(c+d)*y*v := by
  have first:=Nat.mul_le_mul_right v (Nat.mul_le_mul_left c xy)
  have second:=Nat.mul_le_mul_left (d*y) hv
  simp only [Nat.mul_one] at second
  calc
    c*x*v+d*y≤c*y*v+d*y*v:=Nat.add_le_add first second
    _=(c+d)*y*v:=by ring

/-- Proxy20 is compared to the *actual* source19 observer, rather than equated to it. -/
theorem reachable_proxy_direct_events20 {initial : Problem18} (hp:Admissible18 initial)
    {fuel : Nat} {p : Problem18} (reachable:Reachable18 initial fuel p)
    (large:largeCheck18 p.measure=true) (selected:Preliminary18.select18 p.graph p.state=none) :
    (sampleForestC20 p.graph p.state
      (show 0<primeValue18 p.measure from
        lt_trans (quantitative18 _ large).positive (quantitative18 _ large).primeLower)
      (cutoff18 p.measure)).2≤
      (compositionConstant19+proxyOverhead20)*(inputSize18 initial+100)^50*directEvents18 p := by
  have q:=quantitative18 p.measure large
  have sizes:=reachable_input_size_bounds18 hp reachable
  have prime:=q.primeUpper.trans (Nat.mul_le_mul_left 2 ((D2.mu_le_vertices p.state).trans sizes.1))
  have cutoff:=q.cutoffBound.trans prime
  have additive:=proxy_polynomial_additive20 p.graph p.state
    (show 0<primeValue18 p.measure from lt_trans q.positive q.primeLower)
    (cutoff18 p.measure) (inputSize18 initial) sizes.1 sizes.2.1 sizes.2.2 prime cutoff
  have old:=reachable_sampler_direct_events19 hp reachable large selected
  have power:(inputSize18 initial+100)^48≤(inputSize18 initial+100)^50 :=
    Nat.pow_le_pow_right (by omega) (by decide)
  have events:1≤directEvents18 p := by
    simp only [directEvents18,large,selected,↓reduceIte]
    split <;> omega
  exact additive.trans ((Nat.add_le_add_right old _).trans
    (additive_to_events20 compositionConstant19 proxyOverhead20 _ _ _ power events))

end SmallDiameterColoring.D3C65.SamplingRAM20
