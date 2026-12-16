import SmallDiameterColoring.C65GoodSample17
import SmallDiameterColoring.C65PhaseTree18
import Mathlib.Data.Nat.Factorial.Basic

namespace SmallDiameterColoring.D3C65.IntegerWeights18
open Exec D3 Sampling
open SmallDiameterColoring.C65.Geometry17
open scoped BigOperators

def denominator18 (n : Nat) : Nat := n.factorial
def inverseNumerator18 (n d : Nat) : Nat := denominator18 n / d

theorem denominator_pos18 (n : Nat) : 0<denominator18 n := Nat.factorial_pos n

theorem inverse_exact18 {n d : Nat} (hd : 0<d) (bound : d≤n) :
    (inverseNumerator18 n d:ℚ)/(denominator18 n:ℚ)=(d:ℚ)⁻¹ := by
  have dvd : d∣denominator18 n := Nat.dvd_factorial hd bound
  have exactProduct := Nat.div_mul_cancel dvd
  have qProduct : (inverseNumerator18 n d:ℚ)*(d:ℚ)=(denominator18 n:ℚ) := by
    exact_mod_cast exactProduct
  have dn : (d:ℚ)≠0 := by exact_mod_cast Nat.ne_of_gt hd
  have fn : (denominator18 n:ℚ)≠0 := by exact_mod_cast Nat.ne_of_gt (denominator_pos18 n)
  apply (div_eq_iff fn).mpr
  apply (mul_right_cancel₀ dn)
  rw [qProduct]
  field_simp

theorem numerator_le18 (n d : Nat) : inverseNumerator18 n d≤denominator18 n := Nat.div_le_self _ _

theorem denominator_power18 (n : Nat) : denominator18 n≤(n+1)^n :=
  (Nat.factorial_le_pow n).trans (Nat.pow_le_pow_left (by omega : n≤n+1) n)

theorem denominator_binary18 (n : Nat) : denominator18 n≤2^(n*(n+1)) := by
  have base : n+1≤2^(n+1) := (show n+1<2^(n+1) from Nat.lt_two_pow_self).le
  have power := Nat.pow_le_pow_left base n
  exact (denominator_power18 n).trans (by simpa only [←Nat.pow_mul,Nat.mul_comm] using power)

def routeNumerator18 {n : Nat} (G : EGraph n) (s : State n) (r : Route n) : Nat :=
  inverseNumerator18 n (degreeU G s r.a)

theorem degree_bound18 {n : Nat} (G : EGraph n) (s : State n) (v : Fin n) : degreeU G s v≤n := by
  exact (List.countP_le_length).trans (by simp)

theorem route_exact18 {n : Nat} (G : EGraph n) (s : State n) (r : Route n)
    (member : r∈selectedPaths G s) :
    (routeNumerator18 G s r:ℚ)/(denominator18 n:ℚ)=routeWeight G s r := by
  exact inverse_exact18 (by have:=valid_first_degree_two G s r (selected_valid G s r member); omega)
    (degree_bound18 G s r.a)

def massNumerator18 {n : Nat} (G : EGraph n) (s : State n) (P : Finset (Route n)) : Nat :=
  ∑r∈P,routeNumerator18 G s r

theorem mass_exact18 {n : Nat} (G : EGraph n) (s : State n) (P : Finset (Route n))
    (subset : ∀r∈P,r∈selectedPaths G s) :
    (massNumerator18 G s P:ℚ)/(denominator18 n:ℚ)=∑r∈P,routeWeight G s r := by
  simp only [massNumerator18,Nat.cast_sum,Finset.sum_div]
  exact Finset.sum_congr rfl (fun r hr => route_exact18 G s r (subset r hr))

theorem mass_comparison18 {n : Nat} (G : EGraph n) (s : State n) (P Q : Finset (Route n))
    (subP : ∀r∈P,r∈selectedPaths G s) (subQ : ∀r∈Q,r∈selectedPaths G s) :
    massNumerator18 G s P≤massNumerator18 G s Q ↔
      (∑r∈P,routeWeight G s r)≤∑r∈Q,routeWeight G s r := by
  rw [←mass_exact18 G s P subP,←mass_exact18 G s Q subQ]
  rw [div_le_div_iff_of_pos_right (by exact_mod_cast denominator_pos18 n : (0:ℚ)<denominator18 n)]
  exact_mod_cast (Iff.rfl : massNumerator18 G s P≤massNumerator18 G s Q ↔ _)

theorem mass_bound18 {n : Nat} (G : EGraph n) (s : State n) (P : Finset (Route n))
    (subset : ∀r∈P,r∈selectedPaths G s) : massNumerator18 G s P≤n*n*denominator18 n := by
  have count : P.card≤n*n :=
    (Finset.card_le_card (fun r hr => List.mem_toFinset.mpr (subset r hr))).trans
      ((List.toFinset_card_le _).trans (selected_length_bound G s))
  have sum : massNumerator18 G s P≤P.card*denominator18 n := by
    apply (Finset.sum_le_sum (fun r hr => numerator_le18 n (degreeU G s r.a))).trans
    simp only [Finset.sum_const,nsmul_eq_mul]
    exact le_refl _
  exact sum.trans (Nat.mul_le_mul_right _ count)

theorem mass_binary18 {n : Nat} (G : EGraph n) (s : State n) (P : Finset (Route n))
    (subset : ∀r∈P,r∈selectedPaths G s) : massNumerator18 G s P≤2^((n+2)*(n+1)) := by
  have nn : n≤2^(n+1) := (Nat.le_succ n).trans (show n+1<2^(n+1) from Nat.lt_two_pow_self).le
  have pair : n*n≤2^(2*(n+1)) := by
    have h := Nat.mul_le_mul nn nn
    simpa only [←Nat.pow_add,show n+1+(n+1)=2*(n+1) by omega] using h
  have total := Nat.mul_le_mul pair (denominator_binary18 n)
  have exp : 2*(n+1)+n*(n+1)=(n+2)*(n+1) := by ring
  exact (mass_bound18 G s P subset).trans (by simpa only [←Nat.pow_add,exp] using total)

def endpointNumerator18 {n : Nat} (G : EGraph n) (s : State n) (P : Finset (Route n)) (u : Fin n) : Nat :=
  massNumerator18 G s (P.filter fun r => r.v=u ∨ r.w=u)

theorem endpoint_exact18 {n : Nat} (G : EGraph n) (s : State n) (P : Finset (Route n))
    (subset : ∀r∈P,r∈selectedPaths G s) (u : Fin n) :
    (endpointNumerator18 G s P u:ℚ)/(denominator18 n:ℚ)=
      endpointLoad17 P (routeWeight G s) Route.v Route.w u := by
  rw [endpointNumerator18,mass_exact18 G s _ (fun r hr => subset r (Finset.mem_filter.mp hr).1)]
  exact Finset.sum_filter _ _

theorem endpoint_binary18 {n : Nat} (G : EGraph n) (s : State n) (P : Finset (Route n))
    (subset : ∀r∈P,r∈selectedPaths G s) (u : Fin n) :
    endpointNumerator18 G s P u≤2^((n+2)*(n+1)) :=
  mass_binary18 G s _ (fun r hr => subset r (Finset.mem_filter.mp hr).1)

theorem integer_argmax18 {n : Nat} {Ω : Type} [DecidableEq Ω] (G : EGraph n) (s : State n)
    (outcomes : List Ω) (family : Ω → Finset (Route n))
    (subset : ∀seed, ∀r∈family seed,r∈selectedPaths G s) :
    outcomes.argmax (fun seed => massNumerator18 G s (family seed))=
      outcomes.argmax (fun seed => ∑r∈family seed,routeWeight G s r) := by
  cases chosen : outcomes.argmax (fun seed => massNumerator18 G s (family seed)) with
  | none =>
    have empty := List.argmax_eq_none.mp chosen
    subst outcomes
    rfl
  | some seed =>
    symm
    obtain ⟨member,maximal,tie⟩ := List.argmax_eq_some_iff.mp chosen
    apply List.argmax_eq_some_iff.mpr
    refine ⟨member,?_,?_⟩
    · intro other ho
      exact (mass_comparison18 G s _ _ (subset other) (subset seed)).mp (maximal other ho)
    · intro other ho higher
      exact tie other ho ((mass_comparison18 G s _ _ (subset seed) (subset other)).mpr higher)

/-- Integer scores preserve the actual deterministic seed, including ties. -/
def chooseIntegerSeed18 {n p : Nat} (G : EGraph n) (s : State n) (hp : 0<p) (j : Nat) : Option (Seed p) :=
  (bijectiveSeeds p).argmax (fun seed => massNumerator18 G s
    (goodFamily17 G s hp j seed (64*(mu s:ℚ)*((j:ℚ)/p))))

theorem integer_seed_eq18 {n p : Nat} (G : EGraph n) (s : State n) (hp : 0<p) (j : Nat) :
    chooseIntegerSeed18 G s hp j=chooseGoodSeed17 G s hp j := by
  unfold chooseIntegerSeed18 chooseGoodSeed17 bestSeed17
  rw [integer_argmax18 G s (bijectiveSeeds p) _
    (fun seed r hr => (good_family_subset17 G s hp j seed _ r hr).1)]
  congr 1
  funext seed
  exact good_family_mass17 G s hp j seed _

def markedPaths18 {n p : Nat} (G : EGraph n) (s : State n) (hp : 0<p) (j : Nat) (seed : Seed p) :
    Finset (Route n) := (selectedPaths G s).toFinset.filter fun r =>
      (eligibleVertices17 G s r).any (selectedLabel17 s hp j seed)=true

theorem marked_endpoint_exact18 {n p : Nat} (G : EGraph n) (s : State n) (hp : 0<p)
    (j : Nat) (seed : Seed p) (u : Fin n) :
    (endpointNumerator18 G s (markedPaths18 G s hp j seed) u:ℚ)/(denominator18 n:ℚ)=
      endpointLoad17 (selectedPaths G s).toFinset (markedWeight17 G s hp j seed) Route.v Route.w u := by
  rw [endpoint_exact18 G s (markedPaths18 G s hp j seed)
    (fun r hr => List.mem_toFinset.mp (Finset.mem_filter.mp hr).1) u]
  unfold endpointLoad17 markedPaths18 markedWeight17
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro r hr
  by_cases marked : (eligibleVertices17 G s r).any (selectedLabel17 s hp j seed)=true
  · simp only [marked,ite_true]
  · simp only [marked,ite_false]
    split_ifs <;> rfl

def integerCutoff18 {n p : Nat} (G : EGraph n) (s : State n) (hp : 0<p)
    (j : Nat) (seed : Seed p) (u : Fin n) : Prop :=
  endpointNumerator18 G s (markedPaths18 G s hp j seed) u*p≤64*mu s*j*denominator18 n

instance {n p : Nat} (G : EGraph n) (s : State n) (hp : 0<p) (j : Nat) (seed : Seed p) (u : Fin n) :
    Decidable (integerCutoff18 G s hp j seed u) := inferInstanceAs (Decidable (_≤_))

theorem integer_cutoff_exact18 {n p : Nat} (G : EGraph n) (s : State n) (hp : 0<p)
    (j : Nat) (seed : Seed p) (u : Fin n) : integerCutoff18 G s hp j seed u ↔
      endpointLoad17 (selectedPaths G s).toFinset (markedWeight17 G s hp j seed) Route.v Route.w u≤
        64*(mu s:ℚ)*((j:ℚ)/p) := by
  rw [←marked_endpoint_exact18]
  have dp : (0:ℚ)<denominator18 n := by exact_mod_cast denominator_pos18 n
  have pp : (0:ℚ)<p := by exact_mod_cast hp
  rw [div_le_iff₀ dp]
  have rearrange : 64*(mu s:ℚ)*((j:ℚ)/p)*denominator18 n=
      (64*(mu s:ℚ)*j*denominator18 n)/p := by ring
  rw [rearrange,le_div_iff₀ pp]
  exact_mod_cast (Iff.rfl : integerCutoff18 G s hp j seed u ↔ _)

/-- Entire trimming decision uses only natural-number scores and comparisons. -/
def integerGoodFamily18 {n p : Nat} (G : EGraph n) (s : State n) (hp : 0<p)
    (j : Nat) (seed : Seed p) : Finset (Route n) :=
  (markedPaths18 G s hp j seed).filter fun r =>
    integerCutoff18 G s hp j seed r.v ∧ integerCutoff18 G s hp j seed r.w

theorem integer_good_family_eq18 {n p : Nat} (G : EGraph n) (s : State n) (hp : 0<p)
    (j : Nat) (seed : Seed p) : integerGoodFamily18 G s hp j seed=
      goodFamily17 G s hp j seed (64*(mu s:ℚ)*((j:ℚ)/p)) := by
  ext r
  simp only [integerGoodFamily18,markedPaths18,goodFamily17,retainedPaths17,Finset.mem_filter,
    integer_cutoff_exact18]
  tauto

def choosePureIntegerSeed18 {n p : Nat} (G : EGraph n) (s : State n) (hp : 0<p) (j : Nat) : Option (Seed p) :=
  (bijectiveSeeds p).argmax (fun seed => massNumerator18 G s (integerGoodFamily18 G s hp j seed))

theorem pure_integer_seed_eq18 {n p : Nat} (G : EGraph n) (s : State n) (hp : 0<p) (j : Nat) :
    choosePureIntegerSeed18 G s hp j=chooseGoodSeed17 G s hp j := by
  rw [←integer_seed_eq18]
  unfold choosePureIntegerSeed18 chooseIntegerSeed18
  simp only [integer_good_family_eq18]

theorem cutoff_common_binary18 (n : Nat) :
    128*(n+1)^3*denominator18 n≤2^((n+10)*(n+1)) := by
  have base : n+1≤2^(n+1) := (show n+1<2^(n+1) from Nat.lt_two_pow_self).le
  have power : (n+1)^3≤2^(3*(n+1)) := by
    simpa only [←Nat.pow_mul,Nat.mul_comm] using Nat.pow_le_pow_left base 3
  have coefficient : 128≤2^(7*(n+1)) := by
    have bound := Nat.pow_le_pow_right (show 0<2 by decide) (show 7≤7*(n+1) by omega)
    exact (show 128=2^7 by decide).le.trans bound
  have total := Nat.mul_le_mul (Nat.mul_le_mul coefficient power) (denominator_binary18 n)
  have exp : 7*(n+1)+3*(n+1)+n*(n+1)=(n+10)*(n+1) := by ring
  simpa only [←Nat.pow_add,exp] using total

/-- Covers both operands of every actual integer trimming comparison. -/
theorem cutoff_operands_binary18 {n p : Nat} (G : EGraph n) (s : State n) (hp : 0<p)
    (j : Nat) (seed : Seed p) (u : Fin n) (primeBound : p≤2*n) (cutoffBound : j≤p) :
    endpointNumerator18 G s (markedPaths18 G s hp j seed) u*p≤2^((n+10)*(n+1)) ∧
      64*mu s*j*denominator18 n≤2^((n+10)*(n+1)) := by
  have load : endpointNumerator18 G s (markedPaths18 G s hp j seed) u≤n*n*denominator18 n :=
    mass_bound18 G s _ (fun r hr =>
      List.mem_toFinset.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hr).1).1)
  have left := Nat.mul_le_mul load primeBound
  have lc : n*n*(2*n)≤128*(n+1)^3 := by nlinarith
  have lpaid := Nat.mul_le_mul_right (denominator18 n) lc
  have eqleft : n*n*denominator18 n*(2*n)=n*n*(2*n)*denominator18 n := by ring
  rw [eqleft] at left
  have jl : j≤2*n := cutoffBound.trans primeBound
  have pair := Nat.mul_le_mul (D2.mu_le_vertices s) jl
  have right := Nat.mul_le_mul_right (denominator18 n) (Nat.mul_le_mul_left 64 pair)
  have rc : 64*(n*(2*n))≤128*(n+1)^3 := by nlinarith
  have rpaid := Nat.mul_le_mul_right (denominator18 n) rc
  have eqright : 64*(mu s*j)*denominator18 n=64*mu s*j*denominator18 n := by ring
  rw [eqright] at right
  exact ⟨(left.trans lpaid).trans (cutoff_common_binary18 n),
    (right.trans rpaid).trans (cutoff_common_binary18 n)⟩

def chooseIntegerPivot18 {n : Nat} (G : EGraph n) (initial current : State n) (paths : Finset (Route n)) :
    Option (Fin n × Color) :=
  let live := Survival.liveFamily paths Route.v Route.w (Survival.activeSet current)
  ((D3.activeVertices initial).argmax (fun v => massNumerator18 G initial (live.filter fun r => r.v=v))).map
    fun v => (v,Collective.chooseColor G current v (Persistence.currentTargets live current v))

theorem integer_pivot_eq18 {n : Nat} (G : EGraph n) (initial current : State n) (paths : Finset (Route n))
    (subset : ∀r∈paths,r∈selectedPaths G initial) :
    chooseIntegerPivot18 G initial current paths=Controller18.select18 G initial current paths := by
  unfold chooseIntegerPivot18 Controller18.select18
  dsimp only
  rw [integer_argmax18 G initial (activeVertices initial) _ (by
    intro v r hr
    exact subset r (Finset.mem_filter.mp (Finset.mem_filter.mp hr).1).1)]
  have same : (fun v => ∑r∈(Survival.liveFamily paths Route.v Route.w (Survival.activeSet current)).filter
      (fun r => r.v=v),routeWeight G initial r)=
      Survival.sourceScore (Survival.liveFamily paths Route.v Route.w (Survival.activeSet current))
        (routeWeight G initial) Route.v := by
    funext v
    rw [Finset.sum_filter]
    rfl
  rw [same]
  rfl

end SmallDiameterColoring.D3C65.IntegerWeights18
