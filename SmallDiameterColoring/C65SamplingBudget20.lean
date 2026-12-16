import SmallDiameterColoring.C65SamplingSeedFamily20
import SmallDiameterColoring.C65GeometryPolynomial20

namespace SmallDiameterColoring.D3C65.SamplingRAM20
open Exec D3 SIM14 SIM14.Propagation SIM14.Family15 SIM14.Arithmetic SamplingCost19 GeometryRAM20
open SmallDiameterColoring.C65.Geometry17
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000

def cachedPointBudget20 (n e : Nat) : Nat := edgeBudget19 n e+bitTariff19 (indexBits19 n n)+7
def cachedMarkBudget20 (n e : Nat) : Nat := n*(cachedPointBudget20 n e+4)+6
def cachedRowsBudget20 (n e : Nat) : Nat := n*n*(cachedMarkBudget20 n e+4)+1

theorem cached_point_bound20 {n : Nat} (G : EGraph n) (r : Route n) (z : Fin n) :
    (markPoint20 G r z).2≤cachedPointBudget20 n G.edges.length := by
  have edge:=edge_bound19 G r.a z
  have x : z.val.size≤ indexBits19 n n := (size_linear19 _).trans (by have:=z.isLt;unfold indexBits19;omega)
  have y : r.v.val.size≤ indexBits19 n n := (size_linear19 _).trans (by have:=r.v.isLt;unfold indexBits19;omega)
  have eq:=eq_bound19 x y (by unfold indexBits19;omega)
  unfold markPoint20 cachedPointBudget20
  dsimp only
  omega

theorem cached_mark_bound20 {n : Nat} (G : EGraph n) (r : Route n) (seeds : List (Fin n))
    (length : seeds.length≤n) : (markedSample20 G r seeds).2≤cachedMarkBudget20 n G.edges.length := by
  have bound:=Costed.filterM_bound (markPoint20 G r) seeds (cachedPointBudget20 n G.edges.length)
    (by intro z hz;exact cached_point_bound20 G r z)
  have total:=bound.trans (Nat.add_le_add_right (Nat.mul_le_mul_right _ length) 1)
  unfold markedSample20 cachedMarkBudget20
  dsimp only
  omega

theorem cached_rows_bound20 {n p : Nat} (G : EGraph n) (s : State n) (hp : 0<p)
    (j : Nat) (seed : Sampling.Seed p) :
    (markRows20 G (sampleC19 s hp seed j).1 (weightedPaths19 G s).1).2≤cachedRowsBudget20 n G.edges.length := by
  have bound:=Costed.filterM_bound (fun row : Route n×Nat => markedSample20 G row.1 (sampleC19 s hp seed j).1)
    (weightedPaths19 G s).1 (cachedMarkBudget20 n G.edges.length)
    (by intro row hr;exact cached_mark_bound20 G row.1 _ (sample_length19 s hp seed j))
  have length : (weightedPaths19 G s).1.length≤n*n := by
    rw [weighted_paths_value19,List.length_map]
    exact selected_length_bound G s
  exact bound.trans (Nat.add_le_add_right (Nat.mul_le_mul_right _ length) 1)

def cachedScoredBudget20 (n e p j : Nat) : Nat := cachedRowsBudget20 n e+
  n*n*(cutoffRowBudget19 n p j+4)+n*n*(bitTariff19 (massBits19 n+1)+5)+5

theorem cached_scored_bound20 {n p : Nat} (G : EGraph n) (s : State n) (hp : 0<p)
    (j : Nat) (seed : Sampling.Seed p) :
    (scoredFamily20 G (sampleC19 s hp seed j).1 (weightedPaths19 G s).1 p
      (64*mu s*j*IntegerWeights18.denominator18 n)).2≤cachedScoredBudget20 n G.edges.length p j := by
  let rows:=(markRows20 G (sampleC19 s hp seed j).1 (weightedPaths19 G s).1).1
  have data : rows=(markedRows19 G s hp j seed).1 := mark_rows_cached_value20 G s hp j seed
  have mark:=cached_rows_bound20 G s hp j seed
  have scan:=Costed.filterM_bound (cutoffRow19 p (64*mu s*j*IntegerWeights18.denominator18 n) rows) rows
    (cutoffRowBudget19 n p j) (by intro row hr;rw [data];exact cutoff_row_bound19 G s hp j seed row)
  have length : rows.length≤n*n := by rw [data];exact (marked_rows_size19 G s hp j seed).1
  have scanBound:=scan.trans (Nat.add_le_add_right (Nat.mul_le_mul_right _ length) 1)
  have trimmed : (Costed.filterM (cutoffRow19 p (64*mu s*j*IntegerWeights18.denominator18 n) rows) rows).1=
      (integerFamily19 G s hp j seed).1 := by
    simpa only [scoredFamily20,rows] using scored_family_rows_value20 G s hp j seed
  have size:=integer_family_size19 G s hp j seed
  have sum:=sum_rows_bound19 (integerFamily19 G s hp j seed).1 (massBits19 n) size.2
  have sumBound:=sum.trans (Nat.add_le_add_right (Nat.mul_le_mul_right _ size.1) 1)
  rw [←trimmed] at sumBound
  unfold scoredFamily20 cachedScoredBudget20
  dsimp only
  change _≤_ at scanBound
  dsimp only [rows] at scanBound sumBound
  omega

def seedFamilyBudget20 (n L e p j : Nat) : Nat := preparationBudget19 n L e+
  sampleBudget19 n L p j+measureBudget19 n L+factorialBudget19 n+
  3*bitTariff19 (cutoffBits19 n p j+1)+12+cachedScoredBudget20 n e p j+6

theorem seed_family_budget20 {n p : Nat} (G : EGraph n) (s : State n) (hp : 0<p)
    (j : Nat) (seed : Sampling.Seed p) :
    (seedFamily20 G s hp j seed).2≤seedFamilyBudget20 n s.length G.edges.length p j := by
  have prep:=weighted_paths_bound19 G s
  have sample:=sample_bound19 s hp seed j
  have measure:=measure_bound19 s
  have fact:=factorial_bound19 n
  have threshold:=threshold_bound19 (mu s) p j (D2.mu_le_vertices s)
  have family:=cached_scored_bound20 G s hp j seed
  unfold seedFamily20 seedFamilyBudget20
  dsimp only
  rw [measure_value19,factorial_value19,threshold_value19]
  omega

theorem seed_family_budget_eval20 {n p : Nat} (P : Program) (code : SeedFamilyCode20 P)
    (G : EGraph n) (s : State n) (hs : s.length≤3*n) (he : G.edges.length≤n*n)
    (hp : 0<p) (j : Nat) (seed : Sampling.Seed p) :
    BoundedRun P [edgesVal G,stateVal s,.nat n,.nat p,seedVal seed,.nat j] seedFamilyBody20
      (.pair (rowsVal20 (seedFamily20 G s hp j seed).1.1) (.nat (seedFamily20 G s hp j seed).1.2))
      (seedFamilyFactor20 P n s.length G.edges.length p j*seedFamilyBudget20 n s.length G.edges.length p j) := by
  obtain ⟨t,ev,bt⟩:=seed_family_eval20 P code G s hs he hp j seed
  exact ⟨t,ev,bt.trans (Nat.mul_le_mul_left _ (seed_family_budget20 G s hp j seed))⟩


/-- Caching the computed sample does not create an unpaid marking operation. -/
theorem cached_mark_budget_le19 (n L e p j : Nat) :
    cachedMarkBudget20 n e≤markedBudget19 n L e p j := by
  have first : 1≤ternaryBudget19 n L := by unfold ternaryBudget19;omega
  have range : 4≤rangeBudget19 n := by
    have pos : 0<(n+1)^2 := by positivity
    have power : 1≤(n+1)^2 := by omega
    unfold rangeBudget19
    nlinarith
  unfold cachedMarkBudget20 cachedPointBudget20 markedBudget19
  nlinarith

theorem seed_budget_le_score19 (n L e p j : Nat) :
    seedFamilyBudget20 n L e p j≤scoreBudget19 n L e p j+sampleBudget19 n L p j+10 := by
  have mark:=Nat.mul_le_mul_left (n*n) (cached_mark_budget_le19 n L e p j)
  unfold seedFamilyBudget20 cachedScoredBudget20 cachedRowsBudget20 scoreBudget19 familyBudget19 markedRowsBudget19
  nlinarith

theorem seed_budget_le_initial19 (n L e p j : Nat) (hp : 0<p) :
    seedFamilyBudget20 n L e p j≤ initialBudget19 n L e p j+10 := by
  have basic:=seed_budget_le_score19 n L e p j
  have positive : 1≤p*p := Nat.mul_pos hp hp
  have reserve:=Nat.mul_le_mul_right (2*scoreBudget19 n L e p j+bitTariff19 (massBits19 n+1)+8) positive
  have score : scoreBudget19 n L e p j≤chooseSeedBudget19 n L e p j := by
    unfold chooseSeedBudget19
    nlinarith
  unfold initialBudget19
  omega

theorem seed_budget_physical20 (n N L e p j : Nat) (positive : 0<p) (hn : n≤N) (hl : L≤3*N)
    (he : e≤N*N) (hpN : p≤2*N) (hjN : j≤2*N) :
    seedFamilyBudget20 n L e p j≤(preludeConstant19+10)*(N+100)^48 := by
  have first:=seed_budget_le_initial19 n L e p j positive
  have initial:=initial_physical_polynomial19 n N L e p j hn hl he hpN hjN
  have power : 1≤(N+100)^48 := Nat.one_le_pow _ _ (by omega)
  calc
    seedFamilyBudget20 n L e p j≤ initialBudget19 n L e p j+10 := first
    _≤preludeConstant19*(N+100)^48+10 := Nat.add_le_add_right initial 10
    _≤preludeConstant19*(N+100)^48+10*(N+100)^48 := by
      have times:=Nat.mul_le_mul_left 10 power
      simp only [Nat.mul_one] at times
      exact Nat.add_le_add_left times _
    _=(preludeConstant19+10)*(N+100)^48 := by rw [Nat.add_mul]

theorem seed_family_physical_budget20 {n p : Nat} (G : EGraph n) (s : State n) (hp : 0<p)
    (j : Nat) (seed : Sampling.Seed p) (N : Nat) (hn : n≤N) (hl : s.length≤3*N)
    (he : G.edges.length≤N*N) (hpN : p≤2*N) (hjN : j≤2*N) :
    (seedFamily20 G s hp j seed).2≤(preludeConstant19+10)*(N+100)^48 := by
  exact Nat.le_trans (seed_family_budget20 G s hp j seed)
    (seed_budget_physical20 n N s.length G.edges.length p j hp hn hl he hpN hjN)

end SmallDiameterColoring.D3C65.SamplingRAM20
