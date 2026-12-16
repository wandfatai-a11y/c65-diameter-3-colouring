import SmallDiameterColoring.C65SamplingGrow19
import SmallDiameterColoring.C65SamplingSample19
import SmallDiameterColoring.C65OrdinaryGuess19

namespace SmallDiameterColoring.D3C65.SamplingCost19
open Exec D3 SIM14 Sampling Survival Controller18 IntegerWeights18
open SmallDiameterColoring.C65.Geometry17
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

def phaseDataC19 {n : Nat} (G : EGraph n) (initial : State n) (rows : List (Route n × Nat))
    (seeds : List (Fin n)) (fuel : Nat) (guess : ColoringData n) : Costed.Run (PhaseTree18 n) :=
  let pinned:=Ordinary19.pinChild19 G initial seeds guess
  let tree:=growC19 G initial rows fuel pinned.1
  (tree.1,pinned.2+tree.2+1)

theorem phase_data_value19 {n : Nat} (G : EGraph n) (initial : State n) (rows : List (Route n × Nat))
    (P : Finset (Route n)) (rep : RowsRepresent19 G initial rows P)
    (subset : ∀r∈P,r∈selectedPaths G initial) (seeds : List (Fin n)) (guess : ColoringData n) :
    (phaseDataC19 G initial rows seeds (mu initial+1) guess).1=
      phase18 G initial seeds P (TwoSAT.eraseColoring guess.query) := by
  simp only [phaseDataC19,grow_value19 G initial rows P rep subset,Ordinary19.pin_child_value19,phase18]

def forestDataC19 {n : Nat} (G : EGraph n) (initial : State n) (rows : List (Route n × Nat))
    (seeds : List (Fin n)) (fuel : Nat) : Costed.Run (List (PhaseTree18 n)) :=
  let guesses:=coloringsDataC seeds
  let trees:=Costed.mapM (phaseDataC19 G initial rows seeds fuel) guesses.1
  (trees.1,Family15.coloringsTime D2Program15.d2Program15 seeds.length+trees.2+1)

theorem forest_data_value19 {n : Nat} (G : EGraph n) (initial : State n) (rows : List (Route n × Nat))
    (P : Finset (Route n)) (rep : RowsRepresent19 G initial rows P)
    (subset : ∀r∈P,r∈selectedPaths G initial) (seeds : List (Fin n)) :
    (forestDataC19 G initial rows seeds (mu initial+1)).1=forest18 G initial seeds P := by
  simp only [forestDataC19,Costed.mapM_value,phase_data_value19 G initial rows P rep subset]
  change List.map ((phase18 G initial seeds P) ∘ (fun x => TwoSAT.eraseColoring x.query)) (coloringsDataC seeds).1=_
  rw [←List.map_map,coloringsDataC_value]
  rfl

def forestAddresses19 {n : Nat} (trees : List (PhaseTree18 n)) : Nat :=
  (trees.map fun t => t.addresses.length).sum

/-- Accounting lemma for the concrete list mapper, including every attempted root. -/
theorem map_trees_cost19 {α : Type} {n : Nat} (f : α → Costed.Run (PhaseTree18 n))
    (xs : List α) (A B : Nat)
    (price : ∀x∈xs,(f x).2≤A+B*(f x).1.addresses.length) :
    (Costed.mapM f xs).2≤xs.length*(A+3)+B*forestAddresses19 (Costed.mapM f xs).1+1 := by
  induction xs with
  | nil => simp [Costed.mapM,forestAddresses19]
  | cons x xs ih =>
    have head:=price x (by simp)
    have tail:=ih (by intro y hy; exact price y (by simp [hy]))
    simp only [Costed.mapM,forestAddresses19,List.map_cons,List.sum_cons,List.length_cons] at *
    nlinarith

def sampleForestC19 {n p : Nat} (G : EGraph n) (initial : State n) (hp : 0<p) (j : Nat) :
    Costed.Run (Option (List (PhaseTree18 n))) :=
  let winner:=chooseSeed19 G initial hp j
  match winner.1 with
  | none => (none,winner.2+1)
  | some seed =>
    let rows:=integerFamily19 G initial hp j seed
    let seeds:=sampleC19 initial hp seed j
    let m:=measure19 initial
    let fuel:=add19 m.1 1
    let trees:=forestDataC19 G initial rows.1 seeds.1 fuel.1
    (some trees.1,winner.2+rows.2+seeds.2+m.2+fuel.2+trees.2+6)

theorem sample_forest_value19 {n p : Nat} (G : EGraph n) (initial : State n) (hp : 0<p) (j : Nat) :
    (sampleForestC19 G initial hp j).1=sampleForest18 G initial hp j := by
  rw [sampleForestC19,choose_seed_value19]
  cases winner:chooseGoodSeed17 G initial hp j with
  | none => simp only [sampleForest18,winner]; rfl
  | some seed =>
    dsimp only
    rw [measure_value19,add_value19]
    rw [forest_data_value19 G initial _ (integerGoodFamily18 G initial hp j seed)
      (integer_family_represent19 G initial hp j seed)
      (by intro r hr; rw [integer_good_family_eq18] at hr; exact (good_family_subset17 G initial hp j seed _ r hr).1)]
    rw [sample_value19,integer_good_family_eq18]
    simp only [sampleForest18,winner]
    rfl

theorem phase_data_cost19 {n N : Nat} (G : EGraph n) (initial : State n)
    (rows : List (Route n × Nat)) (B : Nat) (seeds : List (Fin n)) (fuel : Nat) (guess : ColoringData n)
    (hn : n≤N) (hs : initial.length≤3*N) (he : G.edges.length≤N*N)
    (bits : (rows.map Prod.snd).sum≤2^B) (hv : seeds.length≤N) (hd : guess.depth≤N) :
    (phaseDataC19 G initial rows seeds fuel guess).2≤Ordinary19.guessBudget19 N+1+
      growNodeBudget19 n N initial.length G.edges.length rows.length B*
        (phaseDataC19 G initial rows seeds fuel guess).1.addresses.length := by
  have pin:=Ordinary19.pin_child_bound19 G initial seeds guess hn hs he hv hd
  have length : (Ordinary19.pinChild19 G initial seeds guess).1.length≤3*N := by
    rw [Ordinary19.pin_child_value19]
    exact (Solver18.pin_child_length18 G initial seeds (TwoSAT.eraseColoring guess.query)).trans hs
  have tree:=grow_address_cost19 G initial rows B hn he bits fuel (Ordinary19.pinChild19 G initial seeds guess).1 length
  unfold phaseDataC19
  dsimp only
  omega

def forestDataBudget19 (N seedCount nodePrice V : Nat) : Nat :=
  (seedCount+1)*3^seedCount*(10*D2Program15.d2Program15.length+200)+3^seedCount*(Ordinary19.guessBudget19 N+4)+nodePrice*V+2

theorem forest_data_cost19 {n N : Nat} (G : EGraph n) (initial : State n)
    (rows : List (Route n × Nat)) (B : Nat) (seeds : List (Fin n)) (fuel : Nat)
    (hn : n≤N) (hs : initial.length≤3*N) (he : G.edges.length≤N*N)
    (bits : (rows.map Prod.snd).sum≤2^B) (hv : seeds.length≤N) :
    (forestDataC19 G initial rows seeds fuel).2≤forestDataBudget19 N seeds.length
      (growNodeBudget19 n N initial.length G.edges.length rows.length B)
      (forestAddresses19 (forestDataC19 G initial rows seeds fuel).1) := by
  have mapped:=map_trees_cost19 (phaseDataC19 G initial rows seeds fuel) (coloringsDataC seeds).1
    (Ordinary19.guessBudget19 N+1) (growNodeBudget19 n N initial.length G.edges.length rows.length B) (by
      intro guess hg
      have depth:guess.depth≤N := (coloringsDataC_depth seeds guess hg).2.trans_le hv
      exact phase_data_cost19 G initial rows B seeds fuel guess hn hs he bits hv depth)
  rw [coloringsDataC_length] at mapped
  simp only [Nat.add_assoc,Nat.reduceAdd] at mapped
  have generation:=Ordinary19.generated_guesses_cost19 seeds
  unfold forestDataC19 forestDataBudget19
  dsimp only
  omega

def chosenForestBudget19 (n N L e p j seedsCount rowsCount V : Nat) : Nat :=
  chooseSeedBudget19 n L e p j+familyBudget19 n L e p j+sampleBudget19 n L p j+
    measureBudget19 n L+(3+bitTariff19 (n+3))+
    forestDataBudget19 N seedsCount (growNodeBudget19 n N L e rowsCount ((n+2)*(n+1))) V+6

/-- All affine seeds were charged by chooseSeed19. Every guess and every rejected
    descendant in the selected forest is charged by forest_data_cost19. -/
theorem chosen_forest_cost19 {n N p : Nat} (G : EGraph n) (initial : State n)
    (hp : 0<p) (j : Nat) (seed : Seed p) (chosen : (chooseSeed19 G initial hp j).1=some seed)
    (hn : n≤N) (hs : initial.length≤3*N) (he : G.edges.length≤N*N) :
    (sampleForestC19 G initial hp j).2≤chosenForestBudget19 n N initial.length G.edges.length p j
      (sampleC19 initial hp seed j).1.length (integerFamily19 G initial hp j seed).1.length
      (forestAddresses19 (forestDataC19 G initial (integerFamily19 G initial hp j seed).1
        (sampleC19 initial hp seed j).1 (mu initial+1)).1) := by
  have winner:=choose_seed_bound19 G initial hp j
  have family:=integer_family_bound19 G initial hp j seed
  have sample:=sample_bound19 initial hp seed j
  have measure:=measure_bound19 initial
  have bits:=(integer_family_size19 G initial hp j seed).2
  have count : (measure19 initial).1≤n := by rw [measure_value19]; exact D2.mu_le_vertices initial
  have added:=operation_value_fee19 .add (measure19 initial).1 1 (n+2)
    (by omega) (by omega) (by simp only [evalOp]; omega)
  have forest:=forest_data_cost19 G initial (integerFamily19 G initial hp j seed).1 ((n+2)*(n+1))
    (sampleC19 initial hp seed j).1 (mu initial+1) hn hs he bits ((sample_length19 initial hp seed j).trans hn)
  rw [sampleForestC19,chosen]
  dsimp only
  rw [measure_value19,add_value19]
  unfold chosenForestBudget19
  have addedExact : (add19 (mu initial) 1).2≤3+bitTariff19 (n+3) := by
    simpa only [measure_value19,Nat.add_assoc,Nat.reduceAdd] using added
  omega

end SmallDiameterColoring.D3C65.SamplingCost19
