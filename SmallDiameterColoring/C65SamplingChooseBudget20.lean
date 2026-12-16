import SmallDiameterColoring.C65SamplingChoose20
import SmallDiameterColoring.C65SamplingPolynomial20

namespace SmallDiameterColoring.D3C65.SamplingRAM20
open Exec D3 SIM14 SIM14.Propagation SIM14.Family15 SamplingCost19
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000

def seedPoolBudget20 (p : Nat) : Nat :=
  p*(5*p+4)+p+3+p*p*(bitTariff19 (indexBits19 p p)+10)+2

theorem seed_pool_budget20 (p : Nat) : (seedPool20 p).2≤seedPoolBudget20 p := by
  have scan:=Costed.filterM_bound (@nonzeroSeed20 p) (Sampling.seedsC p).1
    (bitTariff19 (indexBits19 p p)+6) (by
      intro seed member
      have a : seed.1.val.size≤ indexBits19 p p :=
        (size_linear19 _).trans (by have hi:=seed.1.isLt;unfold indexBits19;omega)
      have b : (0:Nat).size≤ indexBits19 p p := by simp
      have fee:=eq_bound19 a b (by unfold indexBits19;omega)
      dsimp only [nonzeroSeed20]
      omega)
  rw [Sampling.seedsC_value,Sampling.seeds_length] at scan
  have generated:=Sampling.seedsC_bound p
  unfold seedPool20 seedPoolBudget20
  dsimp only
  rw [Sampling.seedsC_value]
  nlinarith

theorem seed_pool_budget_le19 (p : Nat) :
    seedPoolBudget20 p≤seedsBudget19 p+p*p+10 := by
  have range : p+1≤rangeBudget19 p := by
    have square : p+1≤(p+1)^2 := by nlinarith
    unfold rangeBudget19
    nlinarith
  unfold seedPoolBudget20 seedsBudget19 pairsBudget19
  nlinarith

def chooseSeedBudget20 (n L e p j : Nat) : Nat := seedPoolBudget20 p+
  p*p*(2*(seedFamilyBudget20 n L e p j+1)+bitTariff19 (massBits19 n+1)+8)+2

theorem choose_seed_budget20 {n p : Nat} (G : EGraph n) (s : State n)
    (hp : 0<p) (j : Nat) :
    (chooseSeedC20 G s hp j).2≤chooseSeedBudget20 n s.length G.edges.length p j := by
  have scores : ∀seed:Sampling.Seed p,(seedScore20 G s hp j seed).2≤
      seedFamilyBudget20 n s.length G.edges.length p j+1 := by
    intro seed
    exact Nat.add_le_add_right (seed_family_budget20 G s hp j seed) 1
  have bits : ∀seed:Sampling.Seed p,(seedScore20 G s hp j seed).1≤2^(massBits19 n) := by
    intro seed
    change (seedFamily20 G s hp j seed).1.2≤_
    rw [seed_family_score_value20]
    simpa only [familyScore19,sum_rows_value19,massBits19] using
      (integer_family_size19 G s hp j seed).2
  have scan:=argmax_scan_bound19 (seedScore20 G s hp j) none (seedPool20 p).1
    (seedFamilyBudget20 n s.length G.edges.length p j+1) (massBits19 n) scores bits
  have count : (seedPool20 p).1.length≤p*p := by
    rw [seed_pool_value20,seeds_value19]
    exact (List.length_filter_le _ _).trans (Sampling.seeds_length p).le
  have scanned:=scan.trans (Nat.add_le_add_right (Nat.mul_le_mul_right _ count) 1)
  have pool:=seed_pool_budget20 p
  unfold chooseSeedC20 chooseSeedBudget20
  dsimp only
  omega

theorem choose_budget_le_initial19 (n L e p j : Nat) (hp : 0<p) :
    chooseSeedBudget20 n L e p j≤(2*p*p+2)*(initialBudget19 n L e p j+30) := by
  have seed:=seed_budget_le_initial19 n L e p j hp
  have pool:=seed_pool_budget_le19 p
  have initial : chooseSeedBudget19 n L e p j≤ initialBudget19 n L e p j := by
    unfold initialBudget19;omega
  have reserve : seedsBudget19 p+p*p*(bitTariff19 (massBits19 n+1)+8)≤
      chooseSeedBudget19 n L e p j := by unfold chooseSeedBudget19;nlinarith
  unfold chooseSeedBudget20
  nlinarith

theorem choose_seed_physical_budget20 {n p : Nat} (G : EGraph n) (s : State n)
    (hp : 0<p) (j N : Nat) (hn : n≤N) (hl : s.length≤3*N)
    (he : G.edges.length≤N*N) (hpN : p≤2*N) (hjN : j≤2*N) :
    (chooseSeedC20 G s hp j).2≤10*(preludeConstant19+30)*(N+100)^50 := by
  have cost:=(choose_seed_budget20 G s hp j).trans
    (choose_budget_le_initial19 n s.length G.edges.length p j hp)
  have init:=initial_physical_polynomial19 n N s.length G.edges.length p j hn hl he hpN hjN
  have power : 1≤(N+100)^48 := Nat.one_le_pow _ _ (by omega)
  have pad : initialBudget19 n s.length G.edges.length p j+30≤
      (preludeConstant19+30)*(N+100)^48 := by
    have thirty:=Nat.mul_le_mul_left 30 power
    rw [Nat.mul_one] at thirty
    rw [Nat.add_mul]
    omega
  have count : 2*p*p+2≤10*(N+100)^2 := by nlinarith
  have total:=Nat.mul_le_mul count pad
  calc
    (chooseSeedC20 G s hp j).2≤(2*p*p+2)*(initialBudget19 n s.length G.edges.length p j+30) := cost
    _≤(10*(N+100)^2)*((preludeConstant19+30)*(N+100)^48) := total
    _=10*(preludeConstant19+30)*(N+100)^50 := by ring

end SmallDiameterColoring.D3C65.SamplingRAM20
