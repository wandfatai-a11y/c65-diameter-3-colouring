import SmallDiameterColoring.C65IntegerFamilyCost19

namespace SmallDiameterColoring.D3C65.SamplingCost19
open Exec D3 SIM14 Sampling IntegerWeights18
set_option maxHeartbeats 2000000

/-- Recomputations of both scores are explicit, matching List.argmax's first-tie policy. -/
def argmaxScan19 (score : α → Costed.Run Nat) : Option α → List α → Costed.Run (Option α)
  | best,[] => (best,1)
  | none,x::xs => let rest:=argmaxScan19 score (some x) xs; (rest.1,rest.2+3)
  | some y,x::xs =>
    let a:=score x
    let b:=score y
    let cmp:=lt19 b.1 a.1
    let rest:=argmaxScan19 score (if cmp.1 then some x else some y) xs
    (rest.1,a.2+b.2+cmp.2+rest.2+4)

theorem argmax_scan_value19 (score : α → Costed.Run Nat) (best : Option α) (xs : List α) :
    (argmaxScan19 score best xs).1=xs.foldl (List.argAux fun x y => (score y).1<(score x).1) best := by
  induction xs generalizing best with
  | nil => cases best <;> rfl
  | cons x xs ih =>
    cases best with
    | none => simpa only [argmaxScan19,List.foldl_cons,List.argAux] using ih (some x)
    | some y =>
      simp only [argmaxScan19,lt_value19,List.foldl_cons,List.argAux]
      by_cases h:(score y).1<(score x).1 <;> simp [h,ih]

theorem lt_power_fee19 (a b B : Nat) (ha : a≤2^B) (hb : b≤2^B) :
    (lt19 a b).2≤4+bitTariff19 (B+1) := by
  have small : evalOp .lt a b≤2^B := by
    have one : 1≤2^B := Nat.one_le_pow _ _ (by decide)
    simp only [evalOp]
    split <;> omega
  have fee:=scalar_power_fee19 .lt a b B ha hb small
  dsimp only [lt19,natOp19] at fee ⊢
  omega

theorem argmax_scan_bound19 (score : α → Costed.Run Nat) (best : Option α) (xs : List α) (F B : Nat)
    (paid : ∀x,(score x).2≤F) (bits : ∀x,(score x).1≤2^B) :
    (argmaxScan19 score best xs).2≤xs.length*(2*F+bitTariff19 (B+1)+8)+1 := by
  induction xs generalizing best with
  | nil => simp [argmaxScan19]
  | cons x xs ih =>
    cases best with
    | none =>
      have tail:=ih (some x)
      simp only [argmaxScan19,List.length_cons,Nat.add_mul,Nat.one_mul]
      omega
    | some y =>
      have a:=paid x
      have b:=paid y
      have cmp:=lt_power_fee19 (score y).1 (score x).1 B (bits y) (bits x)
      have tail:=ih (if (lt19 (score y).1 (score x).1).1 then some x else some y)
      simp only [argmaxScan19,List.length_cons,Nat.add_mul,Nat.one_mul]
      omega

def chooseSeed19 {n p : Nat} (G : EGraph n) (s : State n) (hp : 0<p) (j : Nat) : Costed.Run (Option (Seed p)) :=
  let seeds:=bijectiveSeeds19 p
  let answer:=argmaxScan19 (familyScore19 G s hp j) none seeds.1
  (answer.1,seeds.2+answer.2+1)

theorem choose_seed_value19 {n p : Nat} (G : EGraph n) (s : State n) (hp : 0<p) (j : Nat) :
    (chooseSeed19 G s hp j).1=chooseGoodSeed17 G s hp j := by
  rw [←pure_integer_seed_eq18]
  unfold chooseSeed19
  dsimp only
  rw [argmax_scan_value19,seeds_value19]
  change (bijectiveSeeds p).argmax (fun seed => (familyScore19 G s hp j seed).1)=choosePureIntegerSeed18 G s hp j
  have scores : (fun seed:Seed p => (familyScore19 G s hp j seed).1)=
      (fun seed => massNumerator18 G s (integerGoodFamily18 G s hp j seed)) :=
    funext (fun seed => family_score_value19 G s hp j seed)
  rw [scores]
  rfl

def chooseSeedBudget19 (n L e p j : Nat) : Nat := seedsBudget19 p+
  p*p*(2*scoreBudget19 n L e p j+bitTariff19 (massBits19 n+1)+8)+2

theorem choose_seed_bound19 {n p : Nat} (G : EGraph n) (s : State n) (hp : 0<p) (j : Nat) :
    (chooseSeed19 G s hp j).2≤chooseSeedBudget19 n s.length G.edges.length p j := by
  have scan:=argmax_scan_bound19 (familyScore19 G s hp j) none (bijectiveSeeds19 p).1
    (scoreBudget19 n s.length G.edges.length p j) (massBits19 n)
    (fun seed => family_score_bound19 G s hp j seed) (by
      intro seed
      simpa only [familyScore19,sum_rows_value19,massBits19] using (integer_family_size19 G s hp j seed).2)
  have count : (bijectiveSeeds19 p).1.length≤p*p := by
    rw [seeds_value19]
    exact (List.length_filter_le _ _).trans (seeds_length p).le
  have scan':=scan.trans (Nat.add_le_add_right (Nat.mul_le_mul_right _ count) 1)
  have seeds:=seeds_bound19 p
  unfold chooseSeed19 chooseSeedBudget19
  dsimp only
  omega

end SmallDiameterColoring.D3C65.SamplingCost19
