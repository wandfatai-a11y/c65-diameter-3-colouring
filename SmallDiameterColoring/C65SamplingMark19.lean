import SmallDiameterColoring.C65SamplingLabels19

namespace SmallDiameterColoring.D3C65.SamplingCost19
open Exec D3 Sampling SIM14
open SmallDiameterColoring.C65.Geometry17
set_option maxHeartbeats 2000000

/-- Scans physical vertices; unsuccessful eligibility and affine tests are charged too. -/
def marked19 {n p : Nat} (G : EGraph n) (s : State n) (hp : 0<p) (j : Nat) (seed : Seed p)
    (r : Route n) : Costed.Run Bool :=
  let vs := rangeFin19 n
  let marked := any19 (fun z => let t:=ternary19 s z; let edge:=edge19 G r.a z
    let eq:=eq19 z.val r.v.val; let label:=selectedLabel19 s hp j seed z
    (t.1 && edge.1 && !eq.1 && label.1,t.2+edge.2+eq.2+label.2+4)) vs.1
  (marked.1,vs.2+marked.2+1)

theorem marked_value19 {n p : Nat} (G : EGraph n) (s : State n) (hp : 0<p) (j : Nat)
    (seed : Seed p) (r : Route n) : (marked19 G s hp j seed r).1=
      (eligibleVertices17 G s r).any (selectedLabel17 s hp j seed) := by
  apply Bool.eq_iff_iff.mpr
  simp [marked19,any_value19,ternary_value19,edge_value19,eq19,selected_label_value19,
    rangeFin19,List.any_eq_true,eligible_vertices_member17,EligibleLabel,Fin.ext_iff]
  aesop

def markedBudget19 (n L e p j : Nat) : Nat := rangeBudget19 n+
  n*(ternaryBudget19 n L+edgeBudget19 n e+bitTariff19 (indexBits19 n n)+labelBudget19 n L p j+10)+2

theorem marked_bound19 {n p : Nat} (G : EGraph n) (s : State n) (hp : 0<p) (j : Nat)
    (seed : Seed p) (r : Route n) : (marked19 G s hp j seed r).2≤markedBudget19 n s.length G.edges.length p j := by
  have scan:=any_bound19 (fun z:Fin n => let t:=ternary19 s z; let edge:=edge19 G r.a z
      let eq:=eq19 z.val r.v.val; let label:=selectedLabel19 s hp j seed z
      (t.1 && edge.1 && !eq.1 && label.1,t.2+edge.2+eq.2+label.2+4)) (List.finRange n)
    (ternaryBudget19 n s.length+edgeBudget19 n G.edges.length+bitTariff19 (indexBits19 n n)+labelBudget19 n s.length p j+8) (by
      intro z hz
      have t:=ternary_bound19 s z
      have e:=edge_bound19 G r.a z
      have l:=selected_label_bound19 s hp j seed z
      have a : z.val.size≤ indexBits19 n n := (size_linear19 _).trans (by have:=z.isLt; unfold indexBits19; omega)
      have b : r.v.val.size≤ indexBits19 n n := (size_linear19 _).trans (by have:=r.v.isLt; unfold indexBits19; omega)
      have eq:=eq_bound19 a b (by unfold indexBits19; omega)
      dsimp only
      omega)
  have range:=range_bound19 n
  unfold rangeFin19 at range
  simp only [List.length_finRange] at scan
  try dsimp only at scan
  unfold marked19 rangeFin19 markedBudget19
  dsimp only
  nlinarith

def bijectiveSeeds19 (p : Nat) : Costed.Run (List (Seed p)) :=
  let pairs := allPairs19 p
  let kept := Costed.filterM (fun seed => let eq:=eq19 seed.1.val 0; (!eq.1,eq.2+1)) pairs.1
  (kept.1,pairs.2+kept.2+1)

theorem seeds_value19 (p : Nat) : (bijectiveSeeds19 p).1=bijectiveSeeds p := by
  simp only [bijectiveSeeds19,Costed.filterM_value,all_pairs_value19,eq19,bijectiveSeeds]
  simp [allPairs,seeds,List.product]

def seedsBudget19 (p : Nat) : Nat := pairsBudget19 p+p*p*(bitTariff19 (indexBits19 p p)+9)+2

theorem seeds_bound19 (p : Nat) : (bijectiveSeeds19 p).2≤seedsBudget19 p := by
  have scan:=Costed.filterM_bound (fun seed:Seed p => let eq:=eq19 seed.1.val 0; (!eq.1,eq.2+1))
    (allPairs19 p).1 (bitTariff19 (indexBits19 p p)+5) (by
      intro seed hs
      have a : seed.1.val.size≤ indexBits19 p p := (size_linear19 _).trans (by have:=seed.1.isLt; unfold indexBits19; omega)
      have b : (0:Nat).size≤ indexBits19 p p := by simp
      have eq:=eq_bound19 a b (by unfold indexBits19; omega)
      dsimp only
      omega)
  rw [all_pairs_value19,allPairs_length] at scan
  have pairs:=all_pairs_bound19 p
  unfold bijectiveSeeds19 seedsBudget19
  dsimp only
  rw [all_pairs_value19]
  nlinarith

end SmallDiameterColoring.D3C65.SamplingCost19
