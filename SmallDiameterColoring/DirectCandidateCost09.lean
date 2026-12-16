import SmallDiameterColoring.FamilyConstructionCost09
import SmallDiameterColoring.FinalEnumerationExponent

namespace SmallDiameterColoring
namespace Sampling

def candidateDirectBudget (n : Nat) : Nat := seedBudget n (K*n)+100*(n+1)^2+13

theorem rawCandidatesC_actual_bound {n : Nat} (g : Exec.EGraph n) (s : Exec.State n)
    (family : List (List (Fin n))) (hs : s.length ≤ 3*n) (he : g.edges.length ≤ n*n)
    (hb : ∀ vertices ∈ family, vertices.length ≤ K*n) :
    (rawCandidatesC g s family).2 ≤
      (rawCandidates g s family).length*(seedBudget n (K*n)+6)+1 := by
  change (Costed.flatMapM (seedCandidatesC g s) family).2 ≤ _
  induction family with
  | nil => simp [Costed.flatMapM,rawCandidates]
  | cons vertices tail ih =>
    have hv := hb vertices (by simp)
    have ht := ih (by intro v hm; exact hb v (by simp [hm]))
    have hc := seedCandidatesC_bound g s vertices vertices.length (Nat.le_refl _) hs he
    have hmono : seedBudget n vertices.length ≤ seedBudget n (K*n) := by
      unfold seedBudget
      gcongr
    have hmul := Nat.mul_le_mul_left (3^vertices.length) hmono
    have hlen : (seedCandidatesC g s vertices).1.length=3^vertices.length := by
      rw [seedCandidatesC_value,List.length_map,colorings_length]
    have hpos : 1 ≤ 3^vertices.length := Nat.one_le_pow _ _ (by decide)
    simp only [Costed.flatMapM,(Exec.appendC_spec _ _).2,hlen,
      rawCandidates,List.flatMap_cons,List.length_append,List.length_map,colorings_length] at ht ⊢
    nlinarith

theorem candidatesC_actual_bound {n : Nat} (g : Exec.EGraph n) (s : Exec.State n)
    (family : List (List (Fin n))) (hs : s.length ≤ 3*n) (he : g.edges.length ≤ n*n)
    (hb : ∀ vertices ∈ family, vertices.length ≤ K*n) :
    (candidatesC g s family).2 ≤ ((rawCandidates g s family).length+1)*candidateDirectBudget n := by
  have hr := rawCandidatesC_actual_bound g s family hs he hb
  have hf := Costed.filterM_bound (progressC s) (rawCandidatesC g s family).1 (100*(n+1)^2) (by
    intro t ht
    apply progressC_polynomial s t hs
    rw [rawCandidatesC_value] at ht
    obtain ⟨vertices,hv,ht⟩ := List.mem_flatMap.mp ht
    obtain ⟨guess,hg,rfl⟩ := List.mem_map.mp ht
    exact Nat.le_trans (Exec.saturate_spec g (Exec.pin s vertices guess)).2.2.1
      (Nat.le_trans (List.length_filter_le _ _) hs))
  rw [rawCandidatesC_value] at hf
  simp only [candidatesC,candidateDirectBudget,rawCandidatesC_value]
  nlinarith

theorem fullFamily_candidatesC_actual_bound {n : Nat} (g : Exec.EGraph n) (s : Exec.State n)
    (p : Nat) (hp : 0 < p) (hm : 0 < Exec.mu s)
    (hs : s.length ≤ 3*n) (he : g.edges.length ≤ n*n) :
    (candidatesC g s (fullFamily g s p hp)).2 ≤
      ((rawCandidates g s (fullFamily g s p hp)).length+1)*candidateDirectBudget n := by
  apply candidatesC_actual_bound g s _ hs he
  intro vertices hv
  have hb := fullFamily_all_seeds_small g s p hp hm vertices hv
  have hr : D2.R (Exec.mu s) ≤ n :=
    Nat.le_trans (D2.cubeCeil_spec _).2.1 (D2.mu_le_vertices s)
  exact hb.trans (Nat.mul_le_mul_left K hr)

end Sampling
end SmallDiameterColoring
