import SmallDiameterColoring.SamplingBounds

namespace SmallDiameterColoring
namespace Sampling

theorem covered_unit {Ω I : Type} (vertices : List I) (selected : Ω → I → Bool) (seed : Ω) :
    covered vertices (fun _ => 1) selected seed = vertices.countP (selected seed) := by
  simp only [covered,Nat.one_mul]
  exact Exec.sumOn_indicator vertices _

theorem selection_mean {n : Nat} (s : Exec.State n) (p : Nat) (hp0 : 0 < p)
    (hp : PrimeModulus p) (cut : Nat) (hc : cut ≤ p) (vertices : List (Fin n)) :
    Exec.sumOn (seeds p) (fun seed => vertices.countP (select s p hp0 cut seed)) =
      vertices.length*(cut*p) := by
  have hh := covered_mean_numerator (seeds p) vertices (fun _ => 1) (select s p hp0 cut)
    (cut*p) (by intro v hv; exact select_single s p hp0 hp cut hc v)
  have he : covered vertices (fun _ => 1) (select s p hp0 cut) =
      (fun seed => vertices.countP (select s p hp0 cut seed)) := funext (covered_unit vertices _ )
  rw [he] at hh
  rw [sum_constant] at hh
  simpa [Nat.mul_comm] using hh

def pairMiss {n : Nat} (s : Exec.State n) (p : Nat) (hp0 : 0 < p)
    (ps : Capacity.Pairs n) (useful : List (Fin n)) (left right : Seed p) : Bool :=
  decide ((coveredOrigins ps useful (select s p hp0 (rightCutoff p (Exec.mu s)) right)).countP
    (select s p hp0 (leftCutoff p (Exec.mu s)) left) = 0)

theorem assigned_target_failure {n : Nat} (s : Exec.State n) (p : Nat) (hp0 : 0 < p)
    (hp : PrimeModulus p) (hb : Exec.mu s ≤ p) (hl : cutoffM0 ≤ Exec.mu s)
    (anchors useful : List (Fin n)) (ps : Capacity.Pairs n)
    (ha : anchors.Nodup) (hu : useful.Nodup) (hps : (ps.map Prod.fst).Nodup)
    (he : ∀ pair ∈ ps, pair.2 ∈ anchors)
    (hat : ∀ v ∈ anchors, Exec.Ternary s v) (hut : ∀ v ∈ useful, Exec.Ternary s v)
    (hw : ∀ z ∈ anchors, usefulWeight ps useful z ≤ D2.D (Exec.mu s))
    (hmany : Exec.mu s ≤ 12*(Exec.assignedUseful useful ps).length) :
    32*(doubleSeeds p).countP (fun seed => pairMiss s p hp0 ps useful seed.1 seed.2) <
      (doubleSeeds p).length := by
  let measure := Exec.mu s
  let kl := leftCutoff p measure
  let kr := rightCutoff p measure
  let N := (seeds p).length
  let weight := usefulWeight ps useful
  let X := fun right => (coveredOrigins ps useful (select s p hp0 kr right)).length
  let S := Exec.sumOn (seeds p) X
  let bad := fun right => decide (2*(N*X right) < S)
  have hm : 0 < measure := by
    have hc : 0 < cutoffM0 := by decide
    omega
  have hN : 0 < N := by dsimp [N]; rw [seeds_length]; exact Nat.mul_pos hp0 hp0
  have hD : 0 < D2.D measure := D2.cubeCeil_positive _ (Nat.pow_pos hm)
  have hcuts := cutoffs_valid p measure hl
  have hX : X = covered anchors weight (select s p hp0 kr) := by
    funext right
    exact coveredOrigins_length anchors ps useful _ ha he
  have hweights : Exec.sumOn anchors weight = (Exec.assignedUseful useful ps).length := by
    exact (sumLoads_exact anchors (usefulPairs ps useful) ha (by
      intro pair hpairs; exact he pair (List.mem_filter.mp hpairs).1)).trans
      (usefulPairs_length ps useful hps hu)
  have hS : S = kr*p*(Exec.assignedUseful useful ps).length := by
    dsimp only [S]
    rw [hX,covered_mean_numerator (seeds p) anchors weight (select s p hp0 kr) (kr*p)
      (by intro v hv; exact select_single s p hp0 hp kr hcuts.2 v),hweights]
  have hmean : a*D2.D measure*N ≤ 12*S := by
    rw [hS]
    simpa only [N,seeds_length,Nat.mul_assoc] using right_mean_minimum p measure _ hm hmany
  have hSpos : 0 < S := by
    have hh : 0 < a*D2.D measure*N := Nat.mul_pos (Nat.mul_pos (by decide : 0 < a) hD) hN
    omega
  have htail : S*(seeds p).countP bad ≤ 4*D2.D measure*N*N := by
    have ht := weighted_lower_tail (seeds p) anchors weight (select s p hp0 kr) (kr*p)
      (D2.D measure) ha hw
      (by intro v hv; exact select_single s p hp0 hp kr hcuts.2 v)
      (by intro u hum v hvm hne; exact select_pair s p hp0 hp hb kr hcuts.2 u v (hat u hum) (hat v hvm) hne)
      (by simpa only [← hX] using hSpos)
    simpa only [← hX] using ht
  have hbad : a*(seeds p).countP bad ≤ 48*N :=
    right_failure_scale N (D2.D measure) S _ hN hD hmean htail
  have hleft : ∀ right ∈ seeds p, bad right = false →
      a*a*(seeds p).countP (fun left => pairMiss s p hp0 ps useful left right) ≤ 24*N := by
    intro right hright hgood
    let vertices := coveredOrigins ps useful (select s p hp0 kr right)
    let Y := fun left => vertices.countP (select s p hp0 kl left)
    let T := Exec.sumOn (seeds p) Y
    have hrightmean : a*D2.D measure ≤ 24*vertices.length := by
      have hg : S ≤ 2*(N*X right) := by
        have hh : ¬ 2*(N*X right) < S := by simpa only [bad,decide_eq_false_iff_not] using hgood
        omega
      have hh := Nat.le_trans hmean (Nat.mul_le_mul_left 12 hg)
      apply Nat.le_of_mul_le_mul_right (c := N) _ hN
      simpa [vertices,X,Nat.mul_comm,Nat.mul_left_comm,← Nat.mul_assoc] using hh
    have hT : T = vertices.length*(kl*p) := selection_mean s p hp0 hp kl hcuts.1 vertices
    have hlower : a*a*N ≤ 24*T := by
      rw [hT]
      simpa [N,seeds_length,Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using
        left_after_right_mean p measure vertices.length hp0 hm hrightmean
    have hTpos : 0 < T := by
      have hh : 0 < a*a*N := Nat.mul_pos (Nat.mul_pos (by decide : 0 < a) (by decide : 0 < a)) hN
      omega
    have hnd : vertices.Nodup := coveredOrigins_nodup ps useful _ hps
    have hv : ∀ v ∈ vertices, Exec.Ternary s v := by
      intro v hvm
      obtain ⟨z,hpz,huv,hz⟩ := (coveredOrigins_mem ps useful _ v).mp hvm
      exact hut v huv
    have hmoment := concrete_second_moment s p hp0 hp hb vertices hnd hv (fun _ => 1) 1 kl
      (by intro v hvm; exact Nat.le_refl _) hcuts.1
    have hcovered : covered vertices (fun _ => 1) (select s p hp0 kl) = Y :=
      funext (covered_unit vertices _)
    rw [hcovered] at hmoment
    simp only [Nat.pow_two,Nat.one_mul] at hmoment
    have hzero := zero_tail_from_moments (seeds p) Y hTpos hmoment
    exact left_failure_scale N T _ hN hlower hzero
  have hmixed := mixed_failure_bound (seeds p) (seeds p) (pairMiss s p hp0 ps useful) bad hbad hleft
  have htotal : 0 < (doubleSeeds p).length := by rw [doubleSeeds_length]; exact Nat.mul_pos (Nat.mul_pos hp0 hp0) (Nat.mul_pos hp0 hp0)
  apply failure_below_one_thirty_second _ _ htotal
  simpa only [doubleSeeds_length,N,seeds_length] using hmixed

end Sampling
end SmallDiameterColoring
