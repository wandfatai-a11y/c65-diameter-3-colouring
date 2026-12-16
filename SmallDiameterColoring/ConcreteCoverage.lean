import SmallDiameterColoring.CapacitySampling
import SmallDiameterColoring.SamplingEnumeration
import SmallDiameterColoring.FailureBounds

namespace SmallDiameterColoring
namespace Sampling

def select {n : Nat} (s : Exec.State n) (p : Nat) (hp0 : 0 < p)
    (cut : Nat) (seed : Seed p) (v : Fin n) : Bool :=
  decide ((affine hp0 seed (rawLabel s p hp0 v)).val < cut)

def coveredOrigins {n : Nat} (ps : Capacity.Pairs n) (useful : List (Fin n))
    (selected : Fin n → Bool) : List (Fin n) :=
  ((usefulPairs ps useful).filter fun pair => selected pair.2).map Prod.fst

theorem coveredOrigins_mem {n : Nat} (ps : Capacity.Pairs n) (useful : List (Fin n))
    (selected : Fin n → Bool) (u : Fin n) :
    u ∈ coveredOrigins ps useful selected ↔ ∃ z, (u,z) ∈ ps ∧ u ∈ useful ∧ selected z = true := by
  simp only [coveredOrigins,usefulPairs,List.mem_map,List.mem_filter,decide_eq_true_eq]
  constructor
  · rintro ⟨⟨v,z⟩,⟨⟨hp,hu⟩,hz⟩,he⟩
    cases he
    exact ⟨z,hp,hu,hz⟩
  · rintro ⟨z,hp,hu,hz⟩
    exact ⟨(u,z),⟨⟨hp,hu⟩,hz⟩,rfl⟩

theorem coveredOrigins_nodup {n : Nat} (ps : Capacity.Pairs n) (useful : List (Fin n))
    (selected : Fin n → Bool) (h : (ps.map Prod.fst).Nodup) :
    (coveredOrigins ps useful selected).Nodup := by
  have hs : List.Sublist ((usefulPairs ps useful).map Prod.fst) (ps.map Prod.fst) :=
    List.Sublist.map _ List.filter_sublist
  have ht : List.Sublist (coveredOrigins ps useful selected) ((usefulPairs ps useful).map Prod.fst) :=
    List.Sublist.map _ List.filter_sublist
  exact ht.nodup (hs.nodup h)

theorem selected_load {n : Nat} (ps : Capacity.Pairs n) (selected : Fin n → Bool) (z : Fin n) :
    Capacity.load (ps.filter fun pair => selected pair.2) z =
      Capacity.load ps z * (if selected z then 1 else 0) := by
  induction ps with
  | nil => simp [Capacity.load]
  | cons pair ps ih =>
    by_cases he : pair.2 = z
    · cases hz : selected z <;> simp [List.filter_cons,Capacity.load_cons,ih,he,hz,Nat.add_mul]
    · cases hz : selected z <;> cases hp : selected pair.2 <;>
        simp [List.filter_cons,Capacity.load_cons,ih,he,hz,hp]

theorem coveredOrigins_length {n : Nat} (anchors : List (Fin n)) (ps : Capacity.Pairs n)
    (useful : List (Fin n)) (selected : Fin n → Bool) (ha : anchors.Nodup)
    (hp : ∀ pair ∈ ps, pair.2 ∈ anchors) :
    (coveredOrigins ps useful selected).length =
      Exec.sumOn anchors (fun z => usefulWeight ps useful z * (if selected z then 1 else 0)) := by
  rw [coveredOrigins,List.length_map]
  have hh := sumLoads_exact anchors ((usefulPairs ps useful).filter fun pair => selected pair.2) ha (by
    intro pair hm
    exact hp pair (List.mem_filter.mp (List.mem_filter.mp hm).1).1)
  rw [← hh]
  apply sum_congr
  intro z hz
  exact selected_load _ selected z

theorem select_single {n : Nat} (s : Exec.State n) (p : Nat) (hp0 : 0 < p)
    (hp : PrimeModulus p) (cut : Nat) (hc : cut ≤ p) (v : Fin n) :
    (seeds p).countP (fun seed => select s p hp0 cut seed v) = cut*p :=
  sample_single_count s p hp v cut hc

theorem select_pair {n : Nat} (s : Exec.State n) (p : Nat) (hp0 : 0 < p)
    (hp : PrimeModulus p) (hb : Exec.mu s ≤ p) (cut : Nat) (hc : cut ≤ p)
    (u v : Fin n) (hu : Exec.Ternary s u) (hv : Exec.Ternary s v) (hne : u ≠ v) :
    (seeds p).length * (seeds p).countP (fun seed =>
      select s p hp0 cut seed u && select s p hp0 cut seed v) = (cut*p)*(cut*p) := by
  unfold select
  rw [seeds_length,sample_pair_count s p hp hb u v hu hv hne cut hc]
  simp [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm]

theorem concrete_second_moment {n : Nat} (s : Exec.State n) (p : Nat) (hp0 : 0 < p)
    (hp : PrimeModulus p) (hb : Exec.mu s ≤ p) (vertices : List (Fin n))
    (hnd : vertices.Nodup) (hv : ∀ v ∈ vertices, Exec.Ternary s v)
    (weight : Fin n → Nat) (bound cut : Nat) (hw : ∀ v ∈ vertices, weight v ≤ bound)
    (hc : cut ≤ p) :
    (seeds p).length * Exec.sumOn (seeds p) (fun seed =>
      covered vertices weight (select s p hp0 cut) seed * covered vertices weight (select s p hp0 cut) seed) ≤
    (Exec.sumOn (seeds p) (covered vertices weight (select s p hp0 cut)))^2 +
      bound*(seeds p).length*Exec.sumOn (seeds p) (covered vertices weight (select s p hp0 cut)) := by
  simpa only [Nat.pow_two] using weighted_second_moment_bound (seeds p) vertices weight
    (select s p hp0 cut) (cut*p) bound hnd hw
    (by intro v hvm; exact select_single s p hp0 hp cut hc v)
    (by intro u hum v hvm hne; exact select_pair s p hp0 hp hb cut hc u v (hv u hum) (hv v hvm) hne)

end Sampling
end SmallDiameterColoring

