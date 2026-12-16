import SmallDiameterColoring.AffineCounts
import Mathlib.Tactic

namespace SmallDiameterColoring.D3C65
open Sampling

-- C65 L07 uses affine BIJECTIONS; the old P^2 pool included slope zero.
def bijectiveSeeds (p : Nat) : List (Seed p) :=
  (seeds p).filter (fun s => decide (s.1.val ≠ 0))

theorem count_partition17 {α : Type} (xs : List α) (f g : α → Bool) :
    (xs.filter f).countP g + (xs.filter (fun x => !f x)).countP g = xs.countP g := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    cases hf : f x <;> cases hg : g x <;> simp [hf,hg,ih,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] <;> omega

theorem zero_count17 {p : Nat} (hp : 0 < p) :
    (List.finRange p).countP (fun x => decide (x.val=0))=1 := by
  have eqpred : (fun x : Fin p => decide (x.val=0))=(fun x => decide (x.val<1)) := by
    funext x
    by_cases hx : x.val=0
    · simp [hx]
    · have hn : ¬x.val<1 := by omega
      simp [hx,hn]
  rw [eqpred]
  exact fin_cut_count p 1 hp

theorem zero_row_count17 {p : Nat} (hp : 0 < p) (g : Fin p → Bool) :
    (seeds p).countP (fun s => decide (s.1.val=0) && g s.2) =
      (List.finRange p).countP g := by
  have h := product_count (List.finRange p) (List.finRange p)
    (fun a => decide (a.val=0)) g
  simpa only [seeds,zero_count17 hp,Nat.one_mul] using h

theorem affine_zero17 {p : Nat} (hp : 0 < p) (s : Seed p) (x : Fin p)
    (hs : s.1.val=0) : affine hp s x=s.2 := by
  apply Fin.ext
  simp [affine,hs,Nat.mod_eq_of_lt s.2.isLt]

theorem zero_cut_count17 {p : Nat} (hp : 0 < p) (x : Fin p) (j : Nat) (hj : j≤p) :
    (seeds p).countP (fun s => decide (s.1.val=0) && decide ((affine hp s x).val<j))=j := by
  have eqpred : (fun s : Seed p => decide (s.1.val=0) && decide ((affine hp s x).val<j))=
      (fun s => decide (s.1.val=0) && decide (s.2.val<j)) := by
    funext s
    by_cases hs : s.1.val=0
    · simp only [hs,decide_true,Bool.true_and,affine_zero17 hp s x hs]
    · simp [hs]
  rw [eqpred,zero_row_count17 hp (fun b => decide (b.val<j)),fin_cut_count p j hj]

theorem zero_pair_cut_count17 {p : Nat} (hp : 0 < p) (x y : Fin p) (j : Nat) (hj : j≤p) :
    (seeds p).countP (fun s => decide (s.1.val=0) &&
      (decide ((affine hp s x).val<j) && decide ((affine hp s y).val<j)))=j := by
  have eqpred : (fun s : Seed p => decide (s.1.val=0) &&
      (decide ((affine hp s x).val<j) && decide ((affine hp s y).val<j)))=
      (fun s => decide (s.1.val=0) && decide (s.2.val<j)) := by
    funext s
    by_cases hs : s.1.val=0
    · simp [hs,affine_zero17 hp s x hs,affine_zero17 hp s y hs]
    · simp [hs]
  rw [eqpred,zero_row_count17 hp (fun b => decide (b.val<j)),fin_cut_count p j hj]

theorem bijective_single_count17 {p : Nat} (hp : PrimeModulus p) (x : Fin p)
    (j : Nat) (hj : j≤p) :
    (bijectiveSeeds p).countP (fun s => decide ((affine (by have:=hp.1; omega) s x).val<j))=
      j*(p-1) := by
  have hp0 : 0<p := by have:=hp.1; omega
  have part := count_partition17 (seeds p) (fun s => decide (s.1.val≠0))
    (fun s => decide ((affine hp0 s x).val<j))
  have zero : ((seeds p).filter (fun s => !decide (s.1.val≠0))).countP
      (fun s => decide ((affine hp0 s x).val<j))=j := by
    simpa [List.countP_filter,Bool.and_comm] using zero_cut_count17 hp0 x j hj
  rw [zero,affine_cut_count hp x j hj] at part
  change (bijectiveSeeds p).countP _+j=j*p at part
  rw [Nat.mul_sub_left_distrib]
  simp only [Nat.mul_one]
  omega

theorem bijective_pair_count17 {p : Nat} (hp : PrimeModulus p) (x y : Fin p) (hxy : x≠y)
    (j : Nat) (hj : j≤p) :
    (bijectiveSeeds p).countP (fun s => decide ((affine (by have:=hp.1; omega) s x).val<j) &&
      decide ((affine (by have:=hp.1; omega) s y).val<j))=j*(j-1) := by
  have hp0 : 0<p := by have:=hp.1; omega
  have part := count_partition17 (seeds p) (fun s => decide (s.1.val≠0))
    (fun s => decide ((affine hp0 s x).val<j) && decide ((affine hp0 s y).val<j))
  have zero : ((seeds p).filter (fun s => !decide (s.1.val≠0))).countP
      (fun s => decide ((affine hp0 s x).val<j) && decide ((affine hp0 s y).val<j))=j := by
    simpa [List.countP_filter,Bool.and_comm] using zero_pair_cut_count17 hp0 x y j hj
  rw [zero,affine_rectangle_count hp x y hxy j j hj hj] at part
  change (bijectiveSeeds p).countP _+j=j*j at part
  rw [Nat.mul_sub_left_distrib]
  simp only [Nat.mul_one]
  omega

theorem bijectiveSeeds_length17 {p : Nat} (hp : PrimeModulus p) :
    (bijectiveSeeds p).length=p*(p-1) := by
  obtain ⟨x⟩ : Nonempty (Fin p) := ⟨⟨0,by have:=hp.1; omega⟩⟩
  have hh := bijective_single_count17 hp x p (Nat.le_refl _)
  simpa only [(affine (by have:=hp.1; omega) _ x).isLt,decide_true,List.countP_true] using hh

theorem bijectiveSeeds_nodup17 (p : Nat) : (bijectiveSeeds p).Nodup :=
  (seeds_nodup p).filter _

theorem bijective_seed_slope17 {p : Nat} {s : Seed p} (hs : s∈bijectiveSeeds p) :
    s.1.val≠0 := by simpa [bijectiveSeeds] using (List.mem_filter.mp hs).2

theorem affine_injective_nonzero17 {p : Nat} (hp : PrimeModulus p) (s : Seed p)
    (hs : s.1.val≠0) : Function.Injective (affine (by have:=hp.1; omega) s) := by
  intro x y h
  by_contra hxy
  have hp0 : 0<p := by have:=hp.1; omega
  let t : Seed p := (⟨0,hp0⟩,affine hp0 s x)
  have hx : affine hp0 s x=affine hp0 t x := by
    rw [affine_zero17 hp0 t x rfl]
  have hy : affine hp0 s y=affine hp0 t y := by
    rw [affine_zero17 hp0 t y rfl]
    exact h.symm
  have same := affine_pair_injective hp x y hxy s t hx hy
  exact hs (congrArg (fun u : Seed p => u.1.val) same)

theorem bijective_full_sample_count17 {p : Nat} (hp : PrimeModulus p)
    (s : Seed p) (hs : s.1.val≠0) (j : Nat) (hj : j≤p) :
    (List.finRange p).countP (fun x => decide ((affine (by have:=hp.1; omega) s x).val<j))=j := by
  have perm := map_permutation (List.finRange p) (Exec.finRange_nodup p)
    (fun x => List.mem_ofFn.mpr ⟨x,rfl⟩) (affine (by have:=hp.1; omega) s)
    (fun x y h => affine_injective_nonzero17 hp s hs h)
  have count := perm.countP_eq (fun x => decide (x.val<j))
  rw [List.countP_map,fin_cut_count p j hj] at count
  exact count

def sampleLabels17 {p : Nat} (hp : 0<p) (pool : List (Fin p)) (s : Seed p) (j : Nat) : List (Fin p) :=
  pool.filter (fun x => decide ((affine hp s x).val<j))

theorem bijective_sample_size17 {p : Nat} (hp : PrimeModulus p) (pool : List (Fin p))
    (hn : pool.Nodup) (s : Seed p) (hs : s∈bijectiveSeeds p) (j : Nat) (hj : j≤p) :
    (sampleLabels17 (by have:=hp.1; omega) pool s j).length≤j := by
  have hp0 : 0<p := by have:=hp.1; omega
  let all := sampleLabels17 hp0 (List.finRange p) s j
  have hlen : all.length=j := by
    simpa only [all,sampleLabels17,←List.countP_eq_length_filter] using
      bijective_full_sample_count17 hp s (bijective_seed_slope17 hs) j hj
  apply (show (sampleLabels17 hp0 pool s j).length≤all.length from ?_).trans (Nat.le_of_eq hlen)
  apply Exec.nodup_length_le_subset
  · exact hn.filter _
  · intro x hx
    obtain ⟨_,cut⟩ := List.mem_filter.mp hx
    exact List.mem_filter.mpr ⟨List.mem_ofFn.mpr ⟨x,rfl⟩,cut⟩

end SmallDiameterColoring.D3C65
