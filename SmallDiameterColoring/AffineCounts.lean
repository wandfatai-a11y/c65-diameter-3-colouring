import SmallDiameterColoring.AffineSampling

namespace SmallDiameterColoring
namespace Sampling

theorem nodup_perm {α : Type} [DecidableEq α] (xs ys : List α)
    (hx : xs.Nodup) (hy : ys.Nodup) (hmem : ∀ a, a ∈ xs ↔ a ∈ ys) : xs.Perm ys := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => exact List.Perm.nil
    | cons y ys => have hh := (hmem y).mpr (by simp); simp at hh
  | cons x xs ih =>
    have hn := List.nodup_cons.mp hx
    have hxy : x ∈ ys := (hmem x).mp (by simp)
    apply List.cons_perm_iff_perm_erase.mpr
    refine ⟨hxy,ih (ys.erase x) hn.2 (hy.erase x) ?_⟩
    intro a
    rw [hy.mem_erase_iff]
    constructor
    · intro ha
      exact ⟨(by intro he; exact hn.1 (he ▸ ha)),(hmem a).mp (by simp [ha])⟩
    · rintro ⟨hne,ha⟩
      exact (List.mem_cons.mp ((hmem a).mpr ha)).resolve_left hne

theorem map_permutation {α : Type} [DecidableEq α] (pool : List α)
    (hp : pool.Nodup) (hall : ∀ a, a ∈ pool) (f : α → α)
    (hi : ∀ a b, f a = f b → a = b) : (pool.map f).Perm pool := by
  apply nodup_perm _ _ (hp.map f (by intro a b hab he; exact hab (hi a b he))) hp
  intro a
  constructor
  · intro _; exact hall a
  · intro _
    obtain ⟨b,hb⟩ := finite_injective_surjective pool hp hall f hi a
    exact List.mem_map.mpr ⟨b,hall b,hb⟩

theorem product_count {α β : Type} (xs : List α) (ys : List β) (p : α → Bool) (q : β → Bool) :
    (xs.flatMap (fun x => ys.map (fun y => (x,y)))).countP (fun z => p z.1 && q z.2) =
      xs.countP p * ys.countP q := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.flatMap_cons,List.countP_append,List.countP_map,ih,List.countP_cons]
    cases hp : p x <;> simp [Function.comp_def,hp,Nat.add_mul,Nat.add_comm]

theorem fin_cut_count (p k : Nat) (hk : k ≤ p) :
    (List.finRange p).countP (fun x => decide (x.val < k)) = k := by
  induction p generalizing k with
  | zero =>
    have he : k = 0 := by omega
    subst k
    rfl
  | succ p ih =>
    by_cases hkp : k ≤ p
    · rw [List.finRange_succ_last,List.countP_append,List.countP_map,List.countP_singleton]
      have hlast : ¬ (Fin.last p).val < k := by simp; omega
      simp only [hlast,decide_false,Bool.false_eq_true,ite_false,Nat.add_zero]
      exact ih k hkp
    · have he : k = p+1 := by omega
      subst k
      have hlen : (List.finRange (p+1)).length = p+1 := List.length_finRange
      have hc : (List.finRange (p+1)).countP (fun x => decide (x.val < p+1)) =
          (List.finRange (p+1)).length := List.countP_eq_length.mpr (by
            intro x hx; exact decide_eq_true x.isLt)
      exact hc.trans hlen

theorem affine_rectangle_count {p : Nat} (hp : PrimeModulus p) (x y : Fin p) (hxy : x ≠ y)
    (k l : Nat) (hk : k ≤ p) (hl : l ≤ p) :
    (seeds p).countP (fun s => decide ((affine (by have := hp.1; omega) s x).val < k) &&
      decide ((affine (by have := hp.1; omega) s y).val < l)) = k*l := by
  have hp0 : 0 < p := by have := hp.1; omega
  have hi : ∀ a b, pairOutput hp0 x y a = pairOutput hp0 x y b → a = b := by
    intro a b h
    exact affine_pair_injective hp x y hxy a b (congrArg Prod.fst h) (congrArg Prod.snd h)
  have hperm := map_permutation (seeds p) (seeds_nodup p) seed_mem (pairOutput hp0 x y) hi
  have hh := hperm.countP_eq (fun v => decide (v.1.val < k) && decide (v.2.val < l))
  rw [List.countP_map] at hh
  change (seeds p).countP (fun s => decide ((affine hp0 s x).val < k) &&
    decide ((affine hp0 s y).val < l)) = _ at hh
  rw [hh]
  unfold seeds
  have hc := product_count (List.finRange p) (List.finRange p)
    (fun v => decide (v.val < k)) (fun v => decide (v.val < l))
  rw [hc,fin_cut_count p k hk,fin_cut_count p l hl]

theorem exists_other_label {p : Nat} (hp : 2 ≤ p) (x : Fin p) : ∃ y : Fin p, x ≠ y := by
  by_cases hx : x.val = 0
  · refine ⟨⟨1,by omega⟩,?_⟩
    intro he; have hv := congrArg Fin.val he; simp at hv; omega
  · refine ⟨⟨0,by omega⟩,?_⟩
    intro he; have hv := congrArg Fin.val he; simp at hv; omega

theorem affine_cut_count {p : Nat} (hp : PrimeModulus p) (x : Fin p) (k : Nat) (hk : k ≤ p) :
    (seeds p).countP (fun s => decide ((affine (by have := hp.1; omega) s x).val < k)) = k*p := by
  obtain ⟨y,hxy⟩ := exists_other_label hp.1 x
  have hh := affine_rectangle_count hp x y hxy k p hk (Nat.le_refl _)
  have hc : (seeds p).countP (fun s => decide ((affine (by have := hp.1; omega) s x).val < k)) =
      (seeds p).countP (fun s => decide ((affine (by have := hp.1; omega) s x).val < k) &&
        decide ((affine (by have := hp.1; omega) s y).val < p)) := by
    apply List.countP_congr
    intro s hs
    simp only [Bool.and_eq_true,decide_eq_true_eq]
    exact ⟨fun h => ⟨h,(affine _ s y).isLt⟩,fun h => h.1⟩
  exact hc.trans hh

def doubleSeeds (p : Nat) : List (Seed p × Seed p) :=
  (seeds p).flatMap fun left => (seeds p).map fun right => (left,right)

theorem doubleSeeds_length (p : Nat) : (doubleSeeds p).length = (p*p)*(p*p) := by
  unfold doubleSeeds
  rw [Exec.length_flatMap_const _ _ (seeds p).length (by intro x hx; simp),seeds_length]

-- The predicates may refer to the same physical vertex. The seed coordinates
-- remain independent because the sample space is a Cartesian product.
theorem independent_sides (p : Nat) (left right : Seed p → Bool) :
    (doubleSeeds p).countP (fun s => left s.1 && right s.2) =
      (seeds p).countP left * (seeds p).countP right :=
  product_count _ _ _ _

end Sampling
end SmallDiameterColoring
