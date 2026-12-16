import SmallDiameterColoring.UsefulRoots

namespace SmallDiameterColoring
namespace Sampling

-- Positive prime-element characterization in Z. This is a hypothesis, not a
-- declaration of any unproved existence theorem (Bertrand is still separate).
def PrimeModulus (p : Nat) : Prop :=
  2 ≤ p ∧ ∀ a b : Int, (p : Int) ∣ a*b → (p : Int) ∣ a ∨ (p : Int) ∣ b

abbrev Seed (p : Nat) := Fin p × Fin p

def affine {p : Nat} (hp : 0 < p) (seed : Seed p) (x : Fin p) : Fin p :=
  ⟨(seed.1.val*x.val+seed.2.val)%p,Nat.mod_lt _ hp⟩

theorem fin_eq_of_dvd_sub {p : Nat} (a b : Fin p)
    (h : (p : Int) ∣ (a.val : Int)-(b.val : Int)) : a = b := by
  have ha := a.isLt; have hb := b.isLt
  have he := (Int.emod_eq_emod_iff_emod_sub_eq_zero).mpr (Int.emod_eq_zero_of_dvd h)
  have hma : (a.val : Int) % (p : Int) = (a.val : Int) :=
    Int.emod_eq_of_lt (by omega) (by omega)
  have hmb : (b.val : Int) % (p : Int) = (b.val : Int) :=
    Int.emod_eq_of_lt (by omega) (by omega)
  rw [hma,hmb] at he
  exact Fin.ext (by omega)

theorem difference_product (p B D C F X Y : Int)
    (hx : (B*X+D)%p = (C*X+F)%p) (hy : (B*Y+D)%p = (C*Y+F)%p) :
    p ∣ (B-C)*(X-Y) := by
  have hdx := Int.dvd_of_emod_eq_zero (Int.emod_eq_emod_iff_emod_sub_eq_zero.mp hx)
  have hdy := Int.dvd_of_emod_eq_zero (Int.emod_eq_emod_iff_emod_sub_eq_zero.mp hy)
  have hs := Int.dvd_sub hdx hdy
  have he : ((B*X+D)-(C*X+F))-((B*Y+D)-(C*Y+F)) = (B-C)*(X-Y) := by
    simp only [Int.sub_mul,Int.mul_sub]
    omega
  exact he ▸ hs

theorem affine_cast {p : Nat} (hp : 0 < p) (seed : Seed p) (x : Fin p) :
    ((affine hp seed x).val : Int) =
      (((seed.1.val : Int)*(x.val : Int)+(seed.2.val : Int)) % (p : Int)) := by
  simp only [affine,Int.ofNat_emod,Int.natCast_add,Int.natCast_mul]

theorem affine_pair_injective {p : Nat} (hp : PrimeModulus p) (x y : Fin p) (hxy : x ≠ y)
    (s t : Seed p)
    (hx : affine (by have := hp.1; omega) s x = affine (by have := hp.1; omega) t x)
    (hy : affine (by have := hp.1; omega) s y = affine (by have := hp.1; omega) t y) : s = t := by
  have hp0 : 0 < p := by have := hp.1; omega
  have hix := congrArg (fun z : Fin p => (z.val : Int)) hx
  have hiy := congrArg (fun z : Fin p => (z.val : Int)) hy
  simp only [affine_cast] at hix hiy
  have hd := difference_product (p : Int) s.1.val s.2.val t.1.val t.2.val x.val y.val hix hiy
  have hslope : s.1 = t.1 := by
    rcases hp.2 _ _ hd with hst | hxy'
    · exact fin_eq_of_dvd_sub _ _ hst
    · exact False.elim (hxy (fin_eq_of_dvd_sub _ _ hxy'))
  have hoffset : s.2 = t.2 := by
    have he : (s.1.val : Int) = (t.1.val : Int) := congrArg (fun z : Fin p => (z.val : Int)) hslope
    rw [he] at hix
    have hh := (Int.emod_add_cancel_left).mp hix
    have hd' := Int.dvd_of_emod_eq_zero (Int.emod_eq_emod_iff_emod_sub_eq_zero.mp hh)
    exact fin_eq_of_dvd_sub _ _ hd'
  exact Prod.ext hslope hoffset

def seeds (p : Nat) : List (Seed p) :=
  (List.finRange p).flatMap fun b => (List.finRange p).map fun d => (b,d)

theorem seed_mem {p : Nat} (s : Seed p) : s ∈ seeds p := by
  exact List.mem_flatMap.mpr ⟨s.1,List.mem_ofFn.mpr ⟨s.1,rfl⟩,
    List.mem_map.mpr ⟨s.2,List.mem_ofFn.mpr ⟨s.2,rfl⟩,rfl⟩⟩

theorem seeds_length (p : Nat) : (seeds p).length = p*p := by
  unfold seeds
  rw [Exec.length_flatMap_const _ _ p (by intro b hb; simp)]
  simp

theorem zero_slope_included {p : Nat} (hp : 0 < p) (d : Fin p) :
    (⟨0,hp⟩,d) ∈ seeds p := seed_mem _

theorem pairs_nodup {α β : Type} (xs : List α) (ys : List β) (hx : xs.Nodup) (hy : ys.Nodup) :
    (xs.flatMap (fun x => ys.map (fun y => (x,y)))).Nodup := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have hn := List.nodup_cons.mp hx
    rw [List.flatMap_cons]
    apply List.pairwise_append.mpr
    refine ⟨hy.map (fun y => (x,y)) (by intro a b hab he; exact hab (congrArg Prod.snd he)),ih hn.2,?_⟩
    intro a ha b hb he
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp ha
    obtain ⟨z,hz,hb⟩ := List.mem_flatMap.mp hb
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hb
    have hzx : x = z := congrArg Prod.fst he
    exact hn.1 (hzx ▸ hz)

theorem seeds_nodup (p : Nat) : (seeds p).Nodup :=
  pairs_nodup _ _ (Exec.finRange_nodup p) (Exec.finRange_nodup p)

theorem finite_injective_surjective {α : Type} [DecidableEq α] (pool : List α)
    (hu : pool.Nodup) (hall : ∀ x, x ∈ pool) (f : α → α)
    (hi : ∀ x y, f x = f y → x = y) : ∀ z, ∃ x, f x = z := by
  classical
  intro z
  by_cases hz : z ∈ pool.map f
  · obtain ⟨x,hx,he⟩ := List.mem_map.mp hz; exact ⟨x,he⟩
  · have hnd : (z :: pool.map f).Nodup :=
      List.nodup_cons.mpr ⟨hz,hu.map f (by intro a b hab he; exact hab (hi a b he))⟩
    have hl := Exec.nodup_length_le_subset (z :: pool.map f) pool hnd (by intro a ha; exact hall a)
    simp only [List.length_cons,List.length_map] at hl
    omega

def pairOutput {p : Nat} (hp : 0 < p) (x y : Fin p) (s : Seed p) : Seed p :=
  (affine hp s x,affine hp s y)

theorem affine_pair_bijection {p : Nat} (hp : PrimeModulus p) (x y : Fin p) (hxy : x ≠ y) :
    ∀ a b : Fin p, ∃ seed : Seed p,
      (affine (by have := hp.1; omega) seed x = a ∧ affine (by have := hp.1; omega) seed y = b) ∧
      ∀ t : Seed p, (affine (by have := hp.1; omega) t x = a ∧ affine (by have := hp.1; omega) t y = b) → t = seed := by
  have hp0 : 0 < p := by have := hp.1; omega
  have hi : ∀ s t, pairOutput hp0 x y s = pairOutput hp0 x y t → s = t := by
    intro s t h
    exact affine_pair_injective hp x y hxy s t (congrArg Prod.fst h) (congrArg Prod.snd h)
  intro a b
  obtain ⟨seed,hseed⟩ := finite_injective_surjective (seeds p) (seeds_nodup p) seed_mem (pairOutput hp0 x y) hi (a,b)
  refine ⟨seed,⟨congrArg Prod.fst hseed,congrArg Prod.snd hseed⟩,?_⟩
  intro t ht
  exact affine_pair_injective hp x y hxy t seed (ht.1.trans (congrArg Prod.fst hseed).symm)
    (ht.2.trans (congrArg Prod.snd hseed).symm)

end Sampling
end SmallDiameterColoring
