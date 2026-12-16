import SmallDiameterColoring.C65Weighted17

namespace SmallDiameterColoring.D3C65
set_option maxHeartbeats 800000
open Sampling
open scoped BigOperators

def coveredQ17 {Ω I : Type} (labels : Finset I) (weight : I → ℚ)
    (selected : Ω → I → Bool) (s : Ω) : ℚ :=
  ∑i∈labels,if selected s i then weight i else 0

private theorem swapListFin17 {Ω I : Type} (outcomes : List Ω) (labels : Finset I)
    (f : Ω → I → ℚ) :
    (outcomes.map (fun s => ∑i∈labels,f s i)).sum=
      ∑i∈labels,(outcomes.map (fun s => f s i)).sum := by
  induction outcomes with
  | nil => simp
  | cons s ss ih => simp only [List.map_cons,List.sum_cons,ih,Finset.sum_add_distrib]

theorem coveredQ_sum17 {Ω I : Type} (outcomes : List Ω) (labels : Finset I)
    (weight : I → ℚ) (selected : Ω → I → Bool) :
    (outcomes.map (coveredQ17 labels weight selected)).sum=
      ∑i∈labels,weight i*(outcomes.countP (fun s => selected s i):ℚ) := by
  unfold coveredQ17
  rw [swapListFin17]
  apply Finset.sum_congr rfl
  intro i hi
  rw [rational_indicator_sum17]
  ring

theorem coveredQ_square_sum17 {Ω I : Type} (outcomes : List Ω) (labels : Finset I)
    (weight : I → ℚ) (selected : Ω → I → Bool) :
    (outcomes.map (fun s => (coveredQ17 labels weight selected s)^2)).sum=
      ∑i∈labels,∑k∈labels,weight i*weight k*
        (outcomes.countP (fun s => selected s i && selected s k):ℚ) := by
  have expansion : ∀s,(coveredQ17 labels weight selected s)^2=
      ∑i∈labels,∑k∈labels,if selected s i && selected s k then weight i*weight k else 0 := by
    intro s
    unfold coveredQ17
    rw [pow_two,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i hi
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k hk
    cases selected s i <;> cases selected s k <;> simp
  simp_rw [expansion]
  rw [swapListFin17]
  apply Finset.sum_congr rfl
  intro i hi
  rw [swapListFin17]
  apply Finset.sum_congr rfl
  intro k hk
  rw [rational_indicator_sum17]
  ring

theorem rational_negative_second_moment17 {Ω I : Type} [DecidableEq I]
    (outcomes : List Ω) (labels : Finset I) (weight : I → ℚ)
    (selected : Ω → I → Bool) (single : Nat) (D : ℚ)
    (nonneg : ∀i∈labels,0≤weight i) (cap : ∀i∈labels,weight i≤D)
    (marginal : ∀i∈labels,outcomes.countP (fun s => selected s i)=single)
    (joint : ∀i∈labels,∀k∈labels,i≠k →
      outcomes.length*outcomes.countP (fun s => selected s i && selected s k)≤single*single) :
    (outcomes.length:ℚ)*(outcomes.map (fun s => (coveredQ17 labels weight selected s)^2)).sum≤
      (single:ℚ)^2*(∑i∈labels,weight i)^2+
      (outcomes.length:ℚ)*single*D*(∑i∈labels,weight i) := by
  rw [coveredQ_square_sum17]
  let N : ℚ := outcomes.length
  let S : ℚ := single
  have point : ∀i∈labels,∀k∈labels,
      N*(weight i*weight k*(outcomes.countP (fun s => selected s i && selected s k):ℚ))≤
        S^2*(weight i*weight k)+(if i=k then N*S*(weight i)^2 else 0) := by
    intro i hi k hk
    by_cases eq : i=k
    · subst k
      have singleCount : outcomes.countP (fun s => selected s i && selected s i)=single := by
        simpa only [Bool.and_self] using marginal i hi
      rw [singleCount]
      simp only [ite_true]
      have nn : 0≤S^2*(weight i*weight i) := mul_nonneg (sq_nonneg _) (mul_self_nonneg _)
      dsimp [S]
      nlinarith
    · simp only [eq,ite_false,add_zero]
      have pair : N*(outcomes.countP (fun s => selected s i && selected s k):ℚ)≤S^2 := by
        dsimp [N,S]
        rw [pow_two]
        exact_mod_cast joint i hi k hk eq
      have h := mul_le_mul_of_nonneg_right pair (mul_nonneg (nonneg i hi) (nonneg k hk))
      nlinarith
  have inner := Finset.sum_le_sum (fun i hi => Finset.sum_le_sum (fun k hk => point i hi k hk))
  simp only [←Finset.mul_sum,Finset.sum_add_distrib,Finset.sum_ite_eq',Finset.mem_coe] at inner
  have squareSum : (∑i∈labels,∑k∈labels,weight i*weight k)=(∑i∈labels,weight i)^2 := by
    simp only [←Finset.mul_sum,←Finset.sum_mul,pow_two]
  have squareSum' : (∑i∈labels,weight i*(∑k∈labels,weight k))=(∑i∈labels,weight i)^2 := by
    rw [←Finset.sum_mul,pow_two]
  have diagEq : (∑i∈labels,∑k∈labels,if i=k then N*S*(weight i)^2 else 0)=
      N*S*(∑i∈labels,(weight i)^2) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    simp [hi]
  rw [squareSum',diagEq] at inner
  have diag : (∑i∈labels,(weight i)^2)≤D*(∑i∈labels,weight i) := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i hi
    nlinarith [nonneg i hi,cap i hi]
  have paid := mul_le_mul_of_nonneg_left diag (show 0≤N*S by dsimp [N,S]; positivity)
  dsimp [N,S] at *
  nlinarith [inner]

theorem affine_rational_second_moment17 {p : Nat} (hp : PrimeModulus p)
    (labels : Finset (Fin p)) (weight : Fin p → ℚ) (j : Nat) (D : ℚ)
    (hj : j≤p) (nonneg : ∀i∈labels,0≤weight i) (cap : ∀i∈labels,weight i≤D) :
    ((bijectiveSeeds p).length:ℚ)*((bijectiveSeeds p).map
      (fun s => (coveredQ17 labels weight
        (fun s i => decide ((affine (by have:=hp.1; omega) s i).val<j)) s)^2)).sum≤
      (j*(p-1):Nat)^2*(∑i∈labels,weight i)^2+
      ((bijectiveSeeds p).length:ℚ)*(j*(p-1):Nat)*D*(∑i∈labels,weight i) := by
  apply rational_negative_second_moment17 _ _ _ _ (j*(p-1)) D nonneg cap
  · exact fun i _ => bijective_single_count17 hp i j hj
  · intro i hi k hk hik
    rw [bijectiveSeeds_length17 hp,bijective_pair_count17 hp i k hik j hj]
    exact affine_negative_correlation17 p j (by have:=hp.1; omega) hj

theorem affine_rational_second_mean17 {p : Nat} (hp : PrimeModulus p)
    (labels : Finset (Fin p)) (weight : Fin p → ℚ) (j : Nat) (D : ℚ)
    (hj : j≤p) (nonneg : ∀i∈labels,0≤weight i) (cap : ∀i∈labels,weight i≤D) :
    (((bijectiveSeeds p).map (fun s => (coveredQ17 labels weight
      (fun s i => decide ((affine (by have:=hp.1; omega) s i).val<j)) s)^2)).sum)/
      ((bijectiveSeeds p).length:ℚ)≤
      ((j:ℚ)/p)^2*(∑i∈labels,weight i)^2+((j:ℚ)/p)*D*(∑i∈labels,weight i) := by
  let N : ℚ := (bijectiveSeeds p).length
  let S : ℚ := (j*(p-1):Nat)
  have ppos : (0:ℚ)<p := by exact_mod_cast (show 0<p by have:=hp.1; omega)
  have pmpos : (0:ℚ)<(p-1:Nat) := by exact_mod_cast (show 0<p-1 by have:=hp.1; omega)
  have N_eq : N=(p:ℚ)*(p-1:Nat) := by simp only [N,bijectiveSeeds_length17 hp,Nat.cast_mul]
  have Npos : 0<N := by rw [N_eq]; exact mul_pos ppos pmpos
  have S_eq : S=(j:ℚ)*(p-1:Nat) := by simp only [S,Nat.cast_mul]
  have ratio : S/N=(j:ℚ)/p := by
    rw [N_eq,S_eq]
    field_simp [ne_of_gt ppos,ne_of_gt pmpos]
    ring
  have moment := affine_rational_second_moment17 hp labels weight j D hj nonneg cap
  change N*_≤S^2*(∑i∈labels,weight i)^2+N*S*D*(∑i∈labels,weight i) at moment
  rw [←ratio]
  apply (div_le_iff₀ Npos).mpr
  apply (mul_le_mul_left Npos).mp
  have identity : N*((S/N)^2*(∑i∈labels,weight i)^2+(S/N)*D*(∑i∈labels,weight i))*N=
      S^2*(∑i∈labels,weight i)^2+N*S*D*(∑i∈labels,weight i) := by
    field_simp [ne_of_gt Npos]
    ring
  rw [←mul_assoc,identity]
  exact moment

end SmallDiameterColoring.D3C65
