import SmallDiameterColoring.C65Affine17
import SmallDiameterColoring.WeightedSampling
import SmallDiameterColoring.CenteredVariance

namespace SmallDiameterColoring.D3C65
open Sampling

-- L08: negative pair correlation suffices; no independence between paths.
theorem negative_second_moment_bound17 {Ω I : Type} [DecidableEq I]
    (outcomes : List Ω) (anchors : List I) (weight : I → Nat) (selected : Ω → I → Bool)
    (m D : Nat) (hnd : anchors.Nodup) (hw : ∀ i ∈ anchors, weight i ≤ D)
    (hs : ∀ i ∈ anchors, outcomes.countP (fun ω => selected ω i) = m)
    (hp : ∀ i ∈ anchors, ∀ j ∈ anchors, i ≠ j →
      outcomes.length*outcomes.countP (fun ω => selected ω i && selected ω j) ≤ m*m) :
    outcomes.length*Exec.sumOn outcomes (fun ω => covered anchors weight selected ω * covered anchors weight selected ω) ≤
      (Exec.sumOn outcomes (covered anchors weight selected))*(Exec.sumOn outcomes (covered anchors weight selected))+
      D*outcomes.length*Exec.sumOn outcomes (covered anchors weight selected) := by
  let N := outcomes.length
  let W := Exec.sumOn anchors weight
  let joint := fun i j => outcomes.countP (fun ω => selected ω i && selected ω j)
  have inner : ∀ i ∈ anchors, N*Exec.sumOn anchors (fun j => weight i*weight j*joint i j) ≤
      (m*m*weight i)*W+(N*m)*(weight i*weight i) := by
    intro i hi
    have hpoint : ∀ j ∈ anchors, N*(weight i*weight j*joint i j) ≤
        (m*m*weight i)*weight j+(if i = j then (N*m)*(weight i*weight i) else 0) := by
      intro j hj
      by_cases he : i = j
      · subst j
        have hsame : joint i i = m := by simpa [joint,Bool.and_self] using hs i hi
        rw [hsame]
        simp only [ite_true]
        have heq : N*(weight i*weight i*m) = (N*m)*(weight i*weight i) := by
          simp [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm]
        rw [heq]
        omega
      · have hpair : N*joint i j ≤ m*m := hp i hi j hj he
        simp only [he,ite_false,Nat.add_zero]
        have heq : N*(weight i*weight j*joint i j) = (N*joint i j)*(weight i*weight j) := by
          simp [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm]
        rw [heq]
        simpa only [Nat.mul_assoc] using Nat.mul_le_mul_right (weight i*weight j) hpair
    have hh := sum_mono anchors _ _ hpoint
    rw [sum_scale,Exec.sumOn_add,sum_scale] at hh
    have hdiag : Exec.sumOn anchors (fun j => if i = j then (N*m)*(weight i*weight i) else 0) =
        ((N*m)*(weight i*weight i))*anchors.countP (fun j => decide (i = j)) := by
      simpa only [decide_eq_true_eq] using weighted_indicator anchors (fun j => decide (i = j)) ((N*m)*(weight i*weight i))
    rw [hdiag] at hh
    have hc := Capacity.count_nodup_le_one anchors i hnd
    have hm := Nat.mul_le_mul_left ((N*m)*(weight i*weight i)) hc
    simp only [Nat.mul_one] at hm
    exact Nat.le_trans hh (Nat.add_le_add_left hm _)
  have ho := sum_mono anchors _ _ inner
  rw [sum_scale,Exec.sumOn_add] at ho
  have hfirst : Exec.sumOn anchors (fun i => (m*m*weight i)*W) = m*m*(W*W) := by
    have heq : (fun i => (m*m*weight i)*W) = fun i => (m*m*W)*weight i := by
      funext i; simp [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm]
    rw [heq,sum_scale]
    simp [W,Nat.mul_assoc]
  rw [hfirst,sum_scale] at ho
  have hd := diagonal_weight_bound anchors weight D hw
  have hdm := Nat.mul_le_mul_left (N*m) hd
  have hb : N*Exec.sumOn anchors (fun i => Exec.sumOn anchors (fun j => weight i*weight j*joint i j)) ≤
      m*m*(W*W)+(N*m)*(D*W) := Nat.le_trans ho (Nat.add_le_add_left hdm _)
  rw [covered_second_sum,covered_mean_numerator outcomes anchors weight selected m hs]
  simpa [N,W,joint,Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using hb


theorem affine_negative_correlation17 (p j : Nat) (hp : 0<p) (hj : j≤p) :
    (p*(p-1))*(j*(j-1))≤(j*(p-1))*(j*(p-1)) := by
  by_cases hz : j=0
  · simp [hz]
  have a : p-1+1=p := by omega
  have b : j-1+1=j := by omega
  have inner : p*(j-1)≤j*(p-1) := by nlinarith
  calc
    (p*(p-1))*(j*(j-1))=((p-1)*j)*(p*(j-1)) := by ring
    _≤((p-1)*j)*(j*(p-1)) := Nat.mul_le_mul_left _ inner
    _=(j*(p-1))*(j*(p-1)) := by ring

theorem affine_weighted_second_moment17 {p : Nat} (hp : PrimeModulus p)
    (anchors : List (Fin p)) (weight : Fin p → Nat) (D j : Nat)
    (hj : j≤p) (hn : anchors.Nodup) (hw : ∀i∈anchors,weight i≤D) :
    (bijectiveSeeds p).length*Exec.sumOn (bijectiveSeeds p)
      (fun s => covered anchors weight
        (fun s i => decide ((affine (by have:=hp.1; omega) s i).val<j)) s *
        covered anchors weight (fun s i => decide ((affine (by have:=hp.1; omega) s i).val<j)) s) ≤
      (Exec.sumOn (bijectiveSeeds p) (covered anchors weight
        (fun s i => decide ((affine (by have:=hp.1; omega) s i).val<j))))^2+
      D*(bijectiveSeeds p).length*Exec.sumOn (bijectiveSeeds p) (covered anchors weight
        (fun s i => decide ((affine (by have:=hp.1; omega) s i).val<j))) := by
  simpa only [pow_two] using negative_second_moment_bound17 (bijectiveSeeds p) anchors weight
    (fun s i => decide ((affine (by have:=hp.1; omega) s i).val<j)) (j*(p-1)) D hn hw
    (fun i _ => bijective_single_count17 hp i j hj)
    (by
      intro i hi k hk hik
      rw [bijectiveSeeds_length17 hp,bijective_pair_count17 hp i k hik j hj]
      exact affine_negative_correlation17 p j (by have:=hp.1; omega) hj)

theorem count_any_upper17 {Ω I : Type} (outcomes : List Ω) (anchors : List I)
    (selected : Ω → I → Bool) :
    outcomes.countP (fun s => anchors.any (selected s))≤
      Exec.sumOn anchors (fun i => outcomes.countP (fun s => selected s i)) := by
  have point : ∀s, (if anchors.any (selected s) then 1 else 0)≤
      anchors.countP (selected s) := by
    intro s
    split_ifs with h
    · have pos : 0<anchors.countP (selected s) := by
        simpa only [List.countP_pos,List.any_eq_true] using h
      omega
    · exact Nat.zero_le _
  have sum := sum_mono outcomes _ _ (fun s _ => point s)
  rw [Exec.sumOn_indicator] at sum
  have hc : Exec.sumOn outcomes (fun s => anchors.countP (selected s))=
      Exec.sumOn anchors (fun i => outcomes.countP (fun s => selected s i)) := by
    simp_rw [←Exec.sumOn_indicator]
    exact Exec.sumOn_swap _ _ _
  exact sum.trans_eq hc

theorem union_from_negative_moments17 {Ω I : Type} [DecidableEq I]
    (outcomes : List Ω) (anchors : List I) (selected : Ω → I → Bool)
    (single : Nat) (hN : 0<outcomes.length) (hn : anchors.Nodup)
    (hs : ∀i∈anchors,outcomes.countP (fun s => selected s i)=single)
    (hp : ∀i∈anchors,∀k∈anchors,i≠k →
      outcomes.length*outcomes.countP (fun s => selected s i && selected s k)≤single*single)
    (sparse : single*anchors.length≤outcomes.length) :
    single*anchors.length≤2*outcomes.countP (fun s => anchors.any (selected s)) := by
  let X := fun s => anchors.countP (selected s)
  let S := Exec.sumOn outcomes X
  let H := outcomes.countP (fun s => anchors.any (selected s))
  have covered_eq : covered anchors (fun _ => 1) selected=X := by
    funext s
    simp only [covered,Nat.one_mul,X,Exec.sumOn_indicator]
  have first : S=single*anchors.length := by
    have f := covered_mean_numerator outcomes anchors (fun _ => 1) selected single hs
    simpa only [covered_eq,sum_constant,Nat.mul_one,S] using f
  have second := negative_second_moment_bound17 outcomes anchors (fun _ => 1) selected single 1 hn
    (by intro i hi; rfl) hs hp
  rw [covered_eq] at second
  simp only [Nat.one_mul] at second
  change outcomes.length*Exec.sumOn outcomes (fun s => X s*X s)≤S*S+outcomes.length*S at second
  have point : ∀s,3*X s≤2*(if anchors.any (selected s) then 1 else 0)+X s*X s := by
    intro s
    by_cases h : anchors.any (selected s)=true
    · simp only [h,ite_true]
      have pos : 0<X s := by simpa only [X,List.countP_pos,List.any_eq_true] using h
      have nonneg : 0≤(X s-1)*(X s-2) := Nat.zero_le _
      by_cases h1 : X s=1
      · simp [h1]
      · have h2 : 2≤X s := by omega
        have e1 : X s-1+1=X s := by omega
        have e2 : X s-2+2=X s := by omega
        nlinarith
    · have zero : X s=0 := by
        apply List.countP_eq_zero.mpr
        intro i hi
        have no := Bool.eq_false_iff.mpr h
        exact (List.any_eq_false.mp no) i hi
      simp only [zero,Nat.mul_zero,Nat.zero_le]
  have sum := sum_mono outcomes _ _ (fun s _ => point s)
  rw [sum_scale,Exec.sumOn_add,sum_scale,Exec.sumOn_indicator] at sum
  change 3*S≤2*H+Exec.sumOn outcomes (fun s => X s*X s) at sum
  have multiplied := Nat.mul_le_mul_left outcomes.length sum
  have sp : S≤outcomes.length := by rw [first]; exact sparse
  have small := Nat.mul_le_mul_right S sp
  have fin : outcomes.length*S≤outcomes.length*(2*H) := by nlinarith
  have result := Nat.le_of_mul_le_mul_left fin hN
  simpa only [first,H] using result

theorem affine_marked_count_bounds17 {p : Nat} (hp : PrimeModulus p)
    (labels : List (Fin p)) (hn : labels.Nodup) (j : Nat) (hj : j≤p)
    (sparse : j*labels.length≤p) :
    j*(p-1)*labels.length≤2*(bijectiveSeeds p).countP
      (fun s => labels.any (fun i => decide ((affine (by have:=hp.1; omega) s i).val<j))) ∧
    (bijectiveSeeds p).countP
      (fun s => labels.any (fun i => decide ((affine (by have:=hp.1; omega) s i).val<j)))≤
      j*(p-1)*labels.length := by
  have positive : 0<(bijectiveSeeds p).length := by
    rw [bijectiveSeeds_length17 hp]
    exact Nat.mul_pos (by have:=hp.1; omega) (by have:=hp.1; omega)
  have localSparse : j*(p-1)*labels.length≤(bijectiveSeeds p).length := by
    rw [bijectiveSeeds_length17 hp]
    have h := Nat.mul_le_mul_right (p-1) sparse
    simpa only [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using h
  refine ⟨union_from_negative_moments17 (bijectiveSeeds p) labels
    (fun s i => decide ((affine (by have:=hp.1; omega) s i).val<j)) (j*(p-1)) positive hn
    (fun i _ => bijective_single_count17 hp i j hj) ?_ localSparse,?_⟩
  · intro i hi k hk hik
    rw [bijectiveSeeds_length17 hp,bijective_pair_count17 hp i k hik j hj]
    exact affine_negative_correlation17 p j (by have:=hp.1; omega) hj
  · have upper := count_any_upper17 (bijectiveSeeds p) labels
      (fun s i => decide ((affine (by have:=hp.1; omega) s i).val<j))
    have eqsum : Exec.sumOn labels
        (fun i => (bijectiveSeeds p).countP (fun s => decide ((affine (by have:=hp.1; omega) s i).val<j)))=
        j*(p-1)*labels.length := by
      rw [sum_congr labels _ (fun _ => j*(p-1)) (fun i _ => bijective_single_count17 hp i j hj),sum_constant]
      exact Nat.mul_comm _ _
    exact upper.trans_eq eqsum

theorem inverse_degree_marked_expectation17 {p : Nat} (hp : PrimeModulus p)
    (labels : List (Fin p)) (hn : labels.Nodup) (j d : Nat) (hj : j≤p)
    (hd : 2≤d) (hlen : labels.length=d-1) (sparse : j*labels.length≤p) :
    let H := (bijectiveSeeds p).countP
      (fun s => labels.any (fun i => decide ((affine (by have:=hp.1; omega) s i).val<j)))
    (j:ℚ)/(4*(p:ℚ))≤(H:ℚ)/((p*(p-1):Nat)*d) ∧
      (H:ℚ)/((p*(p-1):Nat)*d)≤(j:ℚ)/p := by
  dsimp only
  let H := (bijectiveSeeds p).countP
    (fun s => labels.any (fun i => decide ((affine (by have:=hp.1; omega) s i).val<j)))
  obtain ⟨lower,upper⟩ := affine_marked_count_bounds17 hp labels hn j hj sparse
  have degree : d≤2*labels.length := by omega
  have lowerNat : j*(p-1)*d≤4*H := by
    have h := Nat.mul_le_mul_left (j*(p-1)) degree
    dsimp only [H] at *
    nlinarith

  have upperNat : H≤j*(p-1)*d := by
    have h := Nat.mul_le_mul_left (j*(p-1)) (show labels.length≤d by omega)
    exact upper.trans h
  have ppos : (0:ℚ)<p := by exact_mod_cast (show 0<p by have:=hp.1; omega)
  have dpos : (0:ℚ)<d := by exact_mod_cast (show 0<d by omega)
  have pmpos : (0:ℚ)<(p-1:Nat) := by exact_mod_cast (show 0<p-1 by have:=hp.1; omega)
  have denpos : (0:ℚ)<(p*(p-1):Nat)*d := by
    exact_mod_cast Nat.mul_pos (Nat.mul_pos (show 0<p by have:=hp.1; omega)
      (show 0<p-1 by have:=hp.1; omega)) (show 0<d by omega)
  have loQ : (j:ℚ)*(p-1:Nat)*d≤4*(H:ℚ) := by exact_mod_cast lowerNat
  have upQ : (H:ℚ)≤(j:ℚ)*(p-1:Nat)*d := by exact_mod_cast upperNat
  constructor
  · apply (div_le_div_iff₀ (show (0:ℚ)<4*(p:ℚ) by positivity)
      denpos).mpr
    push_cast
    have h := mul_le_mul_of_nonneg_left loQ (le_of_lt ppos)
    nlinarith
  · apply (div_le_div_iff₀ denpos ppos).mpr
    push_cast
    have h := mul_le_mul_of_nonneg_left upQ (le_of_lt ppos)
    nlinarith


def markedInverseMass17 {I : Type} (p : Nat) (hp : 0<p) (paths : Finset I)
    (degree : I → Nat) (eligible : I → List (Fin p)) (j : Nat) (s : Seed p) : ℚ :=
  ∑r∈paths,if (eligible r).any (fun i => decide ((affine hp s i).val<j)) then
    1/(degree r:ℚ) else 0

theorem rational_indicator_sum17 {Ω : Type} (outcomes : List Ω) (pred : Ω → Bool) (w : ℚ) :
    (outcomes.map (fun s => if pred s then w else 0)).sum=(outcomes.countP pred:ℚ)*w := by
  induction outcomes with
  | nil => simp
  | cons s ss ih => cases h : pred s <;> simp [h,ih,add_mul,add_comm]

theorem marked_inverse_mass_mean17 {I : Type} [DecidableEq I] {p : Nat} (hp : PrimeModulus p)
    (paths : Finset I) (degree : I → Nat) (eligible : I → List (Fin p)) (j : Nat) :
    ((bijectiveSeeds p).map (markedInverseMass17 p (by have:=hp.1; omega) paths degree eligible j)).sum /
      (p*(p-1):Nat)=
      ∑r∈paths,((bijectiveSeeds p).countP
        (fun s => (eligible r).any (fun i => decide ((affine (by have:=hp.1; omega) s i).val<j))):ℚ)/
        ((p*(p-1):Nat)*degree r) := by
  have swap : ∀xs : List (Seed p),
      (xs.map (markedInverseMass17 p (by have:=hp.1; omega) paths degree eligible j)).sum=
      ∑r∈paths,(xs.map (fun s => if (eligible r).any
        (fun i => decide ((affine (by have:=hp.1; omega) s i).val<j)) then 1/(degree r:ℚ) else 0)).sum := by
    intro xs
    induction xs with
    | nil => simp
    | cons s ss ih => simp only [List.map_cons,List.sum_cons,ih,markedInverseMass17,Finset.sum_add_distrib]
  rw [swap,Finset.sum_div]
  apply Finset.sum_congr rfl
  intro r hr
  rw [rational_indicator_sum17]
  simp only [div_eq_mul_inv,mul_inv_rev,one_mul]
  ring

theorem marked_inverse_mass_bounds17 {I : Type} [DecidableEq I] {p : Nat} (hp : PrimeModulus p)
    (paths : Finset I) (degree : I → Nat) (eligible : I → List (Fin p)) (j : Nat)
    (hj : j≤p) (hd : ∀r∈paths,2≤degree r)
    (hn : ∀r∈paths,(eligible r).Nodup)
    (hlen : ∀r∈paths,(eligible r).length=degree r-1)
    (sparse : ∀r∈paths,j*(eligible r).length≤p) :
    (paths.card:ℚ)*((j:ℚ)/(4*(p:ℚ)))≤
      ((bijectiveSeeds p).map (markedInverseMass17 p (by have:=hp.1; omega) paths degree eligible j)).sum /
        (p*(p-1):Nat) ∧
    ((bijectiveSeeds p).map (markedInverseMass17 p (by have:=hp.1; omega) paths degree eligible j)).sum /
        (p*(p-1):Nat)≤(paths.card:ℚ)*((j:ℚ)/p) := by
  rw [marked_inverse_mass_mean17 hp paths degree eligible j]
  constructor
  · have h := Finset.sum_le_sum (fun r hr =>
      (inverse_degree_marked_expectation17 hp (eligible r) (hn r hr) j (degree r) hj
        (hd r hr) (hlen r hr) (sparse r hr)).1)
    simpa only [Finset.sum_const,nsmul_eq_mul] using h
  · have h := Finset.sum_le_sum (fun r hr =>
      (inverse_degree_marked_expectation17 hp (eligible r) (hn r hr) j (degree r) hj
        (hd r hr) (hlen r hr) (sparse r hr)).2)
    simpa only [Finset.sum_const,nsmul_eq_mul] using h
end SmallDiameterColoring.D3C65
