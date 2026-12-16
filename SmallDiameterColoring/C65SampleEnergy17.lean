import SmallDiameterColoring.C65LabelBridge17
import SmallDiameterColoring.C65RationalMoments17
import SmallDiameterColoring.C65SeedSelection17

namespace SmallDiameterColoring.D3C65
open Exec D3 Sampling C65.Geometry17
open scoped BigOperators
set_option maxHeartbeats 1000000

def ternaryLabels17 {n : Nat} (s : State n) : Finset (Fin n) := (ternaryVertices s).toFinset

theorem mem_ternaryLabels17 {n : Nat} (s : State n) (z : Fin n) :
    z∈ternaryLabels17 s ↔ Ternary s z := by
  simp [ternaryLabels17,ternaryVertices,List.mem_ofFn]

def selectedLabel17 {n p : Nat} (s : State n) (hp : 0<p) (j : Nat) (seed : Seed p) (z : Fin n) : Bool :=
  decide ((affine hp seed (rawLabel s p hp z)).val<j)

theorem physical_second_mean17 {n p : Nat} (s : State n) (hp : PrimeModulus p)
    (hb : mu s≤p) (weight : Fin n → ℚ) (j : Nat) (D : ℚ) (hj : j≤p)
    (nonneg : ∀z∈ternaryLabels17 s,0≤weight z)
    (cap : ∀z∈ternaryLabels17 s,weight z≤D) :
    (((bijectiveSeeds p).map (fun seed => (coveredQ17 (ternaryLabels17 s) weight
      (selectedLabel17 s (by have:=hp.1; omega) j) seed)^2)).sum)/
      ((bijectiveSeeds p).length:ℚ)≤
      ((j:ℚ)/p)^2*(∑z∈ternaryLabels17 s,weight z)^2+
        ((j:ℚ)/p)*D*(∑z∈ternaryLabels17 s,weight z) := by
  let N : ℚ := (bijectiveSeeds p).length
  let S : ℚ := (j*(p-1):Nat)
  have ppos : (0:ℚ)<p := by exact_mod_cast (show 0<p by have:=hp.1; omega)
  have pmpos : (0:ℚ)<(p-1:Nat) := by exact_mod_cast (show 0<p-1 by have:=hp.1; omega)
  have N_eq : N=(p:ℚ)*(p-1:Nat) := by simp only [N,bijectiveSeeds_length17 hp,Nat.cast_mul]
  have Npos : 0<N := by rw [N_eq]; exact mul_pos ppos pmpos
  have ratio : S/N=(j:ℚ)/p := by
    simp only [S,N_eq,Nat.cast_mul]
    field_simp [ne_of_gt ppos,ne_of_gt pmpos]
    ring
  have moment := rational_negative_second_moment17 (bijectiveSeeds p) (ternaryLabels17 s) weight
    (selectedLabel17 s (by have:=hp.1; omega) j) (j*(p-1)) D nonneg cap
    (fun z _ => bijective_single_count17 hp (rawLabel s p (by have:=hp.1; omega) z) j hj)
    (by
      intro z hz w hw hzw
      have different : rawLabel s p (by have:=hp.1; omega) z≠rawLabel s p (by have:=hp.1; omega) w := by
        intro eq
        exact hzw (rawLabel_injective_ternary s p (by have:=hp.1; omega) hb z w
          ((mem_ternaryLabels17 s z).mp hz) ((mem_ternaryLabels17 s w).mp hw) eq)
      rw [bijectiveSeeds_length17 hp]
      change p*(p-1)*(bijectiveSeeds p).countP
        (fun seed => decide ((affine (by have:=hp.1; omega) seed (rawLabel s p (by have:=hp.1; omega) z)).val<j) &&
          decide ((affine (by have:=hp.1; omega) seed (rawLabel s p (by have:=hp.1; omega) w)).val<j))≤_
      rw [bijective_pair_count17 hp _ _ different j hj]
      exact affine_negative_correlation17 p j (by have:=hp.1; omega) hj)
  change N*_≤S^2*(∑z∈ternaryLabels17 s,weight z)^2+N*S*D*(∑z∈ternaryLabels17 s,weight z) at moment
  rw [←ratio]
  apply (div_le_iff₀ Npos).mpr
  apply (mul_le_mul_left Npos).mp
  have identity : N*((S/N)^2*(∑z∈ternaryLabels17 s,weight z)^2+
      (S/N)*D*(∑z∈ternaryLabels17 s,weight z))*N=
      S^2*(∑z∈ternaryLabels17 s,weight z)^2+N*S*D*(∑z∈ternaryLabels17 s,weight z) := by
    field_simp [ne_of_gt Npos]
    ring
  rw [←mul_assoc,identity]
  exact moment

theorem marker_nonneg17 {n : Nat} (J : EGraph n) (s : State n) (paths : Finset (Route n))
    (z : Fin n) : 0≤markerCoefficient J s paths z := by
  apply Finset.sum_nonneg
  intro r hr
  split_ifs
  · exact selected_weight_nonneg J s r
  · exact le_rfl

theorem marker_ternary_total17 {n : Nat} (J : EGraph n) (s : State n)
    (paths : Finset (Route n)) (subset : ∀r∈paths,r∈selectedPaths J s) :
    (∑z∈ternaryLabels17 s,markerCoefficient J s paths z)≤(paths.card:ℚ) := by
  have sub : (∑z∈ternaryLabels17 s,markerCoefficient J s paths z)≤
      ∑z:Fin n,markerCoefficient J s paths z := by
    apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
    intro z hz hn
    exact marker_nonneg17 J s paths z
  exact sub.trans (marker_coefficient_sum_bound J s paths subset)

def markedWeight17 {n p : Nat} (J : EGraph n) (s : State n) (hp : 0<p) (j : Nat)
    (seed : Seed p) (r : Route n) : ℚ :=
  if (eligibleVertices17 J s r).any (selectedLabel17 s hp j seed) then routeWeight J s r else 0

theorem marked_mass_le_covered17 {n p : Nat} (J : EGraph n) (s : State n) (hp : 0<p)
    (paths : Finset (Route n)) (j : Nat) (seed : Seed p) :
    (∑r∈paths,markedWeight17 J s hp j seed r)≤
      coveredQ17 (ternaryLabels17 s) (markerCoefficient J s paths) (selectedLabel17 s hp j) seed := by
  have point : ∀r∈paths,markedWeight17 J s hp j seed r≤
      ∑z∈ternaryLabels17 s,if selectedLabel17 s hp j seed z then
        (if EligibleLabel J s r z then routeWeight J s r else 0) else 0 := by
    intro r hr
    have nn : ∀z∈ternaryLabels17 s,0≤(if selectedLabel17 s hp j seed z then
        (if EligibleLabel J s r z then routeWeight J s r else 0) else 0) := by
      intro z hz; split_ifs <;> (first | exact selected_weight_nonneg J s r | exact le_rfl)
    unfold markedWeight17
    split_ifs with marked
    · obtain ⟨z,hz,chosen⟩ := List.any_eq_true.mp marked
      have eligible := (eligible_vertices_member17 J s r z).mp hz
      have h := Finset.single_le_sum nn ((mem_ternaryLabels17 s z).mpr eligible.2.1)
      simpa only [chosen,ite_true,eligible] using h
    · exact Finset.sum_nonneg nn
  have total := Finset.sum_le_sum point
  apply total.trans_eq
  rw [Finset.sum_comm]
  unfold coveredQ17 markerCoefficient
  apply Finset.sum_congr rfl
  intro z hz
  cases selectedLabel17 s hp j seed z <;> simp

def rolePaths17 {n : Nat} (J : EGraph n) (s : State n) (outgoing : Bool) (u : Fin n) : Finset (Route n) :=
  (selectedPaths J s).toFinset.filter (fun r => if outgoing then r.v=u else r.w=u)

theorem role_subset17 {n : Nat} (J : EGraph n) (s : State n) (outgoing : Bool) (u : Fin n) :
    ∀r∈rolePaths17 J s outgoing u,r∈selectedPaths J s := by
  intro r hr
  exact List.mem_toFinset.mp (Finset.mem_filter.mp hr).1

theorem role_card_bound17 {n : Nat} (J : EGraph n) (s : State n) (outgoing : Bool) (u : Fin n) :
    (rolePaths17 J s outgoing u).card≤mu s := by
  cases outgoing
  · have bound := Finset.card_le_card_of_injOn (fun r : Route n => r.v)
      (s:=rolePaths17 J s false u) (t:=ternaryLabels17 s)
      (by
        intro r hr
        exact (mem_ternaryLabels17 s r.v).mpr
          (selected_valid J s r (role_subset17 J s false u r hr)).1)
      (by
        intro r hr q hq same
        have rw : r.w=u := (Finset.mem_filter.mp hr).2
        have qw : q.w=u := (Finset.mem_filter.mp hq).2
        exact selected_endpoint_injective J s r q (role_subset17 J s false u r hr)
          (role_subset17 J s false u q hq) same (rw.trans qw.symm))
    have tc : (ternaryLabels17 s).card=mu s := by
      rw [ternaryLabels17,List.toFinset_card_of_nodup (show (ternaryVertices s).Nodup from (finRange_nodup n).filter _),ternaryVertices_length]
    exact bound.trans_eq tc
  · have bound := Finset.card_le_card_of_injOn (fun r : Route n => r.w)
      (s:=rolePaths17 J s true u) (t:=ternaryLabels17 s)
      (by
        intro r hr
        exact (mem_ternaryLabels17 s r.w).mpr
          (selected_valid J s r (role_subset17 J s true u r hr)).2.2.2.1)
      (by
        intro r hr q hq same
        have rv : r.v=u := (Finset.mem_filter.mp hr).2
        have qv : q.v=u := (Finset.mem_filter.mp hq).2
        exact selected_endpoint_injective J s r q (role_subset17 J s true u r hr)
          (role_subset17 J s true u q hq) (rv.trans qv.symm) same)
    have tc : (ternaryLabels17 s).card=mu s := by
      rw [ternaryLabels17,List.toFinset_card_of_nodup (show (ternaryVertices s).Nodup from (finRange_nodup n).filter _),ternaryVertices_length]
    exact bound.trans_eq tc

theorem role_coefficient_cap17 {n : Nat} (J : EGraph n) (s : State n) (E D R : Nat)
    (quietE : ∀v z,Ternary s v → Ternary s z → v≠z → b4Count J s v z<E)
    (quietD : ∀z,Ternary s z → degreeU J s z≤D) (eR : E≤R) (dR : D≤R)
    (outgoing : Bool) (u z : Fin n) :
    markerCoefficient J s (rolePaths17 J s outgoing u) z≤(R:ℚ) := by
  cases outgoing
  · change markerCoefficient J s ((selectedPaths J s).toFinset.filter fun r => r.w=u) z≤_
    rw [destination_marker_coefficient]
    exact (destination_quiet_mass_bound J s D quietD u z).trans (by exact_mod_cast dR)
  · change markerCoefficient J s ((selectedPaths J s).toFinset.filter fun r => r.v=u) z≤_
    rw [source_marker_coefficient]
    exact (source_quiet_mass_bound J s E quietE u z).trans (by exact_mod_cast eR)

theorem role_second_mean17 {n p : Nat} (J : EGraph n) (s : State n) (hp : PrimeModulus p)
    (hb : mu s≤p) (j : Nat) (hj : j≤p) (E D R : Nat)
    (quietE : ∀v z,Ternary s v → Ternary s z → v≠z → b4Count J s v z<E)
    (quietD : ∀z,Ternary s z → degreeU J s z≤D) (eR : E≤R) (dR : D≤R)
    (outgoing : Bool) (u : Fin n) :
    (((bijectiveSeeds p).map (fun seed =>
      (∑r∈rolePaths17 J s outgoing u,markedWeight17 J s (by have:=hp.1; omega) j seed r)^2)).sum)/
      ((bijectiveSeeds p).length:ℚ)≤
      ((j:ℚ)/p)^2*(mu s:ℚ)*(rolePaths17 J s outgoing u).card+
        ((j:ℚ)/p)*R*(rolePaths17 J s outgoing u).card := by
  let paths := rolePaths17 J s outgoing u
  let C := markerCoefficient J s paths
  let W := ∑z∈ternaryLabels17 s,C z
  let X : Seed p → ℚ := fun seed => ∑r∈paths,markedWeight17 J s (by have:=hp.1; omega) j seed r
  let Y : Seed p → ℚ := coveredQ17 (ternaryLabels17 s) C (selectedLabel17 s (by have:=hp.1; omega) j)
  have point : ∀seed∈bijectiveSeeds p,(X seed)^2≤(Y seed)^2 := by
    intro seed hseed
    have xn : 0≤X seed := by
      apply Finset.sum_nonneg
      intro r hr
      unfold markedWeight17
      split_ifs <;> (first | exact selected_weight_nonneg J s r | exact le_rfl)
    have le := marked_mass_le_covered17 J s (by have:=hp.1; omega) paths j seed
    change X seed≤Y seed at le
    nlinarith
  have sumMono : ∀xs : List (Seed p), (∀seed∈xs,(X seed)^2≤(Y seed)^2) →
      (xs.map (fun seed => (X seed)^2)).sum≤(xs.map (fun seed => (Y seed)^2)).sum := by
    intro xs
    induction xs with
    | nil => simp
    | cons seed seeds ih =>
      intro h
      have hs := h seed (by simp)
      have tail := ih (fun t ht => h t (by simp [ht]))
      simp only [List.map_cons,List.sum_cons]
      linarith
  have denom : (0:ℚ)<(bijectiveSeeds p).length := by
    rw [bijectiveSeeds_length17 hp]
    exact_mod_cast Nat.mul_pos (show 0<p by have:=hp.1; omega) (show 0<p-1 by have:=hp.1; omega)
  have first := div_le_div_of_nonneg_right (sumMono (bijectiveSeeds p) point) (le_of_lt denom)
  have moment := physical_second_mean17 s hp hb C j R hj
    (fun z hz => marker_nonneg17 J s paths z)
    (fun z hz => role_coefficient_cap17 J s E D R quietE quietD eR dR outgoing u z)
  change _≤((j:ℚ)/p)^2*W^2+((j:ℚ)/p)*R*W at moment
  have Wnonneg : 0≤W := Finset.sum_nonneg (fun z hz => marker_nonneg17 J s paths z)
  have Wbound : W≤(paths.card:ℚ) := marker_ternary_total17 J s paths (role_subset17 J s outgoing u)
  have kbound : (paths.card:ℚ)≤(mu s:ℚ) := by exact_mod_cast role_card_bound17 J s outgoing u
  have Wsquare : W^2≤(mu s:ℚ)*paths.card := by nlinarith
  have rnonneg : (0:ℚ)≤(j:ℚ)/p := by positivity
  have paid1 := mul_le_mul_of_nonneg_left Wsquare (sq_nonneg ((j:ℚ)/p))
  have paid2 := mul_le_mul_of_nonneg_left Wbound (show (0:ℚ)≤((j:ℚ)/p)*R by positivity)
  exact (first.trans moment).trans (by simpa only [paths,mul_assoc] using add_le_add paid1 paid2)

theorem role_card_sum17 {n : Nat} (J : EGraph n) (s : State n) (outgoing : Bool) :
    (∑u:Fin n,((rolePaths17 J s outgoing u).card:ℚ))=((selectedPaths J s).toFinset.card:ℚ) := by
  cases outgoing
  · have h := Finset.sum_fiberwise_of_maps_to
      (s:=(selectedPaths J s).toFinset) (t:=(Finset.univ : Finset (Fin n)))
      (g:=fun r : Route n => r.w) (fun r hr => Finset.mem_univ _) (fun _ => (1:ℚ))
    simpa [rolePaths17] using h
  · have h := Finset.sum_fiberwise_of_maps_to
      (s:=(selectedPaths J s).toFinset) (t:=(Finset.univ : Finset (Fin n)))
      (g:=fun r : Route n => r.v) (fun r hr => Finset.mem_univ _) (fun _ => (1:ℚ))
    simpa [rolePaths17] using h

theorem marked_endpoint_square_roles17 {n p : Nat} (J : EGraph n) (s : State n) (hp : 0<p)
    (j : Nat) (seed : Seed p) (u : Fin n) :
    (endpointLoad17 (selectedPaths J s).toFinset (markedWeight17 J s hp j seed)
      (fun r => r.v) (fun r => r.w) u)^2≤
      2*(∑r∈rolePaths17 J s true u,markedWeight17 J s hp j seed r)^2+
      2*(∑r∈rolePaths17 J s false u,markedWeight17 J s hp j seed r)^2 := by
  let weights := markedWeight17 J s hp j seed
  have nn : ∀r,0≤weights r := by
    intro r; unfold weights markedWeight17
    split_ifs <;> (first | exact selected_weight_nonneg J s r | exact le_rfl)
  have loadNonneg := endpointLoad_nonneg17 (selectedPaths J s).toFinset weights
    (fun r => r.v) (fun r => r.w) (fun r hr => nn r) u
  have sourceNonneg : (0:ℚ)≤∑r∈rolePaths17 J s true u,weights r := Finset.sum_nonneg (fun r _ => nn r)
  have targetNonneg : (0:ℚ)≤∑r∈rolePaths17 J s false u,weights r := Finset.sum_nonneg (fun r _ => nn r)
  have le : endpointLoad17 (selectedPaths J s).toFinset weights (fun r => r.v) (fun r => r.w) u≤
      (∑r∈rolePaths17 J s true u,weights r)+(∑r∈rolePaths17 J s false u,weights r) := by
    unfold endpointLoad17 rolePaths17
    simp only [Finset.sum_filter]
    simp only [Bool.false_eq_true,ite_false,ite_true]
    rw [←Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro r hr
    by_cases hs : r.v=u <;> by_cases ht : r.w=u <;> simp [hs,ht,nn r]
  have square := sq_nonneg ((∑r∈rolePaths17 J s true u,weights r)-(∑r∈rolePaths17 J s false u,weights r))
  have diff := mul_nonneg (sub_nonneg.mpr le)
    (show 0≤(∑r∈rolePaths17 J s true u,weights r)+(∑r∈rolePaths17 J s false u,weights r)+
      endpointLoad17 (selectedPaths J s).toFinset weights (fun r => r.v) (fun r => r.w) u by linarith)
  dsimp [weights] at *
  nlinarith

private theorem list_sum_mono_energy17 {Ω : Type} (xs : List Ω) (f g : Ω → ℚ)
    (h : ∀s∈xs,f s≤g s) : (xs.map f).sum≤(xs.map g).sum := by
  induction xs with
  | nil => simp
  | cons s ss ih =>
    have hs := h s (by simp)
    have tail := ih (fun t ht => h t (by simp [ht]))
    simp only [List.map_cons,List.sum_cons]
    linarith

def endpointEnergy17 {n p : Nat} (J : EGraph n) (s : State n) (hp : 0<p)
    (j : Nat) (seed : Seed p) : ℚ :=
  ∑u:Fin n,(endpointLoad17 (selectedPaths J s).toFinset (markedWeight17 J s hp j seed)
    (fun r => r.v) (fun r => r.w) u)^2

theorem endpoint_energy_mean17 {n p : Nat} (J : EGraph n) (s : State n) (hp : PrimeModulus p)
    (hb : mu s≤p) (j : Nat) (hj : j≤p) (E D R : Nat)
    (quietE : ∀v z,Ternary s v → Ternary s z → v≠z → b4Count J s v z<E)
    (quietD : ∀z,Ternary s z → degreeU J s z≤D) (eR : E≤R) (dR : D≤R) :
    (((bijectiveSeeds p).map (endpointEnergy17 J s (by have:=hp.1; omega) j)).sum)/
      ((bijectiveSeeds p).length:ℚ)≤
      4*((j:ℚ)/p)^2*(mu s:ℚ)*((selectedPaths J s).toFinset.card:ℚ)+
        4*((j:ℚ)/p)*R*((selectedPaths J s).toFinset.card:ℚ) := by
  let X : Bool → Fin n → Seed p → ℚ := fun outgoing u seed => ∑r∈rolePaths17 J s outgoing u,
    markedWeight17 J s (by have:=hp.1; omega) j seed r
  let N : ℚ := (bijectiveSeeds p).length
  have Npos : 0<N := by
    dsimp [N]
    rw [bijectiveSeeds_length17 hp]
    exact_mod_cast Nat.mul_pos (show 0<p by have:=hp.1; omega) (show 0<p-1 by have:=hp.1; omega)
  have swap : ∀xs : List (Seed p),∀f : Seed p → Fin n → ℚ,
      (xs.map (fun seed => ∑u:Fin n,f seed u)).sum=
      ∑u:Fin n,(xs.map (fun seed => f seed u)).sum := by
    intro xs
    induction xs with
    | nil => intro f; simp
    | cons seed seeds ih => intro f; simp only [List.map_cons,List.sum_cons,ih,Finset.sum_add_distrib]
  have point := list_sum_mono_energy17 (bijectiveSeeds p) (endpointEnergy17 J s (by have:=hp.1; omega) j)
    (fun seed => ∑u:Fin n,(2*(X true u seed)^2+2*(X false u seed)^2))
    (fun seed _ => Finset.sum_le_sum (fun u _ => marked_endpoint_square_roles17 J s (by have:=hp.1; omega) j seed u))
  have averaged := div_le_div_of_nonneg_right point (le_of_lt Npos)
  have roleBound : ∀outgoing,
      (∑u:Fin n,((bijectiveSeeds p).map (fun seed => (X outgoing u seed)^2)).sum/N)≤
      ((j:ℚ)/p)^2*(mu s:ℚ)*((selectedPaths J s).toFinset.card:ℚ)+
        ((j:ℚ)/p)*R*((selectedPaths J s).toFinset.card:ℚ) := by
    intro outgoing
    have each := Finset.sum_le_sum (fun (u : Fin n) (_ : u ∈ (Finset.univ : Finset (Fin n))) =>
      role_second_mean17 J s hp hb j hj E D R quietE quietD eR dR outgoing u)
    simp only [Finset.sum_add_distrib,←Finset.mul_sum,role_card_sum17] at each
    exact each
  unfold endpointEnergy17 at averaged
  rw [swap] at averaged
  simp only [Finset.sum_add_distrib,List.sum_map_add,List.sum_map_mul_left,Finset.sum_div,
    add_div,mul_div_assoc,←Finset.mul_sum] at averaged
  have left := roleBound true
  have right := roleBound false
  simp_rw [swap,Finset.sum_div] at averaged
  unfold endpointEnergy17
  rw [swap,Finset.sum_div]
  dsimp [N] at *
  nlinarith

end SmallDiameterColoring.D3C65
