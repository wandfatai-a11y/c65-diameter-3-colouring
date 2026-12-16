import SmallDiameterColoring.C65SampleEnergy17

namespace SmallDiameterColoring.D3C65
open Exec D3 Sampling C65.Geometry17
open scoped BigOperators
set_option maxHeartbeats 1200000

def goodFamily17 {n p : Nat} (J : EGraph n) (s : State n) (hp : 0<p) (j : Nat)
    (seed : Seed p) (D0 : ℚ) : Finset (Route n) :=
  (retainedPaths17 (selectedPaths J s).toFinset (markedWeight17 J s hp j seed)
    (fun r => r.v) (fun r => r.w) D0).filter
      (fun r => (eligibleVertices17 J s r).any (selectedLabel17 s hp j seed)=true)

theorem good_family_subset17 {n p : Nat} (J : EGraph n) (s : State n) (hp : 0<p) (j : Nat)
    (seed : Seed p) (D0 : ℚ) (r : Route n) (hr : r∈goodFamily17 J s hp j seed D0) :
    r∈selectedPaths J s ∧ (eligibleVertices17 J s r).any (selectedLabel17 s hp j seed)=true := by
  have h := Finset.mem_filter.mp hr
  exact ⟨List.mem_toFinset.mp (Finset.mem_filter.mp h.1).1,h.2⟩

theorem good_family_mass17 {n p : Nat} (J : EGraph n) (s : State n) (hp : 0<p) (j : Nat)
    (seed : Seed p) (D0 : ℚ) :
    (∑r∈goodFamily17 J s hp j seed D0,routeWeight J s r)=
      retainedMass17 (Finset.univ:Finset (Fin n)) (selectedPaths J s).toFinset
        (markedWeight17 J s hp j seed) (fun r => r.v) (fun r => r.w) D0 := by
  unfold goodFamily17 retainedPaths17 retainedMass17
  rw [Finset.sum_filter,Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro r hr
  by_cases hs : endpointLoad17 (selectedPaths J s).toFinset (markedWeight17 J s hp j seed)
      (fun r => r.v) (fun r => r.w) r.v≤D0 ∧
    endpointLoad17 (selectedPaths J s).toFinset (markedWeight17 J s hp j seed)
      (fun r => r.v) (fun r => r.w) r.w≤D0
  · simp only [hs,ite_true]
    unfold markedWeight17
    simp
  · simp only [hs,ite_false]

theorem good_family_endpoint_cap17 {n p : Nat} (J : EGraph n) (s : State n) (hp : 0<p) (j : Nat)
    (seed : Seed p) (D0 : ℚ) (hD : 0≤D0) (u : Fin n) :
    endpointLoad17 (goodFamily17 J s hp j seed D0) (routeWeight J s)
      (fun r => r.v) (fun r => r.w) u≤D0 := by
  let W := markedWeight17 J s hp j seed
  let P := (selectedPaths J s).toFinset
  let retained := retainedPaths17 P W (fun r => r.v) (fun r => r.w) D0
  have nn : ∀r,0≤W r := by
    intro r; unfold W markedWeight17
    split_ifs <;> (first | exact selected_weight_nonneg J s r | exact le_rfl)
  have cap := trim_endpoint_cap17 P W (fun r => r.v) (fun r => r.w) (fun r hr => nn r) D0 hD u
  have same : endpointLoad17 (goodFamily17 J s hp j seed D0) (routeWeight J s)
      (fun r => r.v) (fun r => r.w) u=
      endpointLoad17 (goodFamily17 J s hp j seed D0) W (fun r => r.v) (fun r => r.w) u := by
    apply Finset.sum_congr rfl
    intro r hr
    have marked := (good_family_subset17 J s hp j seed D0 r hr).2
    simp only [W,markedWeight17,marked,ite_true]
  rw [same]
  apply le_trans ?_ cap
  apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ retained)
  intro r hr hn
  split_ifs <;> (first | exact nn r | exact le_rfl)

theorem marked_total_identity17 {n p : Nat} (J : EGraph n) (s : State n) (hp : 0<p)
    (j : Nat) (seed : Seed p) :
    (∑r∈(selectedPaths J s).toFinset,markedWeight17 J s hp j seed r)=
      markedInverseMass17 p hp (selectedPaths J s).toFinset (fun r => degreeU J s r.a)
        (fun r => eligibleResidues17 J s r p hp) j seed := by
  unfold markedInverseMass17
  apply Finset.sum_congr rfl
  intro r hr
  simp only [markedWeight17,routeWeight,eligibleResidues17,List.any_map,selectedLabel17,one_div,Function.comp_def]
  rfl

def chooseGoodSeed17 {n p : Nat} (J : EGraph n) (s : State n) (hp : 0<p) (j : Nat) : Option (Seed p) :=
  bestSeed17 (bijectiveSeeds p) (fun seed => retainedMass17 (Finset.univ : Finset (Fin n))
    (selectedPaths J s).toFinset (markedWeight17 J s hp j seed) (fun r => r.v) (fun r => r.w)
      (64*(mu s:ℚ)*((j:ℚ)/p)))

theorem concrete_good_sample17 {n p : Nat} (J : EGraph n) (s : State n) (hp : PrimeModulus p)
    (hb : mu s≤p) (hm : 0<mu s) (j : Nat) (hjpos : 0<j) (hj : j≤p) (E D R : Nat)
    (quietE : ∀v z,Ternary s v → Ternary s z → v≠z → b4Count J s v z<E)
    (quietD : ∀z,Ternary s z → degreeU J s z≤D) (eR : E≤R) (dR : D≤R)
    (loadScale : (R:ℚ)≤(mu s:ℚ)*((j:ℚ)/p))
    (abundance : (mu s:ℚ)^2≤4*((selectedPaths J s).toFinset.card:ℚ))
    (sparse : ∀r∈selectedPaths J s,j*(degreeU J s r.a-1)≤p) :
    ∃seed, chooseGoodSeed17 J s (by have:=hp.1; omega) j=some seed ∧ seed∈bijectiveSeeds p ∧
      (∑r∈goodFamily17 J s (by have:=hp.1; omega) j seed (64*(mu s:ℚ)*((j:ℚ)/p)),routeWeight J s r)≥
        (mu s:ℚ)^2*((j:ℚ)/p)/32 ∧
      (∀u,endpointLoad17 (goodFamily17 J s (by have:=hp.1; omega) j seed (64*(mu s:ℚ)*((j:ℚ)/p)))
        (routeWeight J s) (fun r => r.v) (fun r => r.w) u≤64*(mu s:ℚ)*((j:ℚ)/p)) ∧
      (sample s p (by have:=hp.1; omega) (ternaryVertices s) seed j).length≤j := by
  let P := (selectedPaths J s).toFinset
  let rate : ℚ := (j:ℚ)/p
  let m : ℚ := mu s
  let M : ℚ := P.card
  let N : ℚ := (bijectiveSeeds p).length
  let D0 : ℚ := 64*m*rate
  have pp : (0:ℚ)<p := by exact_mod_cast (show 0<p by have:=hp.1; omega)
  have mp : 0<m := by dsimp [m]; exact_mod_cast hm
  have rp : 0<rate := div_pos (by exact_mod_cast hjpos) pp
  have Np : 0<N := by
    dsimp [N]
    rw [bijectiveSeeds_length17 hp]
    exact_mod_cast Nat.mul_pos (show 0<p by have:=hp.1; omega) (show 0<p-1 by have:=hp.1; omega)
  have Dp : 0<D0 := mul_pos (mul_pos (by norm_num) mp) rp
  have Nne : bijectiveSeeds p≠[] := by
    intro h
    have z : N=0 := by simp [N,h]
    linarith
  have meanMass : M*rate/4≤((bijectiveSeeds p).map
      (fun seed => ∑r∈P,markedWeight17 J s (by have:=hp.1; omega) j seed r)).sum/N := by
    have h := (selected_paths_marked_mass_bounds17 J s hp hb j hj sparse).1
    simp only at h
    have eqfun : (fun seed : Seed p => ∑r∈P,markedWeight17 J s (by have:=hp.1; omega) j seed r)=
        markedInverseMass17 p (by have:=hp.1; omega) P (fun r => degreeU J s r.a)
          (fun r => eligibleResidues17 J s r p (by have:=hp.1; omega)) j := by
      funext seed
      exact marked_total_identity17 J s (by have:=hp.1; omega) j seed
    rw [eqfun]
    dsimp [N,M,rate]
    rw [bijectiveSeeds_length17 hp]
    convert h using 1 <;> ring
  have meanEnergy : ((bijectiveSeeds p).map (endpointEnergy17 J s (by have:=hp.1; omega) j)).sum/N≤
      8*m*M*rate^2 := by
    have h := endpoint_energy_mean17 J s hp hb j hj E D R quietE quietD eR dR
    have bound := mul_le_mul_of_nonneg_left loadScale
      (show (0:ℚ)≤4*rate*M by dsimp [rate,M]; positivity)
    change _≤4*rate^2*m*M+4*rate*R*M at h
    nlinarith
  obtain ⟨seed,chosen,member,mass⟩ := trim_seed_from_moments17 (bijectiveSeeds p) Nne
    (Finset.univ : Finset (Fin n)) P
    (fun seed => markedWeight17 J s (by have:=hp.1; omega) j seed) (fun r => r.v) (fun r => r.w)
    (by
      intro seed hseed r hr
      dsimp only
      unfold markedWeight17
      split_ifs <;> (first | exact selected_weight_nonneg J s r | exact le_rfl))
    (by intro r hr; exact ⟨Finset.mem_univ _,Finset.mem_univ _⟩)
    D0 (M*rate/4) (8*m*M*rate^2) Dp
    (by simpa only [N,mul_comm] using (le_div_iff₀ Np).mp meanMass)
    (by simpa only [N,P,endpointEnergy17,mul_comm] using (div_le_iff₀ Np).mp meanEnergy)
  have exactRate : M*rate/4-8*m*M*rate^2/D0=M*rate/8 := by
    dsimp [D0]
    field_simp [ne_of_gt mp,ne_of_gt rp]
    ring
  rw [exactRate] at mass
  have finalMass : (mu s:ℚ)^2*rate/32≤
      ∑r∈goodFamily17 J s (by have:=hp.1; omega) j seed D0,routeWeight J s r := by
    rw [good_family_mass17]
    have abund := mul_le_mul_of_nonneg_right abundance (le_of_lt rp)
    change _≤retainedMass17 _ P _ _ _ D0
    nlinarith
  refine ⟨seed,chosen,member,finalMass,?_,bijective_physical_sample_size17 s hp hb seed member j hj⟩
  intro u
  exact good_family_endpoint_cap17 J s (by have:=hp.1; omega) j seed D0 (le_of_lt Dp) u

end SmallDiameterColoring.D3C65
