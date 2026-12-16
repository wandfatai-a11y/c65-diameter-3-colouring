import SmallDiameterColoring.C65Quantitative18
import SmallDiameterColoring.C65LocalGeometry17
import SmallDiameterColoring.C65GoodSample17

namespace SmallDiameterColoring.D3C65.Parameters18
open Exec D3 C65.Geometry17 Sampling
set_option maxHeartbeats 1600000

-- Quietness is a finite decidable test on the actual four preliminary rules.
def QuietOrd18 {n : Nat} (G : EGraph n) (s : State n) : Prop :=
  NoB1 G s (delta18 (mu s)) ∧ NoB2 G s (longThreshold18 (mu s)) ∧
  (∀v,Ternary s v → dest3Count G s v<longThreshold18 (mu s)) ∧
  ∀v z,Ternary s v → Ternary s z → v≠z →
    b4Count G s v z<(if G.graph.Adj v z then delta18 (mu s) else longThreshold18 (mu s))

instance {n : Nat} (G : EGraph n) (s : State n) : Decidable (QuietOrd18 G s) := by
  unfold QuietOrd18 NoB1 NoB2
  infer_instance

def quietCheck18 {n : Nat} (G : EGraph n) (s : State n) : Bool := decide (QuietOrd18 G s)

theorem quietCheck18_correct {n : Nat} (G : EGraph n) (s : State n) :
    quietCheck18 G s=true ↔ QuietOrd18 G s := by simp [quietCheck18]

def WeakQuiet18 {n : Nat} (G : EGraph n) (s : State n) : Prop :=
  NoB1 G s (delta18 (mu s)) ∧ NoB2 G s (longThreshold18 (mu s)) ∧
  (∀v,Ternary s v → dest3Count G s v<longThreshold18 (mu s)) ∧
  ∀v z,Ternary s v → Ternary s z → v≠z → b4Count G s v z<6*longThreshold18 (mu s)

theorem ordinary_weak18 {n : Nat} (G : EGraph n) (s : State n)
    (large : largeCheck18 (mu s)=true) (quiet : QuietOrd18 G s) : WeakQuiet18 G s := by
  obtain ⟨h1,h2,h3,h4⟩ := quiet
  refine ⟨h1,h2,h3,?_⟩
  intro v z hv hz hne
  have h := h4 v z hv hz hne
  have he := (quantitative18 (mu s) large).thresholds
  split_ifs at h <;> omega

theorem ordinary_endpoint_lists18 {n : Nat} (G : EGraph n) (s : State n)
    (hs : Saturated G s) (hr : reject s=false) : EndpointLists G s := by
  exact fun v x hv hx => adjacent_endpoint_binary_or_ternary G G (fun _ _ h => h) s hs hr v x hv hx

structure LocalReady18 {n : Nat} (G : EGraph n) (s : State n) : Prop where
  quantitative : Quantitative18 (mu s)
  quietE : ∀v z,Ternary s v → Ternary s z → v≠z → b4Count G s v z<6*longThreshold18 (mu s)
  quietD : ∀z,Ternary s z → degreeU G s z≤delta18 (mu s)
  abundance : (mu s:ℚ)^2≤4*((selectedPaths G s).toFinset.card:ℚ)
  sparse : ∀r∈selectedPaths G s,cutoff18 (mu s)*(degreeU G s r.a-1)≤primeValue18 (mu s)

theorem local_ready18 {n : Nat} (G : EGraph n) (s : State n)
    (hlocal : EndpointLists G s) (quiet : WeakQuiet18 G s)
    (hd : DiameterAtMostThree (simpleOf G)) (large : largeCheck18 (mu s)=true) : LocalReady18 G s := by
  have q := quantitative18 (mu s) large
  obtain ⟨h1,h2,h3,h4⟩ := quiet
  have abundant := local_selected_abundance G s hlocal (delta18 (mu s)) (longThreshold18 (mu s)) h1 h2 h3 hd q.ordinaryBudget
  have nodup : (selectedPaths G s).Nodup := List.Nodup.of_map endKey (selected_no_duplicate_endpoints G s)
  have cardeq := List.toFinset_card_of_nodup nodup
  have abundantQ : (mu s:ℚ)^2≤4*((selectedPaths G s).toFinset.card:ℚ) := by
    rw [cardeq]
    rw [pow_two]
    exact_mod_cast abundant
  refine ⟨q,h4,fun z _ => (h1 z).le,abundantQ,?_⟩
  intro r _hr
  have d := h1 r.a
  have bound : cutoff18 (mu s)*(degreeU G s r.a-1)≤cutoff18 (mu s)*delta18 (mu s) :=
    Nat.mul_le_mul_left _ (by omega)
  nlinarith [q.sparseQuarter]

theorem phase_ready18 {n : Nat} (G : EGraph n) (s : State n)
    (hs : Saturated G s) (hr : reject s=false)
    (hd : DiameterAtMostThree (simpleOf G)) (large : largeCheck18 (mu s)=true)
    (quiet : quietCheck18 G s=true) : LocalReady18 G s :=
  local_ready18 G s (ordinary_endpoint_lists18 G s hs hr)
    (ordinary_weak18 G s large ((quietCheck18_correct G s).mp quiet)) hd large

end SmallDiameterColoring.D3C65.Parameters18
