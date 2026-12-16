import SmallDiameterColoring.C65GainSamplingWhole21
import SmallDiameterColoring.C65GainConcrete18

namespace SmallDiameterColoring.D3C65.Gain.SamplingRAM21
open Exec D3 SIM14 SIM14.Propagation SamplingCost19 SamplingRAM20 Physical19 Physical20
open Sampling IntegerWeights18
open SmallDiameterColoring.C65.Geometry17
set_option maxRecDepth 12000
set_option maxHeartbeats 3000000

def gainSampleSource21 {n p : Nat} (I : Instance n) (hp : 0<p) (j : Nat) : Option (List (Phase18.PhaseTree18 n)) :=
  (chooseGoodSeed17 (shadowGraph I) (encodedState I) hp j).map fun seed =>
    Phase18.forest18 I (sample (encodedState I) p hp (ternaryVertices (encodedState I)) seed j)
      (goodFamily17 (shadowGraph I) (encodedState I) hp j seed (64*(mu (encodedState I):ℚ)*((j:ℚ)/(p:ℚ))))

/-- Canonical-list equality is an explicit representation promise here. The paid
canonical-domain entry supplies it; no list conversion is declared free. -/
theorem sample_forest_gain_source21 {n p : Nat} (initial : Flat19 n)
    (canonical : initial.domains=encodedState (decode19 initial)) (hp : 0<p) (j : Nat) :
    (sampleForestGain21 (shadowGraph (decode19 initial)) initial hp j).map
      (fun trees=>trees.map (decodeGainTree21 initial))=gainSampleSource21 (decode19 initial) hp j := by
  let G:=shadowGraph (decode19 initial)
  unfold gainSampleSource21 sampleForestGain21
  rw [←canonical,choose_seed_value20,choose_seed_value19]
  cases chosen : chooseGoodSeed17 G initial.domains hp j with
  | none => rfl
  | some seed =>
    change some ((forestGain21 initial (seedFamily20 G initial.domains hp j seed).1.1
      (sampleC19 initial.domains hp seed j).1 (mu initial.domains+1)).map (decodeGainTree21 initial))=_
    rw [seed_family_rows_value20]
    have rep : RowsRepresent19 G (encodedState (decode19 initial)) (integerFamily19 G initial.domains hp j seed).1
        (integerGoodFamily18 G initial.domains hp j seed) := by
      simpa only [canonical] using integer_family_represent19 G initial.domains hp j seed
    have sub : ∀r∈integerGoodFamily18 G initial.domains hp j seed,r∈selectedPaths G (encodedState (decode19 initial)) := by
      intro r hr
      rw [integer_good_family_eq18] at hr
      simpa only [canonical] using (good_family_subset17 G initial.domains hp j seed _ r hr).1
    rw [decode_gain_forest21 initial _ _ rep sub,sample_value19,integer_good_family_eq18]
    rfl

theorem gain_sample_article_source21 {n : Nat} (initial : Flat19 n)
    (canonical : initial.domains=encodedState (decode19 initial))
    (large : Parameters18.largeCheck18 (mu (encodedState (decode19 initial)))=true) :
    let m:=mu (encodedState (decode19 initial))
    let hp : 0<Parameters18.primeValue18 m :=
      lt_trans (Parameters18.quantitative18 m large).positive (Parameters18.quantitative18 m large).primeLower
    (sampleForestGain21 (shadowGraph (decode19 initial)) initial hp (Parameters18.cutoff18 m)).map
      (fun trees=>trees.map (decodeGainTree21 initial))=Phase18.gainForest18 (decode19 initial) := by
  dsimp only
  rw [sample_forest_gain_source21 initial canonical]
  rw [Phase18.gainForest18,dif_pos large]
  rfl

end SmallDiameterColoring.D3C65.Gain.SamplingRAM21
