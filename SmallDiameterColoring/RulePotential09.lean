import SmallDiameterColoring.OperationalRules09
import SmallDiameterColoring.SurvivingBranchPotential
import SmallDiameterColoring.FinalEnumerationExponent

namespace SmallDiameterColoring
namespace Recurrence

noncomputable section

theorem b1_concrete_survivor_budget {n : Nat} (g : Exec.EGraph n) (s : Exec.State n)
    (v : Fin n) (C : ℝ) (hC : 12≤C) (hm : 0<Exec.mu s)
    (hv : D2.D (Exec.mu s)≤Exec.degreeU g s v) :
    1+((Exec.b1Children g s v).map (fun t => weight C (Exec.mu t.2))).sum≤weight C (Exec.mu s) := by
  have hc : (Exec.b1Children g s v).length≤3 := by
    unfold Exec.b1Children
    exact Nat.le_trans (List.length_filterMap_le _ _) (by simp)
  have hb := b1_node_budget C (Exec.mu s) hC (by exact_mod_cast hm)
    ((Exec.b1Children g s v).map fun t => (Exec.mu t.2 : ℝ)) (by simpa using hc) (by
      intro child hchild
      obtain ⟨⟨color,t⟩,ht,rfl⟩ := List.mem_map.mp hchild
      have hp := (Exec.b1_enumerated_progress g s v (D2.D (Exec.mu s)) hv color t ht).2
      have hd : D2.D (Exec.mu s)≤Exec.mu s-Exec.mu t := by omega
      have hpow := Nat.pow_le_pow_left hd 3
      have hcube : (Exec.mu s)^2≤(Exec.mu s-Exec.mu t)^3 :=
        Nat.le_trans (D2.cubeCeil_spec ((Exec.mu s)^2)).1 hpow
      have hcast : (Exec.mu s : ℝ)^2≤((Exec.mu s-Exec.mu t : Nat) : ℝ)^3 := by exact_mod_cast hcube
      rw [Nat.cast_sub (by omega : Exec.mu t≤Exec.mu s)] at hcast
      exact ⟨by positivity,by exact_mod_cast (show Exec.mu t≤Exec.mu s by omega),hcast⟩)
  simpa only [List.map_map,Function.comp_def] using hb

theorem final_concrete_survivor_budget {n : Nat} (g : Exec.EGraph n) (s : Exec.State n)
    (p : Nat) (hp0 : 0<p) (hm : 0<Exec.mu s) (hp : p≤2*Exec.mu s)
    (C : ℝ) (hC : 96*((((4*Sampling.K+20 : Nat) : ℝ))+1)≤C) :
    (2 : ℝ)^((((4*Sampling.K+20 : Nat) : ℝ))*cubeRoot (Exec.mu s))+
      ((Sampling.candidates g s (Sampling.fullFamily g s p hp0)).map
        (fun t => weight C (Exec.mu t))).sum≤weight C (Exec.mu s) := by
  have hcount := Sampling.final_all_guesses_exponential g s p hp0 hm hp
  have hle : (Sampling.candidates g s (Sampling.fullFamily g s p hp0)).length≤
      (Sampling.rawCandidates g s (Sampling.fullFamily g s p hp0)).length := List.length_filter_le _ _
  have hcount' : (((Sampling.candidates g s (Sampling.fullFamily g s p hp0)).map
      fun t => (Exec.mu t : ℝ)).length : ℝ)≤
      (2 : ℝ)^((((4*Sampling.K+20 : Nat) : ℝ))*cubeRoot (Exec.mu s)) := by
    rw [List.length_map]
    exact (Nat.cast_le (α := ℝ).mpr hle).trans hcount
  have hb := final_node_budget (((4*Sampling.K+20 : Nat) : ℝ)) C (Exec.mu s)
    (by positivity) hC (by exact_mod_cast hm)
    ((Sampling.candidates g s (Sampling.fullFamily g s p hp0)).map fun t => (Exec.mu t : ℝ)) hcount' (by
      intro child hchild
      obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hchild
      have hp := (Sampling.candidate_progress g s t (Sampling.fullFamily g s p hp0) ht).2
      have hmono : Exec.mu t≤Exec.mu s := by omega
      have hprogress : Exec.mu s≤32*(Exec.mu s-Exec.mu t) := by omega
      have hcast : (Exec.mu s : ℝ)≤32*((Exec.mu s-Exec.mu t : Nat) : ℝ) := by exact_mod_cast hprogress
      rw [Nat.cast_sub hmono] at hcast
      exact ⟨by positivity,by exact_mod_cast hmono,hcast⟩)
  simpa only [List.map_map,Function.comp_def] using hb

end
end Recurrence
end SmallDiameterColoring
