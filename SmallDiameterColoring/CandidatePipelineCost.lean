import SmallDiameterColoring.ColoringGenerationCost

namespace SmallDiameterColoring
namespace Costed

def lengthC : List α → Run Nat
  | [] => (0,1)
  | _::xs => let t := lengthC xs; (t.1+1,t.2+1)

theorem lengthC_spec (xs : List α) : lengthC xs = (xs.length,xs.length+1) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [lengthC,ih]

end Costed
namespace Exec

def muC {n : Nat} (s : State n) : Costed.Run Nat :=
  let vs := ofFnC (fun v : Fin n => v)
  let ts := Costed.filterM (ternaryC s) vs.1
  let count := Costed.lengthC ts.1
  (count.1,vs.2+ts.2+count.2+1)

theorem muC_spec {n : Nat} (s : State n) :
    (muC s).1 = mu s ∧ (muC s).2 ≤ n*(3*s.length+12)+n+4 := by
  have hl : (Costed.filterM (ternaryC s) (ofFnC (fun v : Fin n => v)).1).1.length ≤ n := by
    rw [Costed.filterM_value,(ofFnC_spec _).1]
    exact Nat.le_trans (List.length_filter_le _ _) (by simp)
  have hb := Costed.filterM_bound (ternaryC s) (ofFnC (fun v : Fin n => v)).1 (3*s.length+6)
    (by intro v hv; exact ternaryC_bound s v)
  simp only [(ofFnC_spec _).1,List.length_ofFn] at hb
  simp only [(ofFnC_spec _).1] at hl
  constructor
  · simp only [muC,Costed.lengthC_spec,Costed.filterM_value,(ofFnC_spec _).1,ternaryC_result,
      mu,List.countP_eq_length_filter,List.finRange]
  · simp only [muC,Costed.lengthC_spec,(ofFnC_spec _).2,(ofFnC_spec _).1]
    nlinarith

def rejectC {n : Nat} (s : State n) : Costed.Run Bool :=
  let vs := ofFnC (fun v : Fin n => v)
  let q := emptyScanC s vs.1
  (q.1,vs.2+q.2+1)

theorem rejectC_spec {n : Nat} (s : State n) :
    (rejectC s).1 = reject s ∧ (rejectC s).2 ≤ n*(3*s.length+14)+n+3 := by
  constructor
  · simp only [rejectC,emptyScanC_result,(ofFnC_spec _).1,reject,List.finRange]
  · have hb := emptyScanC_bound s (ofFnC (fun v : Fin n => v)).1
    simp only [(ofFnC_spec _).1,List.length_ofFn] at hb
    simp only [rejectC,(ofFnC_spec _).2,(ofFnC_spec _).1]
    omega

end Exec
namespace Sampling

def progressC {n : Nat} (s t : Exec.State n) : Costed.Run Bool :=
  let r := Exec.rejectC t
  let a := Exec.muC s
  let b := Exec.muC t
  (!r.1 && decide (32*b.1+a.1 ≤ 32*a.1),r.2+a.2+b.2+6)

theorem progressC_value {n : Nat} (s t : Exec.State n) : (progressC s t).1=progress s t := by
  simp only [progressC,progress,(Exec.muC_spec _).1,(Exec.rejectC_spec _).1]

theorem progressC_polynomial {n : Nat} (s t : Exec.State n)
    (hs : s.length ≤ 3*n) (ht : t.length ≤ 3*n) :
    (progressC s t).2 ≤ 100*(n+1)^2 := by
  have h1 := (Exec.rejectC_spec t).2
  have h2 := (Exec.muC_spec s).2
  have h3 := (Exec.muC_spec t).2
  simp only [progressC]
  nlinarith

def seedCandidatesC {n : Nat} (g : Exec.EGraph n) (s : Exec.State n) (vertices : List (Fin n)) :
    Costed.Run (List (Exec.State n)) :=
  let guesses := coloringsC vertices
  let children := Costed.mapM (pinChildC g s vertices) guesses.1
  (children.1,guesses.2+children.2+1)

theorem seedCandidatesC_value {n : Nat} (g : Exec.EGraph n) (s : Exec.State n) (vertices : List (Fin n)) :
    (seedCandidatesC g s vertices).1 = (colorings vertices).map (Exec.pinChild g s vertices) := by
  simp only [seedCandidatesC,Costed.mapM_value,pinChildC_value]
  rw [← coloringsC_value,List.map_map]
  rfl

def seedBudget (n B : Nat) := 100*(B+1)+3*n*(2*B+9)+Exec.polynomial n+6

theorem seedCandidatesC_bound {n : Nat} (g : Exec.EGraph n) (s : Exec.State n)
    (vertices : List (Fin n)) (B : Nat) (hb : vertices.length ≤ B)
    (hs : s.length ≤ 3*n) (he : g.edges.length ≤ n*n) :
    (seedCandidatesC g s vertices).2 ≤ 3^B*seedBudget n B+2 := by
  have hl : (coloringsC vertices).1.length = 3^vertices.length := by
    have hh := congrArg List.length (coloringsC_value vertices)
    simpa only [List.length_map,colorings_length] using hh
  have hm := Costed.mapM_bound (pinChildC g s vertices) (coloringsC vertices).1
    (3*n*(2*B+9)+Exec.polynomial n+3) (by
      intro guess hg
      have hq := coloringsC_query vertices guess hg
      have hp := pinChildC_bound g s vertices guess (vertices.length+1) hq hs he
      have hh : s.length*(vertices.length+(vertices.length+1)+8) ≤ 3*n*(2*B+9) := Nat.mul_le_mul hs (by omega)
      omega)
  rw [hl] at hm
  have hg := coloringsC_generation_bound vertices
  have hp : 3^vertices.length ≤ 3^B := Nat.pow_le_pow_right (by decide) hb
  have hgen : 100*(vertices.length+1)*3^vertices.length ≤ 100*(B+1)*3^B := by gcongr
  have hmap := Nat.mul_le_mul_right (3*n*(2*B+9)+Exec.polynomial n+6) hp
  simp only [seedCandidatesC,seedBudget]
  nlinarith

def rawCandidatesC {n : Nat} (g : Exec.EGraph n) (s : Exec.State n) (family : List (List (Fin n))) :=
  Costed.flatMapM (seedCandidatesC g s) family

theorem rawCandidatesC_value {n : Nat} (g : Exec.EGraph n) (s : Exec.State n) (family : List (List (Fin n))) :
    (rawCandidatesC g s family).1=rawCandidates g s family := by
  simp only [rawCandidatesC,Costed.flatMapM_value,seedCandidatesC_value,rawCandidates]

theorem rawCandidatesC_bound {n : Nat} (g : Exec.EGraph n) (s : Exec.State n)
    (family : List (List (Fin n))) (B : Nat) (hb : ∀ vertices ∈ family, vertices.length ≤ B)
    (hs : s.length ≤ 3*n) (he : g.edges.length ≤ n*n) :
    (rawCandidatesC g s family).2 ≤ family.length*(3^B*(seedBudget n B+1)+5)+1 := by
  have hh := Costed.flatMapM_bound (seedCandidatesC g s) family (3^B*seedBudget n B+2) (3^B) (by
    intro vertices hv
    refine ⟨seedCandidatesC_bound g s vertices B (hb vertices hv) hs he,?_⟩
    rw [seedCandidatesC_value,List.length_map,colorings_length]
    exact Nat.pow_le_pow_right (by decide) (hb vertices hv))
  simp only [rawCandidatesC] at *
  nlinarith

def candidatesC {n : Nat} (g : Exec.EGraph n) (s : Exec.State n) (family : List (List (Fin n))) :=
  let raw := rawCandidatesC g s family
  let kept := Costed.filterM (progressC s) raw.1
  (kept.1,raw.2+kept.2+1)

theorem candidatesC_value {n : Nat} (g : Exec.EGraph n) (s : Exec.State n) (family : List (List (Fin n))) :
    (candidatesC g s family).1 = candidates g s family := by
  simp only [candidatesC,Costed.filterM_value,rawCandidatesC_value,progressC_value,rawCandidates,candidates]

-- The filter runs on every generated candidate, including both kinds of discard.
theorem candidate_raw_length {n : Nat} (g : Exec.EGraph n) (s : Exec.State n)
    (family : List (List (Fin n))) (B : Nat) (hb : ∀ vertices ∈ family, vertices.length ≤ B) :
    (rawCandidatesC g s family).1.length ≤ family.length*3^B := by
  rw [rawCandidatesC_value,rawCandidates_count]
  exact colorings_batch_bound family B hb

theorem candidatesC_bound {n : Nat} (g : Exec.EGraph n) (s : Exec.State n)
    (family : List (List (Fin n))) (B : Nat) (hb : ∀ vertices ∈ family, vertices.length ≤ B)
    (hs : s.length ≤ 3*n) (he : g.edges.length ≤ n*n) :
    (candidatesC g s family).2 ≤
      family.length*(3^B*(seedBudget n B+1)+5)+family.length*3^B*(100*(n+1)^2+4)+3 := by
  have hr := rawCandidatesC_bound g s family B hb hs he
  have hl := candidate_raw_length g s family B hb
  have hf := Costed.filterM_bound (progressC s) (rawCandidatesC g s family).1 (100*(n+1)^2) (by
    intro t ht
    apply progressC_polynomial s t hs
    rw [rawCandidatesC_value] at ht
    obtain ⟨vertices,hv,ht⟩ := List.mem_flatMap.mp ht
    obtain ⟨guess,hg,rfl⟩ := List.mem_map.mp ht
    exact Nat.le_trans (Exec.saturate_spec g (Exec.pin s vertices guess)).2.2.1
      (Nat.le_trans (List.length_filter_le _ _) hs))
  have hp := Nat.mul_le_mul_right (100*(n+1)^2+4) hl
  simp only [candidatesC]
  omega

end Sampling
end SmallDiameterColoring
