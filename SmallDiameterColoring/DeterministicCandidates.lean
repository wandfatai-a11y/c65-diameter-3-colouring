import SmallDiameterColoring.Dichotomy
import SmallDiameterColoring.SimultaneousSampling

namespace SmallDiameterColoring
namespace Sampling

def physicalUnion {n : Nat} (left right : List (Fin n)) : List (Fin n) :=
  (List.finRange n).filter fun v => decide (v ∈ left ∨ v ∈ right)

theorem physicalUnion_mem {n : Nat} (left right : List (Fin n)) (v : Fin n) :
    v ∈ physicalUnion left right ↔ v ∈ left ∨ v ∈ right := by
  simp only [physicalUnion,List.mem_filter,decide_eq_true_eq]
  exact ⟨fun h => h.2,fun h => ⟨List.mem_ofFn.mpr ⟨v,rfl⟩,h⟩⟩

theorem physicalUnion_nodup {n : Nat} (left right : List (Fin n)) :
    (physicalUnion left right).Nodup := (Exec.finRange_nodup n).filter _

theorem physicalUnion_length {n : Nat} (left right : List (Fin n)) :
    (physicalUnion left right).length ≤ left.length+right.length := by
  have hh := Exec.nodup_length_le_subset (physicalUnion left right) (left++right)
    (physicalUnion_nodup left right) (by
      intro v hv; exact List.mem_append.mpr ((physicalUnion_mem left right v).mp hv))
  simpa only [List.length_append] using hh

def setColor {n : Nat} (guess : Coloring n) (v : Fin n) (c : Color) : Coloring n :=
  fun u => if u = v then c else guess u

def colorings {n : Nat} : List (Fin n) → List (Coloring n)
  | [] => [fun _ => 0]
  | v::vs => (colorings vs).flatMap fun guess => (List.finRange 3).map fun c => setColor guess v c

theorem colorings_length {n : Nat} (vertices : List (Fin n)) :
    (colorings vertices).length = 3^vertices.length := by
  induction vertices with
  | nil => rfl
  | cons v vs ih =>
    simp only [colorings,List.length_cons]
    rw [Exec.length_flatMap_const _ _ 3 (by intro f hf; simp),ih,Nat.pow_succ]

theorem colorings_complete {n : Nat} (vertices : List (Fin n)) (f : Coloring n) :
    ∃ guess ∈ colorings vertices, ∀ v ∈ vertices, guess v = f v := by
  induction vertices with
  | nil => exact ⟨(fun _ => 0),by simp [colorings],by simp⟩
  | cons v vs ih =>
    obtain ⟨g,hg,hagree⟩ := ih
    refine ⟨setColor g v (f v),?_,?_⟩
    · exact List.mem_flatMap.mpr ⟨g,hg,List.mem_map.mpr ⟨f v,List.mem_ofFn.mpr ⟨f v,rfl⟩,rfl⟩⟩
    · intro u hu
      by_cases he : u = v
      · simp [setColor,he]
      · have hu' := (List.mem_cons.mp hu).resolve_left he
        simp [setColor,he,hagree u hu']

theorem pin_same_on_seeds {n : Nat} (s : Exec.State n) (vertices : List (Fin n)) (f g : Coloring n)
    (h : ∀ v ∈ vertices, f v = g v) : Exec.pin s vertices f = Exec.pin s vertices g := by
  unfold Exec.pin
  have he : (fun p : Fin n × Color => decide (p.1 ∈ vertices → p.2 = f p.1)) =
      (fun p : Fin n × Color => decide (p.1 ∈ vertices → p.2 = g p.1)) := by
    funext p
    by_cases hp : p.1 ∈ vertices
    · simp [hp,h p.1 hp]
    · simp [hp]
  rw [he]

theorem pinChild_same_on_seeds {n : Nat} (g : Exec.EGraph n) (s : Exec.State n)
    (vertices : List (Fin n)) (f h : Coloring n) (he : ∀ v ∈ vertices, f v = h v) :
    Exec.pinChild g s vertices f = Exec.pinChild g s vertices h :=
  congrArg (Exec.saturate g) (pin_same_on_seeds s vertices f h he)

def progress {n : Nat} (s t : Exec.State n) : Bool :=
  !Exec.reject t && decide (32*Exec.mu t+Exec.mu s ≤ 32*Exec.mu s)

def candidates {n : Nat} (g : Exec.EGraph n) (s : Exec.State n) (family : List (List (Fin n))) : List (Exec.State n) :=
  (family.flatMap fun seeds => (colorings seeds).map (Exec.pinChild g s seeds)).filter (progress s)

theorem candidate_restricts {n : Nat} (g : Exec.EGraph n) (s t : Exec.State n)
    (family : List (List (Fin n))) (h : t ∈ candidates g s family) :
    Restricts (Exec.sem t) (Exec.sem s) := by
  have hm := (List.mem_filter.mp h).1
  obtain ⟨seeds,hs,hm⟩ := List.mem_flatMap.mp hm
  obtain ⟨guess,hg,rfl⟩ := List.mem_map.mp hm
  exact Exec.pinChild_restricts g s seeds guess

theorem candidate_progress {n : Nat} (g : Exec.EGraph n) (s t : Exec.State n)
    (family : List (List (Fin n))) (h : t ∈ candidates g s family) :
    Exec.reject t = false ∧ Exec.mu t+(Exec.mu s+31)/32 ≤ Exec.mu s := by
  have hp : Exec.reject t = false ∧ 32*Exec.mu t+Exec.mu s ≤ 32*Exec.mu s := by
    simpa [progress] using (List.mem_filter.mp h).2
  exact ⟨hp.1,by omega⟩

-- The remaining sampling/inversion proof must supply THIS premise for the
-- concrete family. It is not a postulate or a claim that the family covers.
def ProgressCover {n : Nat} (g : Exec.EGraph n) (s : Exec.State n)
    (family : List (List (Fin n))) : Prop :=
  ∀ f, Valid g.graph (Exec.sem s) f → ∃ seeds ∈ family,
    32*Exec.mu (Exec.pinChild g s seeds f)+Exec.mu s ≤ 32*Exec.mu s

theorem candidate_complete {n : Nat} (g : Exec.EGraph n) (s : Exec.State n)
    (family : List (List (Fin n))) (cover : ProgressCover g s family)
    (f : Coloring n) (hf : Valid g.graph (Exec.sem s) f) :
    ∃ t ∈ candidates g s family, Valid g.graph (Exec.sem t) f := by
  obtain ⟨seeds,hs,hprogress⟩ := cover f hf
  obtain ⟨guess,hguess,hagree⟩ := colorings_complete seeds f
  have he := pinChild_same_on_seeds g s seeds guess f hagree
  have hv : Valid g.graph (Exec.sem (Exec.pinChild g s seeds guess)) f :=
    (Exec.pinChild_valid g s seeds guess f).mpr ⟨hf,fun v hv => (hagree v hv).symm⟩
  refine ⟨Exec.pinChild g s seeds guess,?_,hv⟩
  apply List.mem_filter.mpr
  refine ⟨List.mem_flatMap.mpr ⟨seeds,hs,List.mem_map.mpr ⟨guess,hguess,rfl⟩⟩,?_⟩
  have hr := Exec.valid_not_reject g _ f hv
  have hpd : 32*Exec.mu (Exec.pinChild g s seeds guess)+Exec.mu s ≤ 32*Exec.mu s := by
    simpa only [he] using hprogress
  simpa [progress] using And.intro hr hpd

theorem candidate_solutions {n : Nat} (g : Exec.EGraph n) (s : Exec.State n)
    (family : List (List (Fin n))) (cover : ProgressCover g s family) (f : Coloring n) :
    Valid g.graph (Exec.sem s) f ↔ ∃ t ∈ candidates g s family, Valid g.graph (Exec.sem t) f := by
  constructor
  · exact candidate_complete g s family cover f
  · rintro ⟨t,ht,hf⟩
    exact valid_of_restricts g.graph (Exec.sem t) (Exec.sem s) f (candidate_restricts g s t family ht) hf

def rawLabel {n : Nat} (s : Exec.State n) (p : Nat) (hp : 0 < p) (v : Fin n) : Fin p :=
  ⟨(ternaryVertices s).idxOf v % p,Nat.mod_lt _ hp⟩

def sample {n : Nat} (s : Exec.State n) (p : Nat) (hp : 0 < p)
    (vertices : List (Fin n)) (seed : Seed p) (cut : Nat) : List (Fin n) :=
  vertices.filter fun v => decide ((affine hp seed (rawLabel s p hp v)).val < cut)

def samplingFamily {n : Nat} (g : Exec.EGraph n) (s : Exec.State n) (p : Nat) (hp : 0 < p) : List (List (Fin n)) :=
  (ternaryVertices s).flatMap fun r =>
    (doubleSeeds p).filterMap fun σ =>
      let union := physicalUnion
        (sample s p hp (ternaryVertices s) σ.1 (leftCutoff p (Exec.mu s)))
        (sample s p hp (Exec.anchorList g s r) σ.2 (rightCutoff p (Exec.mu s)))
      if union.length ≤ K*D2.R (Exec.mu s) then some union else none

def fullFamily {n : Nat} (g : Exec.EGraph n) (s : Exec.State n) (p : Nat) (hp : 0 < p) : List (List (Fin n)) :=
  ((ternaryVertices s).flatMap fun r =>
    (ternaryVertices s).map fun w => Exec.reversalSeeds g s r w (D2.D (Exec.mu s))) ++ samplingFamily g s p hp

end Sampling
end SmallDiameterColoring
