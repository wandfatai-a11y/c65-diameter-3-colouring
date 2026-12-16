import SmallDiameterColoring.CapacityOperationalCost
import SmallDiameterColoring.CandidatePipelineCost
import SmallDiameterColoring.ParameterCost09

namespace SmallDiameterColoring
namespace Sampling

def familyTernaryVerticesC {n : Nat} (s : Exec.State n) : Costed.Run (List (Fin n)) :=
  let vs := Exec.ofFnC (fun v : Fin n => v)
  let result := Costed.filterM (Exec.ternaryC s) vs.1
  (result.1,vs.2+result.2+1)

theorem familyTernaryVerticesC_value {n : Nat} (s : Exec.State n) :
    (familyTernaryVerticesC s).1 = ternaryVertices s := by
  simp only [familyTernaryVerticesC,Costed.filterM_value,Exec.ternaryC_result,(Exec.ofFnC_spec _).1,
    ternaryVertices,List.finRange]

theorem familyTernaryVerticesC_bound {n : Nat} (s : Exec.State n) :
    (familyTernaryVerticesC s).2 ≤ n*(3*s.length+10)+n+3 := by
  have hh := Costed.filterM_bound (Exec.ternaryC s) (Exec.ofFnC (fun v : Fin n => v)).1
    (3*s.length+6) (by intro v hv; exact Exec.ternaryC_bound s v)
  simp only [(Exec.ofFnC_spec _).1,List.length_ofFn] at hh
  simp only [familyTernaryVerticesC,(Exec.ofFnC_spec _).2,(Exec.ofFnC_spec _).1]
  nlinarith

def idxOfC {n : Nat} (v : Fin n) : List (Fin n) → Costed.Run Nat
  | [] => (0,1)
  | x::xs => if v=x then (0,2) else let q := idxOfC v xs; (q.1+1,q.2+2)

theorem idxOfC_spec {n : Nat} (v : Fin n) (xs : List (Fin n)) :
    (idxOfC v xs).1 = xs.idxOf v ∧ (idxOfC v xs).2 ≤ 2*xs.length+1 := by
  induction xs with
  | nil => simp [idxOfC]
  | cons x xs ih =>
    by_cases he : v=x <;> simp [idxOfC,List.idxOf_cons,he,ih.1,beq_iff_eq,eq_comm] <;> omega

def sampleC {n : Nat} (labels vertices : List (Fin n)) (p : Nat) (hp : 0 < p)
    (seed : Seed p) (cut : Nat) : Costed.Run (List (Fin n)) :=
  Costed.filterM (fun v =>
    let q := idxOfC v labels
    let x : Fin p := ⟨q.1%p,Nat.mod_lt _ hp⟩
    (decide ((affine hp seed x).val<cut),q.2+7)) vertices

theorem sampleC_value {n : Nat} (s : Exec.State n) (vertices : List (Fin n))
    (p : Nat) (hp : 0 < p) (seed : Seed p) (cut : Nat) :
    (sampleC (ternaryVertices s) vertices p hp seed cut).1=sample s p hp vertices seed cut := by
  simp only [sampleC,Costed.filterM_value,(idxOfC_spec _ _).1,sample,rawLabel]

theorem sampleC_bound {n : Nat} (labels vertices : List (Fin n))
    (p : Nat) (hp : 0 < p) (seed : Seed p) (cut : Nat) :
    (sampleC labels vertices p hp seed cut).2 ≤ vertices.length*(2*labels.length+12)+1 := by
  apply Costed.filterM_bound _ _ (2*labels.length+8)
  intro v hv
  have hi := (idxOfC_spec v labels).2
  dsimp only
  omega

def physicalUnionC {n : Nat} (left right : List (Fin n)) : Costed.Run (List (Fin n)) :=
  let vs := Exec.ofFnC (fun v : Fin n => v)
  let result := Costed.filterM (fun v =>
    let l := Exec.memC v left
    let r := Exec.memC v right
    (l.1 || r.1,l.2+r.2+1)) vs.1
  (result.1,vs.2+result.2+1)

theorem physicalUnionC_value {n : Nat} (left right : List (Fin n)) :
    (physicalUnionC left right).1 = physicalUnion left right := by
  simp only [physicalUnionC,Costed.filterM_value,Exec.memC_result,(Exec.ofFnC_spec _).1,
    physicalUnion,List.finRange]
  congr 1
  funext v
  simp

theorem physicalUnionC_bound {n : Nat} (left right : List (Fin n)) :
    (physicalUnionC left right).2 ≤ n*(left.length+right.length+7)+n+3 := by
  have hh := Costed.filterM_bound (fun v =>
    let l := Exec.memC v left
    let r := Exec.memC v right
    (l.1 || r.1,l.2+r.2+1)) (Exec.ofFnC (fun v : Fin n => v)).1 (left.length+right.length+3) (by
      intro v hv
      have hl := Exec.memC_bound v left
      have hr := Exec.memC_bound v right
      dsimp only
      omega)
  simp only [(Exec.ofFnC_spec _).1,List.length_ofFn] at hh
  simp only [physicalUnionC,(Exec.ofFnC_spec _).2,(Exec.ofFnC_spec _).1]
  nlinarith

def seedsC (p : Nat) : Costed.Run (List (Seed p)) :=
  let vs := Exec.ofFnC (fun v : Fin p => v)
  let result := Costed.flatMapM (fun b => Costed.mapM (fun d => Costed.ret (b,d)) vs.1) vs.1
  (result.1,vs.2+result.2+1)

theorem seedsC_value (p : Nat) : (seedsC p).1=seeds p := by
  simp only [seedsC,Costed.flatMapM_value,Costed.mapM_value,Costed.ret,(Exec.ofFnC_spec _).1,seeds,List.finRange]

theorem seedsC_bound (p : Nat) : (seedsC p).2 ≤ p*(5*p+4)+p+3 := by
  have hh := Costed.flatMapM_bound (fun b : Fin p =>
    Costed.mapM (fun d => Costed.ret (b,d)) (Exec.ofFnC (fun v : Fin p => v)).1)
    (Exec.ofFnC (fun v : Fin p => v)).1 (4*p+1) p (by
      intro b hb
      constructor
      · have hm := Costed.mapM_bound (fun d : Fin p => Costed.ret (b,d))
          (Exec.ofFnC (fun v : Fin p => v)).1 1 (by intro d hd; rfl)
        simp only [(Exec.ofFnC_spec _).1,List.length_ofFn] at *
        nlinarith
      · simp only [Costed.mapM_value,List.length_map,(Exec.ofFnC_spec _).1,List.length_ofFn]
        exact Nat.le_refl p)
  simp only [(Exec.ofFnC_spec _).1,List.length_ofFn] at hh
  simp only [seedsC,(Exec.ofFnC_spec _).2,(Exec.ofFnC_spec _).1]
  nlinarith

def doubleSeedsC (p : Nat) : Costed.Run (List (Seed p × Seed p)) :=
  let base := seedsC p
  let result := Costed.flatMapM (fun left => Costed.mapM (fun right => Costed.ret (left,right)) base.1) base.1
  (result.1,base.2+result.2+1)

theorem doubleSeedsC_value (p : Nat) : (doubleSeedsC p).1=doubleSeeds p := by
  simp only [doubleSeedsC,Costed.flatMapM_value,Costed.mapM_value,Costed.ret,seedsC_value,doubleSeeds]

theorem doubleSeedsC_bound (p : Nat) :
    (doubleSeedsC p).2 ≤ p*(5*p+4)+p+3+(p*p)*(5*(p*p)+4)+2 := by
  have hl : (seedsC p).1.length=p*p := by rw [seedsC_value,seeds_length]
  have hh := Costed.flatMapM_bound (fun left : Seed p => Costed.mapM
      (fun right => Costed.ret (left,right)) (seedsC p).1) (seedsC p).1 (4*(p*p)+1) (p*p) (by
    intro left hm
    constructor
    · have h := Costed.mapM_bound (fun right : Seed p => Costed.ret (left,right)) (seedsC p).1 1
        (by intro right hr; rfl)
      rw [hl] at h
      nlinarith
    · simp only [Costed.mapM_value,List.length_map,hl]
      exact Nat.le_refl _)
  rw [hl] at hh
  have hb := seedsC_bound p
  simp only [doubleSeedsC]
  nlinarith

def reversalSeedsC {n : Nat} (g : Exec.EGraph n) (s : Exec.State n) (r w : Fin n) (D : Nat) :=
  let anchors := Exec.anchorListC g s r
  let assignment := Exec.capacityAssignmentC g s r w D
  let result := Costed.filterM (fun z =>
    let load := Capacity.loadC assignment.1 z
    (decide (load.1=D),load.2+1)) anchors.1
  (w::result.1,anchors.2+assignment.2+result.2+2)

theorem reversalSeedsC_value {n : Nat} (g : Exec.EGraph n) (s : Exec.State n) (r w : Fin n) (D : Nat) :
    (reversalSeedsC g s r w D).1=Exec.reversalSeeds g s r w D := by
  simp only [reversalSeedsC,Costed.filterM_value,Exec.capacityAssignmentC_value,(Exec.anchorListC_spec _ _ _).1,
    (Capacity.loadC_spec _ _).1,Exec.reversalSeeds,Exec.saturatedAnchors]

def reversalBudget (n m e : Nat) := n*(3*m+e+12)+n+3+Exec.assignmentBudget n m e+n*(n+6)+3

theorem reversalSeedsC_bound {n : Nat} (g : Exec.EGraph n) (s : Exec.State n) (r w : Fin n) (D : Nat) :
    (reversalSeedsC g s r w D).2 ≤ reversalBudget n s.length g.edges.length := by
  have ha := Exec.anchorListC_spec g s r
  have hc := Exec.capacityAssignmentC_bound g s r w D
  have hl : (Exec.capacityAssignmentC g s r w D).1.length ≤ n := by
    rw [Exec.capacityAssignmentC_value]
    exact Nat.le_trans (Capacity.greedy_length _ _ _ _) (Nat.le_trans (List.length_filter_le _ _) (by simp))
  have hal : (Exec.anchorListC g s r).1.length ≤ n := by
    rw [ha.1]
    exact Nat.le_trans (List.length_filter_le _ _) (by simp)
  have hf := Costed.filterM_bound (fun z =>
    let load := Capacity.loadC (Exec.capacityAssignmentC g s r w D).1 z
    (decide (load.1=D),load.2+1)) (Exec.anchorListC g s r).1 (n+2) (by
      intro z hz
      simp only [(Capacity.loadC_spec _ _).2]
      omega)
  have hm := Nat.mul_le_mul_right (n+6) hal
  simp only [reversalSeedsC,reversalBudget]
  dsimp only at *
  nlinarith

def sampleUnionPreparedC {n : Nat} (labels anchors : List (Fin n)) (p : Nat) (hp : 0 < p)
    (seed : Seed p × Seed p) (left right : Nat) : Costed.Run (List (Fin n)) :=
  let l := sampleC labels labels p hp seed.1 left
  let r := sampleC labels anchors p hp seed.2 right
  let union := physicalUnionC l.1 r.1
  (union.1,l.2+r.2+union.2+3)

theorem sampleUnionPreparedC_value {n : Nat} (s : Exec.State n) (g : Exec.EGraph n)
    (r : Fin n) (p : Nat) (hp : 0 < p) (seed : Seed p × Seed p) :
    (sampleUnionPreparedC (ternaryVertices s) (Exec.anchorList g s r) p hp seed
      (leftCutoff p (Exec.mu s)) (rightCutoff p (Exec.mu s))).1 = sampleUnion g s p hp r seed := by
  simp only [sampleUnionPreparedC,sampleC_value,physicalUnionC_value,sampleUnion]

theorem sampleUnionPreparedC_bound {n : Nat} (labels anchors : List (Fin n)) (p : Nat) (hp : 0 < p)
    (seed : Seed p × Seed p) (left right : Nat)
    (hl : labels.length ≤ n) (ha : anchors.length ≤ n) :
    (sampleUnionPreparedC labels anchors p hp seed left right).2 ≤ 100*(n+1)^2 := by
  have h1 := sampleC_bound labels labels p hp seed.1 left
  have h2 := sampleC_bound labels anchors p hp seed.2 right
  have hll : (sampleC labels labels p hp seed.1 left).1.length ≤ n :=
    Nat.le_trans (by rw [sampleC,Costed.filterM_value]; exact List.length_filter_le _ _) hl
  have hrl : (sampleC labels anchors p hp seed.2 right).1.length ≤ n :=
    Nat.le_trans (by rw [sampleC,Costed.filterM_value]; exact List.length_filter_le _ _) ha
  have h3 := physicalUnionC_bound (sampleC labels labels p hp seed.1 left).1
    (sampleC labels anchors p hp seed.2 right).1
  have hp1 : labels.length*(2*labels.length+12) ≤ n*(2*n+12) := by gcongr
  have hp2 : anchors.length*(2*labels.length+12) ≤ n*(2*n+12) := by gcongr
  have hp3 : n*((sampleC labels labels p hp seed.1 left).1.length+
      (sampleC labels anchors p hp seed.2 right).1.length+7) ≤ n*(2*n+7) := by gcongr; omega
  simp only [sampleUnionPreparedC]
  nlinarith

theorem sampleUnionPreparedC_length {n : Nat} (labels anchors : List (Fin n)) (p : Nat) (hp : 0 < p)
    (seed : Seed p × Seed p) (left right : Nat) :
    (sampleUnionPreparedC labels anchors p hp seed left right).1.length ≤ n := by
  simp only [sampleUnionPreparedC,physicalUnionC_value,physicalUnion]
  exact Nat.le_trans (List.length_filter_le _ _) (by simp)

def acceptedSamplesC {n : Nat} (labels anchors : List (Fin n)) (p : Nat) (hp : 0 < p)
    (pairs : List (Seed p × Seed p)) (left right limit : Nat) :=
  Costed.filterMapM (fun seed =>
    let union := sampleUnionPreparedC labels anchors p hp seed left right
    let size := Costed.lengthC union.1
    (if size.1 ≤ limit then some union.1 else none,union.2+size.2+2)) pairs

theorem acceptedSamplesC_value {n : Nat} (s : Exec.State n) (g : Exec.EGraph n)
    (r : Fin n) (p : Nat) (hp : 0 < p) :
    (acceptedSamplesC (ternaryVertices s) (Exec.anchorList g s r) p hp (doubleSeeds p)
      (leftCutoff p (Exec.mu s)) (rightCutoff p (Exec.mu s)) (K*D2.R (Exec.mu s))).1 =
      (doubleSeeds p).filterMap (fun seed =>
        if (sampleUnion g s p hp r seed).length ≤ K*D2.R (Exec.mu s)
        then some (sampleUnion g s p hp r seed) else none) := by
  simp only [acceptedSamplesC,Costed.filterMapM_value,Costed.lengthC_spec,sampleUnionPreparedC_value]

theorem acceptedSamplesC_bound {n : Nat} (labels anchors : List (Fin n)) (p : Nat) (hp : 0 < p)
    (pairs : List (Seed p × Seed p)) (left right limit : Nat)
    (hl : labels.length ≤ n) (ha : anchors.length ≤ n) :
    (acceptedSamplesC labels anchors p hp pairs left right limit).2 ≤
      pairs.length*(100*(n+1)^2+n+6)+1 := by
  apply Costed.filterMapM_bound _ _ (100*(n+1)^2+n+3)
  intro seed hs
  have hu := sampleUnionPreparedC_bound labels anchors p hp seed left right hl ha
  have hlen := sampleUnionPreparedC_length labels anchors p hp seed left right
  simp only [Costed.lengthC_spec]
  omega

theorem acceptedSamplesC_length {n : Nat} (labels anchors : List (Fin n)) (p : Nat) (hp : 0 < p)
    (pairs : List (Seed p × Seed p)) (left right limit : Nat) :
    (acceptedSamplesC labels anchors p hp pairs left right limit).1.length ≤ pairs.length := by
  rw [acceptedSamplesC,Costed.filterMapM_value]
  exact List.length_filterMap_le _ _

def fullFamilyPreparedC {n : Nat} (g : Exec.EGraph n) (s : Exec.State n)
    (labels : List (Fin n)) (D R p : Nat) (hp : 0 < p)
    (pairs : List (Seed p × Seed p)) (left right : Nat) : Costed.Run (List (List (Fin n))) :=
  let inversion := Costed.flatMapM (fun r => Costed.mapM (fun w => reversalSeedsC g s r w D) labels) labels
  let sampling := Costed.flatMapM (fun r =>
    let anchors := Exec.anchorListC g s r
    let result := acceptedSamplesC labels anchors.1 p hp pairs left right (K*R)
    (result.1,anchors.2+result.2+1)) labels
  let result := Exec.appendC inversion.1 sampling.1
  (result.1,inversion.2+sampling.2+result.2+3)

theorem fullFamilyPreparedC_value {n : Nat} (g : Exec.EGraph n) (s : Exec.State n)
    (p : Nat) (hp : 0 < p) :
    (fullFamilyPreparedC g s (ternaryVertices s) (D2.D (Exec.mu s)) (D2.R (Exec.mu s)) p hp
      (doubleSeeds p) (leftCutoff p (Exec.mu s)) (rightCutoff p (Exec.mu s))).1 = fullFamily g s p hp := by
  simp only [fullFamilyPreparedC,(Exec.appendC_spec _ _).1,Costed.flatMapM_value,Costed.mapM_value,
    reversalSeedsC_value,(Exec.anchorListC_spec _ _ _).1,acceptedSamplesC_value,fullFamily,samplingFamily,sampleUnion]

def fullFamilyC {n : Nat} (g : Exec.EGraph n) (s : Exec.State n) (p : Nat) (hp : 0 < p) :
    Costed.Run (List (List (Fin n))) :=
  let labels := familyTernaryVerticesC s
  let measure := Exec.muC s
  let degree := D2.DC measure.1
  let root := D2.RC measure.1
  let pairs := doubleSeedsC p
  let left := ceilDiv (p*a*root.1) measure.1
  let right := ceilDiv (p*a*degree.1) measure.1
  let result := fullFamilyPreparedC g s labels.1 degree.1 root.1 p hp pairs.1 left right
  (result.1,labels.2+measure.2+degree.2+root.2+pairs.2+result.2+15)

theorem fullFamilyC_value {n : Nat} (g : Exec.EGraph n) (s : Exec.State n) (p : Nat) (hp : 0 < p) :
    (fullFamilyC g s p hp).1=fullFamily g s p hp := by
  simp only [fullFamilyC,familyTernaryVerticesC_value,(Exec.muC_spec _).1,D2.DC_value,D2.RC_value,doubleSeedsC_value]
  exact fullFamilyPreparedC_value g s p hp

def familyPreparedBudget (n m e count : Nat) : Nat :=
  n*(n*(reversalBudget n m e+3)+n+4)+1+
  n*((n*(3*m+e+12)+n+3)+(count*(100*(n+1)^2+n+6)+1)+1+count+3)+1+n*n+4

theorem fullFamilyPreparedC_bound {n : Nat} (g : Exec.EGraph n) (s : Exec.State n)
    (labels : List (Fin n)) (D R p : Nat) (hp : 0 < p)
    (pairs : List (Seed p × Seed p)) (left right : Nat) (hl : labels.length ≤ n) :
    (fullFamilyPreparedC g s labels D R p hp pairs left right).2 ≤
      familyPreparedBudget n s.length g.edges.length pairs.length := by
  have hlocal : ∀ r : Fin n, (Costed.mapM (fun w => reversalSeedsC g s r w D) labels).2 ≤
      n*(reversalBudget n s.length g.edges.length+3)+1 := by
    intro r
    have h := Costed.mapM_bound (fun w => reversalSeedsC g s r w D) labels
      (reversalBudget n s.length g.edges.length) (by intro w hw; exact reversalSeedsC_bound g s r w D)
    exact Nat.le_trans h (Nat.add_le_add_right (Nat.mul_le_mul_right _ hl) 1)
  have hi := Costed.flatMapM_bound (fun r => Costed.mapM (fun w => reversalSeedsC g s r w D) labels) labels
    (n*(reversalBudget n s.length g.edges.length+3)+1) n (by
      intro r hr
      exact ⟨hlocal r,by simpa only [Costed.mapM_value,List.length_map] using hl⟩)
  have hip := Nat.mul_le_mul_right (n*(reversalBudget n s.length g.edges.length+3)+1+n+3) hl
  have hil : (Costed.flatMapM (fun r => Costed.mapM (fun w => reversalSeedsC g s r w D) labels) labels).1.length ≤ n*n := by
    rw [Costed.flatMapM_value]
    have h := flatMap_length_bound labels (fun r => (Costed.mapM (fun w => reversalSeedsC g s r w D) labels).1)
      n (by intro r hr; simpa only [Costed.mapM_value,List.length_map] using hl)
    exact Nat.le_trans h (Nat.mul_le_mul_right _ hl)
  have hs := Costed.flatMapM_bound (fun r : Fin n =>
    let anchors := Exec.anchorListC g s r
    let result := acceptedSamplesC labels anchors.1 p hp pairs left right (K*R)
    (result.1,anchors.2+result.2+1)) labels
    ((n*(3*s.length+g.edges.length+12)+n+3)+(pairs.length*(100*(n+1)^2+n+6)+1)+1) pairs.length (by
      intro r hr
      have ha := Exec.anchorListC_spec g s r
      have hal : (Exec.anchorListC g s r).1.length ≤ n := by
        rw [ha.1]
        exact Nat.le_trans (List.length_filter_le _ _) (by simp)
      have hb := acceptedSamplesC_bound labels (Exec.anchorListC g s r).1 p hp pairs left right (K*R) hl hal
      have hc := acceptedSamplesC_length labels (Exec.anchorListC g s r).1 p hp pairs left right (K*R)
      exact ⟨by dsimp only; omega,hc⟩)
  have hsp := Nat.mul_le_mul_right
    ((n*(3*s.length+g.edges.length+12)+n+3)+(pairs.length*(100*(n+1)^2+n+6)+1)+1+pairs.length+3) hl
  simp only [fullFamilyPreparedC,(Exec.appendC_spec _ _).2,familyPreparedBudget]
  dsimp only at *
  nlinarith

def fullFamilyBudget (n m e p : Nat) : Nat :=
  (n*(3*m+10)+n+3)+(n*(3*m+12)+n+4)+
  (20*(n^2+2)^2+2)+20*(n+2)^2+
  (p*(5*p+4)+p+3+(p*p)*(5*(p*p)+4)+2)+
  familyPreparedBudget n m e ((p*p)*(p*p))+15

theorem fullFamilyC_bound {n : Nat} (g : Exec.EGraph n) (s : Exec.State n) (p : Nat) (hp : 0 < p) :
    (fullFamilyC g s p hp).2 ≤ fullFamilyBudget n s.length g.edges.length p := by
  have hlabels := familyTernaryVerticesC_bound s
  have hmu := (Exec.muC_spec s).2
  have hm : (Exec.muC s).1 ≤ n := by rw [(Exec.muC_spec _).1]; exact D2.mu_le_vertices s
  have hd := D2.DC_bound (Exec.muC s).1
  have hd' : (D2.DC (Exec.muC s).1).2 ≤ 20*(n^2+2)^2+2 := hd.trans (by gcongr)
  have hr := D2.RC_bound (Exec.muC s).1
  have hr' : (D2.RC (Exec.muC s).1).2 ≤ 20*(n+2)^2 := hr.trans (by gcongr)
  have hpairs := doubleSeedsC_bound p
  have hl : (familyTernaryVerticesC s).1.length ≤ n := by
    rw [familyTernaryVerticesC_value,ternaryVertices_length]
    exact D2.mu_le_vertices s
  have hpairslen : (doubleSeedsC p).1.length=(p*p)*(p*p) := by rw [doubleSeedsC_value,doubleSeeds_length]
  have hresult := fullFamilyPreparedC_bound g s (familyTernaryVerticesC s).1
    (D2.DC (Exec.muC s).1).1 (D2.RC (Exec.muC s).1).1 p hp (doubleSeedsC p).1
    (ceilDiv (p*a*(D2.RC (Exec.muC s).1).1) (Exec.muC s).1)
    (ceilDiv (p*a*(D2.DC (Exec.muC s).1).1) (Exec.muC s).1) hl
  rw [hpairslen] at hresult
  simp only [fullFamilyC,fullFamilyBudget]
  omega

theorem fullFamilyBudget_mono (n m M e E p P : Nat) (hm : m ≤ M) (he : e ≤ E) (hp : p ≤ P) :
    fullFamilyBudget n m e p ≤ fullFamilyBudget n M E P := by
  unfold fullFamilyBudget familyPreparedBudget reversalBudget Exec.assignmentBudget
  gcongr

theorem fullFamilyC_polynomial {n : Nat} (g : Exec.EGraph n) (s : Exec.State n) (p : Nat) (hp : 0 < p)
    (hs : s.length ≤ 3*n) (he : g.edges.length ≤ n*n) (hb : p ≤ 2*n) :
    (fullFamilyC g s p hp).2 ≤ fullFamilyBudget n (3*n) (n*n) (2*n) :=
  (fullFamilyC_bound g s p hp).trans (fullFamilyBudget_mono _ _ _ _ _ _ _ hs he hb)

end Sampling
end SmallDiameterColoring
