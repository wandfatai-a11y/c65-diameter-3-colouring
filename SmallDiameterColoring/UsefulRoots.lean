import SmallDiameterColoring.Inversion
import SmallDiameterColoring.B2

namespace SmallDiameterColoring
namespace Exec

def colorClass {n : Nat} (s : State n) (f : Coloring n) (c : Color) : List (Fin n) :=
  (List.finRange n).filter fun v => decide (Ternary s v ∧ f v = c)

theorem colorClass_mem {n : Nat} (s : State n) (f : Coloring n) (c : Color) (v : Fin n) :
    v ∈ colorClass s f c ↔ Ternary s v ∧ f v = c := by
  simp only [colorClass,List.mem_filter,decide_eq_true_eq]
  exact ⟨fun h => h.2,fun h => ⟨List.mem_ofFn.mpr ⟨v,rfl⟩,h⟩⟩

theorem colorClass_nodup {n : Nat} (s : State n) (f : Coloring n) (c : Color) :
    (colorClass s f c).Nodup := (finRange_nodup n).filter _

def classCount {n : Nat} (s : State n) (f : Coloring n) (c : Color) : Nat :=
  (colorClass s f c).length

theorem classCount_count {n : Nat} (s : State n) (f : Coloring n) (c : Color) :
    classCount s f c = (List.finRange n).countP (fun v => decide (Ternary s v ∧ f v = c)) :=
  List.countP_eq_length_filter.symm

theorem classes_cover {n : Nat} (s : State n) (f : Coloring n) :
    mu s ≤ classCount s f 0+classCount s f 1+classCount s f 2 := by
  simp only [classCount_count]
  apply cover_three
  intro v hv ht
  have htern : Ternary s v := of_decide_eq_true ht
  have hc : f v = 0 ∨ f v = 1 ∨ f v = 2 :=
    (forall_colors (fun c => c = 0 ∨ c = 1 ∨ c = 2)).mpr (by simp) (f v)
  rcases hc with hc | hc | hc
  · exact Or.inl (decide_eq_true ⟨htern,hc⟩)
  · exact Or.inr (Or.inl (decide_eq_true ⟨htern,hc⟩))
  · exact Or.inr (Or.inr (decide_eq_true ⟨htern,hc⟩))

def largestColor {n : Nat} (s : State n) (f : Coloring n) : Color :=
  if classCount s f 0 ≥ classCount s f 1 ∧ classCount s f 0 ≥ classCount s f 2 then 0
  else if classCount s f 1 ≥ classCount s f 2 then 1 else 2

theorem largestClass_bound {n : Nat} (s : State n) (f : Coloring n) :
    mu s ≤ 3*classCount s f (largestColor s f) := by
  have h := classes_cover s f
  unfold largestColor
  split
  · rename_i h0; omega
  · rename_i h0; split <;> omega

theorem class_independent {n : Nat} (g : EGraph n) (s : State n) (f : Coloring n)
    (hf : Valid g.graph (sem s) f) (c : Color) (u w : Fin n)
    (hu : u ∈ colorClass s f c) (hw : w ∈ colorClass s f c) : ¬ g.graph.Adj u w := by
  intro he
  exact hf.2 u w he (((colorClass_mem s f c u).mp hu).2.trans
    ((colorClass_mem s f c w).mp hw).2.symm)

def commonWitness {n : Nat} (g : EGraph n) (s : State n) (u w : Fin n) : Option (Fin n) :=
  if u = w then none else
  (List.finRange n).find? fun x => decide (Ternary s x ∧ g.graph.Adj u x ∧ g.graph.Adj x w)

theorem commonWitness_some {n : Nat} (g : EGraph n) (s : State n) (u w x : Fin n)
    (h : commonWitness g s u w = some x) :
    u ≠ w ∧ Ternary s x ∧ g.graph.Adj u x ∧ g.graph.Adj x w := by
  unfold commonWitness at h
  split at h
  · simp at h
  · rename_i hne
    exact ⟨hne,of_decide_eq_true (List.find?_eq_some_iff_append.mp h).1⟩

theorem class_commonWitness {n : Nat} (g : EGraph n) (s : State n) (f : Coloring n)
    (hf : Valid g.graph (sem s) f) (c : Color) (u w : Fin n)
    (hu : u ∈ colorClass s f c) (hw : w ∈ colorClass s f c)
    (hne : u ≠ w) (hb : RadiusTwo g s u w) : ∃ x, commonWitness g s u w = some x := by
  rcases hb with he | he | ⟨x,hx,hux,hxw⟩
  · exact False.elim (hne he.symm)
  · exact False.elim (class_independent g s f hf c u w hu hw he)
  · unfold commonWitness
    simp only [hne,ite_false]
    cases he : (List.finRange n).find? (fun y => decide (Ternary s y ∧ g.graph.Adj u y ∧ g.graph.Adj y w)) with
    | some y => exact ⟨y,rfl⟩
    | none =>
      have hh := (List.find?_eq_none.mp he) x (List.mem_ofFn.mpr ⟨x,rfl⟩)
      simp [hx,hux,hxw] at hh

theorem radiusTwo_symm {n : Nat} (g : EGraph n) (s : State n) (u v : Fin n) :
    RadiusTwo g s u v ↔ RadiusTwo g s v u := by
  have one : ∀ u v, RadiusTwo g s u v → RadiusTwo g s v u := by
    intro a b h
    rcases h with he | he | ⟨x,hx,hax,hxb⟩
    · exact Or.inl he.symm
    · exact Or.inr (Or.inl (g.symm he))
    · exact Or.inr (Or.inr ⟨x,hx,g.symm hxb,g.symm hax⟩)
  exact ⟨one u v,one v u⟩

def badRoots {n : Nat} (g : EGraph n) (s : State n) (f : Coloring n) (c : Color) (x : Fin n) : List (Fin n) :=
  (colorClass s f c).filter fun r => decide (¬ RadiusTwo g s r x)

theorem badRoots_bound {n : Nat} (g : EGraph n) (s : State n) (f : Coloring n) (c : Color)
    (E : Nat) (hd : DiameterTwo g) (hs : Saturated g s) (hne : ¬ HasEmpty s)
    (h2 : NoB2 g s E) (x : Fin n) (hx : Ternary s x) : (badRoots g s f c x).length < E := by
  have hlen : (badRoots g s f c x).length ≤ outsideCount g s x := by
    rw [outsideCount,List.countP_eq_length_filter]
    apply nodup_length_le_subset _ _ ((colorClass_nodup s f c).filter _)
    intro r hr
    obtain ⟨hrA,hrbad⟩ := List.mem_filter.mp hr
    have hc := (colorClass_mem s f c r).mp hrA
    have hnot : ¬ RadiusTwo g s x r := by
      intro he; exact (of_decide_eq_true hrbad) ((radiusTwo_symm g s x r).mp he)
    exact List.mem_filter.mpr ⟨List.mem_ofFn.mpr ⟨r,rfl⟩,decide_eq_true ⟨hc.1,hnot⟩⟩
  have hout := outside_ball_bound g s E hd hs hne h2 x hx
    (fun r => decide (Ternary s r ∧ ¬ RadiusTwo g s x r))
    (by intro r; exact decide_eq_true_iff)
  exact Nat.lt_of_le_of_lt hlen hout

-- Finite double counting: all pair witnesses below are fixed before a root.
def sumOn {α : Type} (xs : List α) (f : α → Nat) : Nat := (xs.map f).sum

theorem sumOn_add {α : Type} (xs : List α) (f h : α → Nat) :
    sumOn xs (fun x => f x+h x) = sumOn xs f+sumOn xs h := by
  induction xs with
  | nil => simp [sumOn]
  | cons x xs ih => simp only [sumOn,List.map_cons,List.sum_cons] at ih ⊢; omega

theorem sumOn_swap {α β : Type} (xs : List α) (ys : List β) (v : α → β → Nat) :
    sumOn xs (fun x => sumOn ys (v x)) = sumOn ys (fun y => sumOn xs (fun x => v x y)) := by
  induction xs with
  | nil =>
    change 0 = sumOn ys (fun _ => 0)
    induction ys with
    | nil => rfl
    | cons y ys ih => simpa only [sumOn,List.map_cons,List.sum_cons,Nat.zero_add] using ih
  | cons x xs ih =>
    change sumOn ys (v x)+sumOn xs (fun a => sumOn ys (v a)) = _
    rw [ih,← sumOn_add]
    rfl

theorem sumOn_upper {α : Type} (xs : List α) (f : α → Nat) (B : Nat)
    (h : ∀ x ∈ xs, f x ≤ B) : sumOn xs f ≤ xs.length*B := by
  induction xs with
  | nil => simp [sumOn]
  | cons x xs ih =>
    have hx := h x (by simp)
    have ht := ih (by intro y hy; exact h y (by simp [hy]))
    simp only [sumOn,List.map_cons,List.sum_cons,List.length_cons,Nat.add_mul,Nat.one_mul] at ht ⊢
    omega

theorem sumOn_lower {α : Type} (xs : List α) (f : α → Nat) (B : Nat)
    (h : ∀ x ∈ xs, B ≤ f x) : xs.length*B ≤ sumOn xs f := by
  induction xs with
  | nil => simp [sumOn]
  | cons x xs ih =>
    have hx := h x (by simp)
    have ht := ih (by intro y hy; exact h y (by simp [hy]))
    simp only [sumOn,List.map_cons,List.sum_cons,List.length_cons,Nat.add_mul,Nat.one_mul] at ht ⊢
    omega

theorem finite_average {α : Type} (xs : List α) (loss : α → Nat) (B : Nat)
    (hne : 0 < xs.length) (h : sumOn xs loss ≤ xs.length*B) :
    ∃ x ∈ xs, loss x ≤ B := by
  classical
  apply Classical.byContradiction
  intro hn
  have hl : ∀ x ∈ xs, B+1 ≤ loss x := by
    intro x hx
    have hh : ¬ loss x ≤ B := fun he => hn ⟨x,hx,he⟩
    omega
  have hs := sumOn_lower xs loss (B+1) hl
  rw [Nat.mul_add,Nat.mul_one] at hs
  omega

theorem root_average {α β : Type} (roots : List α) (pairs : List β) (loss : α → β → Nat)
    (E : Nat) (hne : 0 < roots.length)
    (hpair : ∀ p ∈ pairs, sumOn roots (fun r => loss r p) ≤ E)
    (hpairs : pairs.length ≤ roots.length*roots.length) :
    ∃ r ∈ roots, sumOn pairs (loss r) ≤ roots.length*E := by
  apply finite_average roots (fun r => sumOn pairs (loss r)) (roots.length*E) hne
  rw [sumOn_swap]
  have ht := sumOn_upper pairs (fun p => sumOn roots (fun r => loss r p)) E hpair
  have hm := Nat.mul_le_mul_right E hpairs
  exact Nat.le_trans ht (by simpa [Nat.mul_assoc] using hm)

theorem sumOn_zero {α : Type} (xs : List α) : sumOn xs (fun _ => 0) = 0 := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simpa only [sumOn,List.map_cons,List.sum_cons,Nat.zero_add] using ih

theorem sumOn_indicator {α : Type} (xs : List α) (p : α → Bool) :
    sumOn xs (fun x => if p x then 1 else 0) = xs.countP p := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change (if p x then 1 else 0)+sumOn xs (fun a => if p a then 1 else 0) = _
    rw [ih,List.countP_cons]
    omega

def orderedPairs {n : Nat} (a : List (Fin n)) : List (Fin n × Fin n) :=
  a.flatMap fun w => a.map fun u => (u,w)

theorem orderedPairs_length {n : Nat} (a : List (Fin n)) : (orderedPairs a).length = a.length*a.length := by
  exact length_flatMap_const _ _ _ (by intro w hw; simp)

def pairLost {n : Nat} (g : EGraph n) (s : State n) (r : Fin n) (p : Fin n × Fin n) : Bool :=
  match commonWitness g s p.1 p.2 with
  | none => false
  | some x => decide (¬ RadiusTwo g s r x)

def rootLoss {n : Nat} (g : EGraph n) (s : State n) (a : List (Fin n)) (r : Fin n) : Nat :=
  sumOn (orderedPairs a) fun p => if pairLost g s r p then 1 else 0

theorem fixed_pair_loss_bound {n : Nat} (g : EGraph n) (s : State n) (f : Coloring n) (c : Color)
    (E : Nat) (hd : DiameterTwo g) (hs : Saturated g s) (hne : ¬ HasEmpty s)
    (h2 : NoB2 g s E) (p : Fin n × Fin n) :
    sumOn (colorClass s f c) (fun r => if pairLost g s r p then 1 else 0) ≤ E := by
  cases he : commonWitness g s p.1 p.2 with
  | none => simp only [pairLost,he,Bool.false_eq_true,ite_false,sumOn_zero]; omega
  | some x =>
    have hx := (commonWitness_some g s _ _ x he).2.1
    have hb := badRoots_bound g s f c E hd hs hne h2 x hx
    simp only [pairLost,he]
    rw [sumOn_indicator,List.countP_eq_length_filter]
    exact Nat.le_of_lt hb

theorem favorable_root {n : Nat} (g : EGraph n) (s : State n) (f : Coloring n)
    (E : Nat) (hd : DiameterTwo g) (hs : Saturated g s) (hne : ¬ HasEmpty s)
    (h2 : NoB2 g s E) (hmu : 0 < mu s) :
    let a := colorClass s f (largestColor s f)
    ∃ r ∈ a, rootLoss g s a r ≤ a.length*E := by
  dsimp only
  have hp : 0 < (colorClass s f (largestColor s f)).length := by
    have hh := largestClass_bound s f
    change mu s ≤ 3*(colorClass s f (largestColor s f)).length at hh
    omega
  apply root_average _ _ (fun r p => if pairLost g s r p then 1 else 0) E hp
  · intro p hpm; exact fixed_pair_loss_bound g s f _ E hd hs hne h2 p
  · rw [orderedPairs_length]; exact Nat.le_refl _

theorem sumOn_append {α : Type} (xs ys : List α) (f : α → Nat) :
    sumOn (xs++ys) f = sumOn xs f+sumOn ys f := by
  induction xs with
  | nil => simp [sumOn]
  | cons x xs ih =>
    change f x+sumOn (xs++ys) f = (f x+sumOn xs f)+sumOn ys f
    rw [ih]
    omega

theorem sumOn_flatMap {α β : Type} (xs : List α) (ys : α → List β) (f : β → Nat) :
    sumOn (xs.flatMap ys) f = sumOn xs (fun x => sumOn (ys x) f) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [List.flatMap_cons,sumOn_append,ih]; rfl

def targetLoss {n : Nat} (g : EGraph n) (s : State n) (a : List (Fin n)) (r w : Fin n) : Nat :=
  a.countP fun u => pairLost g s r (u,w)

theorem rootLoss_targets {n : Nat} (g : EGraph n) (s : State n) (a : List (Fin n)) (r : Fin n) :
    rootLoss g s a r = sumOn a (targetLoss g s a r) := by
  unfold rootLoss orderedPairs
  rw [sumOn_flatMap]
  apply congrArg (sumOn a)
  funext w
  unfold sumOn
  rw [List.map_map]
  exact sumOn_indicator a _

def goodTargets {n : Nat} (g : EGraph n) (s : State n) (a : List (Fin n)) (r : Fin n) : List (Fin n) :=
  a.filter fun w => decide (4*targetLoss g s a r w ≤ a.length)

theorem weighted_bad_count {α : Type} (xs : List α) (loss : α → Nat) (threshold : Nat) :
    threshold*(xs.countP (fun x => decide (threshold < 4*loss x))) ≤ 4*sumOn xs loss := by
  induction xs with
  | nil => simp [sumOn]
  | cons x xs ih =>
    simp only [List.countP_cons,sumOn,List.map_cons,List.sum_cons,Nat.mul_add] at ih ⊢
    by_cases hx : threshold < 4*loss x <;>
      simp only [hx,decide_true,decide_false,Bool.false_eq_true,ite_true,ite_false,
        Nat.mul_add,Nat.mul_one,Nat.mul_zero,Nat.add_zero] <;> omega

theorem complement_count {α : Type} (xs : List α) (loss : α → Nat) (threshold : Nat) :
    (xs.filter (fun x => decide (4*loss x ≤ threshold))).length+
      xs.countP (fun x => decide (threshold < 4*loss x)) = xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    by_cases hx : 4*loss x ≤ threshold
    · have hnot : ¬ threshold < 4*loss x := by omega
      simp only [List.filter_cons,List.countP_cons,hx,hnot,decide_true,decide_false,
        Bool.false_eq_true,ite_true,ite_false,List.length_cons,Nat.add_zero]
      omega
    · have hgt : threshold < 4*loss x := by omega
      simp only [List.filter_cons,List.countP_cons,hx,hgt,decide_true,decide_false,
        Bool.false_eq_true,ite_true,ite_false,List.length_cons]
      omega

theorem goodTargets_bound {n : Nat} (g : EGraph n) (s : State n) (a : List (Fin n))
    (r : Fin n) (E : Nat) (hpos : 0 < a.length) (hroot : rootLoss g s a r ≤ a.length*E)
    (he : 8*E ≤ a.length) : a.length ≤ 2*(goodTargets g s a r).length := by
  have hw := weighted_bad_count a (targetLoss g s a r) a.length
  have ht := complement_count a (targetLoss g s a r) a.length
  rw [rootLoss_targets] at hroot
  have hm := Nat.mul_le_mul_left 4 hroot
  have hc : a.length*(a.countP (fun w => decide (a.length < 4*targetLoss g s a r w))) ≤ a.length*(4*E) := by
    exact Nat.le_trans hw (by simpa [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using hm)
  have hb := Nat.le_of_mul_le_mul_left hc hpos
  unfold goodTargets
  omega

def retained {n : Nat} (g : EGraph n) (s : State n) (r w u : Fin n) : Bool :=
  match commonWitness g s u w with
  | none => false
  | some x => decide (RadiusTwo g s r x)

def retainedOrigins {n : Nat} (g : EGraph n) (s : State n) (a : List (Fin n)) (r w : Fin n) : List (Fin n) :=
  a.filter (retained g s r w)

theorem cover_four {α : Type} (xs : List α) (p q r t : α → Bool)
    (h : ∀ x ∈ xs, p x = true ∨ q x = true ∨ r x = true ∨ t x = true) :
    xs.length ≤ xs.countP p+xs.countP q+xs.countP r+xs.countP t := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have hx := h x (by simp)
    have ht := ih (by intro y hy; exact h y (by simp [hy]))
    simp only [List.length_cons,List.countP_cons]
    cases hp : p x <;> cases hq : q x <;> cases hr : r x <;> cases ht' : t x <;>
      simp_all <;> omega

theorem retained_cover {n : Nat} (g : EGraph n) (s : State n) (f : Coloring n) (c : Color)
    (hf : Valid g.graph (sem s) f) (r w : Fin n) (hw : w ∈ colorClass s f c) :
    let a := colorClass s f c
    a.length ≤ (retainedOrigins g s a r w).length+targetLoss g s a r w+
      a.countP (fun u => decide (u = w))+(badRoots g s f c w).length := by
  dsimp only
  have hh := cover_four (colorClass s f c) (retained g s r w)
    (fun u => pairLost g s r (u,w)) (fun u => decide (u = w))
    (fun u => decide (¬ RadiusTwo g s u w)) (by
      intro u hu
      by_cases he : u = w
      · exact Or.inr (Or.inr (Or.inl (decide_eq_true he)))
      by_cases hb : RadiusTwo g s u w
      · obtain ⟨x,hx⟩ := class_commonWitness g s f hf c u w hu hw he hb
        by_cases hr : RadiusTwo g s r x
        · apply Or.inl
          simp [retained,hx,hr]
        · apply Or.inr; apply Or.inl
          simp [pairLost,hx,hr]
      · exact Or.inr (Or.inr (Or.inr (decide_eq_true hb))))
  simp only [retainedOrigins,badRoots,targetLoss,List.countP_eq_length_filter] at hh ⊢
  exact hh

theorem retainedOrigins_bound {n : Nat} (g : EGraph n) (s : State n) (f : Coloring n) (c : Color)
    (hf : Valid g.graph (sem s) f) (E : Nat) (hd : DiameterTwo g) (hs : Saturated g s)
    (hne : ¬ HasEmpty s) (h2 : NoB2 g s E) (r w : Fin n)
    (hw : w ∈ goodTargets g s (colorClass s f c) r)
    (hsmall : 8*(E+1) ≤ (colorClass s f c).length) :
    (colorClass s f c).length ≤ 2*(retainedOrigins g s (colorClass s f c) r w).length := by
  have hm := List.mem_filter.mp hw
  have hclass := (colorClass_mem s f c w).mp hm.1
  have hcover := retained_cover g s f c hf r w hm.1
  have hfar := badRoots_bound g s f c E hd hs hne h2 w hclass.1
  have hself := Capacity.count_nodup_le_one (colorClass s f c) w (colorClass_nodup s f c)
  have hself' : (colorClass s f c).countP (fun u => decide (u = w)) ≤ 1 := by
    simpa only [eq_comm] using hself
  have hloss : 4*targetLoss g s (colorClass s f c) r w ≤ (colorClass s f c).length :=
    of_decide_eq_true hm.2
  dsimp only at hcover
  omega

theorem useful_root {n : Nat} (g : EGraph n) (s : State n) (f : Coloring n)
    (hf : Valid g.graph (sem s) f) (E : Nat) (hd : DiameterTwo g) (hs : Saturated g s)
    (hne : ¬ HasEmpty s) (h2 : NoB2 g s E) (hsmall : 24*(E+1) ≤ mu s) :
    let a := colorClass s f (largestColor s f)
    ∃ r ∈ a, rootLoss g s a r ≤ a.length*E ∧
      a.length ≤ 2*(goodTargets g s a r).length ∧
      ∀ w ∈ goodTargets g s a r, a.length ≤ 2*(retainedOrigins g s a r w).length := by
  dsimp only
  have hclass := largestClass_bound s f
  change mu s ≤ 3*(colorClass s f (largestColor s f)).length at hclass
  have hpos : 0 < mu s := by omega
  have hposA : 0 < (colorClass s f (largestColor s f)).length := by omega
  have hA : 8*(E+1) ≤ (colorClass s f (largestColor s f)).length := by omega
  obtain ⟨r,hr,hroot⟩ := favorable_root g s f E hd hs hne h2 hpos
  refine ⟨r,hr,hroot,goodTargets_bound g s _ r E hposA hroot (by omega),?_⟩
  intro w hw
  exact retainedOrigins_bound g s f _ hf E hd hs hne h2 r w hw hA

theorem retained_incidence {n : Nat} (g : EGraph n) (s : State n) (f : Coloring n) (c : Color)
    (hf : Valid g.graph (sem s) f) (r w u : Fin n)
    (hr : r ∈ colorClass s f c) (hw : w ∈ colorClass s f c)
    (hu : u ∈ retainedOrigins g s (colorClass s f c) r w) : ∃ z, Incidence g s r w u z := by
  have hm := List.mem_filter.mp hu
  have hcR := (colorClass_mem s f c r).mp hr
  have hcW := (colorClass_mem s f c w).mp hw
  have hcU := (colorClass_mem s f c u).mp hm.1
  cases hx : commonWitness g s u w with
  | none => simp [retained,hx] at hm
  | some x =>
    have hrx : RadiusTwo g s r x := by simpa [retained,hx] using hm.2
    have hroute := commonWitness_some g s u w x hx
    exact useful_incidence g s f hf r w u x hcR.1 hcW.1 hcU.1 hroute.2.1 hroute.1
      (hcR.2.trans hcU.2.symm) (g.symm hroute.2.2.1) hroute.2.2.2 hrx

end Exec
end SmallDiameterColoring
