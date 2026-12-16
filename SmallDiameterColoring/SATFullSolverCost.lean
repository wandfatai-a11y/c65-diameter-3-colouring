import SmallDiameterColoring.SATPhaseCosts

namespace SmallDiameterColoring
namespace TwoSAT

def solveFullC : (n : Nat) → Formula n → Costed.Run (Option (AssignmentC n))
  | 0,f =>
    let test := satisfiesC (fun v => Fin.elim0 v) f
    (if test.1 then some (fun v => Fin.elim0 v) else none,test.2+2)
  | n+1,f =>
    let e := eliminateC f
    let c := canonicalC e.1
    let child := solveFullC n c.1
    match child.1 with
    | none => (none,e.2+c.2+child.2+3)
    | some a =>
      let pivot := pickPivotC f a
      (some (extendC pivot.1 a),e.2+c.2+child.2+pivot.2+5)

theorem solveFullC_query (n : Nat) (f : Formula n) (a : AssignmentC n)
    (h : (solveFullC n f).1 = some a) : ∀ v, (a v).2 ≤ n+1 := by
  induction n with
  | zero => intro v; exact Fin.elim0 v
  | succ n ih =>
    simp only [solveFullC] at h
    cases he : (solveFullC n (canonicalC (eliminateC f).1).1).1 with
    | none => simp only [he] at h; exact Option.noConfusion h
    | some b =>
      simp only [he] at h
      have ha : extendC (pickPivotC f b).1 b = a := Option.some.inj h
      subst a
      intro v
      exact extendC_bound _ b (n+1) (ih _ b he) v

theorem solveFullC_value (n : Nat) (f : Formula n) :
    (solveFullC n f).1.map eraseAssignment = solve n f := by
  induction n with
  | zero =>
    have ht := satisfiesC_spec (fun v : Fin 0 => Fin.elim0 v) f
    have he : eraseAssignment (fun v : Fin 0 => Fin.elim0 v) = (fun v : Fin 0 => Fin.elim0 v) := by
      funext v; exact Fin.elim0 v
    rw [he] at ht
    cases hc : (satisfiesC (fun v : Fin 0 => Fin.elim0 v) f).1 <;>
      simp [solveFullC,solve,hc,← ht,he]
  | succ n ih =>
    simp only [solveFullC,eliminateC_value,canonicalC_result,solve]
    have hi := ih (canonical (eliminate f))
    cases he : (solveFullC n (canonical (eliminate f))).1 with
    | none =>
      simp only [he,Option.map_none] at hi ⊢
      rw [← hi]
      rfl
    | some a =>
      simp only [he,Option.map_some] at hi ⊢
      rw [← hi]
      simp [Option.map,extendC_value,pickPivotC_value]

def fullStage (n m : Nat) : Nat := 1000*(n+1)^2*(m+1)^2*(widthBound n+1)

theorem fullStage_dominates (n m : Nat) :
    100*(m+1)^2+(50*(n+1)^2+widthBound n*(m+m*m+3)+2)+m*(n+21)+10+5 ≤ fullStage n m := by
  unfold fullStage widthBound
  ring_nf
  omega

theorem canonical_elimination_bound {n : Nat} (f : Formula (n+1)) :
    (canonicalC (eliminateC f).1).2 ≤
      50*(n+1+1)^2+widthBound (n+1)*(f.length+f.length*f.length+3)+2 := by
  rw [eliminateC_value]
  have hc := canonicalC_bound (eliminate f)
  have hlen := eliminate_length f
  have hwidth := widthBound_mono (n+1) n (by omega)
  have hmul := Nat.mul_le_mul hwidth (Nat.add_le_add_right hlen 3)
  have hn := Nat.mul_le_mul_left 50 (Nat.pow_le_pow_left (show n+1 ≤ n+1+1 by omega) 2)
  change (canonicalC (eliminate f)).2 ≤ 50*(n+1+1)^2+widthBound (n+1)*(f.length+f.length*f.length+3)+2
  have hc' : (canonicalC (eliminate f)).2 ≤ 50*(n+1)^2+widthBound n*((eliminate f).length+3)+2 := by
    simpa only [widthBound,Nat.pow_two,Nat.mul_assoc] using hc
  omega

def fullSchedule : (n : Nat) → Formula n → Nat
  | 0,f => fullStage 0 f.length
  | n+1,f => fullStage (n+1) f.length+fullSchedule n (canonical (eliminate f))

theorem solveFullC_schedule (n : Nat) (f : Formula n) : (solveFullC n f).2 ≤ fullSchedule n f := by
  induction n with
  | zero =>
    have hb := satisfiesC_bound (fun v : Fin 0 => Fin.elim0 v) 1 (fun v => Fin.elim0 v) f
    have hs := fullStage_dominates 0 f.length
    simp only [solveFullC,fullSchedule]
    nlinarith
  | succ n ih =>
    have hc := canonical_elimination_bound f
    rw [eliminateC_value] at hc
    have he := eliminateC_bound f
    have hs := fullStage_dominates (n+1) f.length
    have hrec := ih (canonical (eliminate f))
    simp only [solveFullC,fullSchedule]
    cases ha : (solveFullC n (canonicalC (eliminateC f).1).1).1 with
    | none =>
      simp only [ha,eliminateC_value,canonicalC_result]
      omega
    | some a =>
      have hq := solveFullC_query n (canonicalC (eliminateC f).1).1 a ha
      have hp := pickPivotC_bound f a (n+1) hq
      have hp' : (pickPivotC f a).2 ≤ f.length*(n+1+21)+10 := by nlinarith
      simp only [ha,eliminateC_value,canonicalC_result]
      omega

theorem fullStage_mono (N n M m : Nat) (hn : n ≤ N) (hm : m ≤ M) : fullStage n m ≤ fullStage N M := by
  unfold fullStage
  exact Nat.mul_le_mul
    (Nat.mul_le_mul (Nat.mul_le_mul_left 1000 (Nat.pow_le_pow_left (by omega : n+1 ≤ N+1) 2))
      (Nat.pow_le_pow_left (by omega : m+1 ≤ M+1) 2))
    (Nat.add_le_add_right (widthBound_mono N n hn) 1)

theorem fullSchedule_bound (n : Nat) (f : Formula n) (hf : f.length ≤ widthBound n) :
    fullSchedule n f ≤ (n+1)*fullStage n (widthBound n) := by
  induction n with
  | zero => simpa [fullSchedule] using fullStage_mono 0 0 (widthBound 0) f.length (by omega) hf
  | succ n ih =>
    have hc := ih (canonical (eliminate f)) (canonical_length _)
    have hm := fullStage_mono (n+1) n (widthBound (n+1)) (widthBound n) (by omega) (widthBound_mono _ _ (by omega))
    have hchild := Nat.le_trans hc (Nat.mul_le_mul_left (n+1) hm)
    have hlocal := fullStage_mono (n+1) (n+1) (widthBound (n+1)) f.length (by omega) hf
    simp only [fullSchedule]
    have he : (n+1+1)*fullStage (n+1) (widthBound (n+1)) =
        fullStage (n+1) (widthBound (n+1))+(n+1)*fullStage (n+1) (widthBound (n+1)) := by ring
    rw [he]
    exact Nat.add_le_add hlocal hchild

theorem solveFullC_polynomial (n : Nat) (f : Formula n) (hf : f.length ≤ widthBound n) :
    (solveFullC n f).2 ≤ (n+1)*fullStage n (widthBound n) :=
  Nat.le_trans (solveFullC_schedule n f) (fullSchedule_bound n f hf)

end TwoSAT
end SmallDiameterColoring
