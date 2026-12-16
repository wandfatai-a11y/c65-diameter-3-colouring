import SmallDiameterColoring.TwoSATSolver
import SmallDiameterColoring.Cost

namespace SmallDiameterColoring
namespace TwoSAT

-- Primitive model: fixed-width clause equality, list cells and Boolean control.
-- This module refines normalization only; it does not claim full solver cost.
def atomUniverseC (n : Nat) : List (Atom n) × Nat :=
  let vs := Exec.ofFnC (fun v : Fin n => v)
  let ts := Exec.flatC (fun v => ([Atom.literal v false,Atom.literal v true],3)) vs.1
  let r := Exec.appendC [Atom.constant false,Atom.constant true] ts.1
  (r.1,vs.2+ts.2+r.2+1)

theorem atomUniverseC_result (n : Nat) : (atomUniverseC n).1 = atomUniverse n := by
  simp only [atomUniverseC,(Exec.ofFnC_spec _).1,Exec.flatC_result,(Exec.appendC_spec _ _).1]
  rfl

theorem atomUniverseC_bound (n : Nat) : (atomUniverseC n).2 ≤ 10*(n+1) := by
  have ht := Exec.flatC_bound
    (fun v : Fin n => ([Atom.literal v false,Atom.literal v true],3))
    (Exec.ofFnC (fun v : Fin n => v)).1 3 2 (by intro v hv; simp)
  simp only [(Exec.ofFnC_spec _).1,List.length_ofFn] at ht
  simp only [atomUniverseC,(Exec.ofFnC_spec _).2,(Exec.appendC_spec _ _).2,List.length_cons,List.length_nil]
  simp only [(Exec.ofFnC_spec _).1]
  omega

def clauseUniverseC (n : Nat) : Formula n × Nat :=
  let ts := atomUniverseC n
  let r := Exec.flatC (fun p => Exec.mapC (fun q => (p,q)) ts.1) ts.1
  (r.1,ts.2+r.2+1)

theorem clauseUniverseC_result (n : Nat) : (clauseUniverseC n).1 = clauseUniverse n := by
  simp only [clauseUniverseC,atomUniverseC_result,Exec.flatC_result,(Exec.mapC_spec _ _).1]
  rfl

theorem clauseUniverseC_bound (n : Nat) : (clauseUniverseC n).2 ≤ 50*(n+1)*(n+1) := by
  have ha := atomUniverseC_bound n
  have hr := Exec.flatC_bound
    (fun p => Exec.mapC (fun q => (p,q)) (atomUniverseC n).1)
    (atomUniverseC n).1 (2+2*n+1) (2+2*n) (by
      intro p hp
      simp [(Exec.mapC_spec _ _).1,(Exec.mapC_spec _ _).2,atomUniverseC_result,atomUniverse_length])
  rw [atomUniverseC_result,atomUniverse_length] at hr
  simp only [clauseUniverseC]
  simp only [atomUniverseC_result]
  simp only [Nat.mul_add,Nat.add_mul,Nat.mul_assoc] at hr ⊢
  simp only [Nat.mul_comm,Nat.mul_left_comm,Nat.mul_assoc,Nat.reduceMul,Nat.one_mul,Nat.mul_one] at hr ⊢
  simp only [← Nat.mul_assoc] at hr ⊢
  omega

def filterMemC {n : Nat} (f : Formula n) : Formula n → Formula n × Nat
  | [] => ([],1)
  | cl::cs =>
    let h := Exec.memC cl f
    let r := filterMemC f cs
    (if h.1 then cl::r.1 else r.1,h.2+r.2+2)

theorem filterMemC_result {n : Nat} (f pool : Formula n) :
    (filterMemC f pool).1 = pool.filter (fun cl => decide (cl ∈ f)) := by
  induction pool with
  | nil => rfl
  | cons cl cs ih => simp [filterMemC,Exec.memC_result,ih,List.filter_cons]

theorem filterMemC_bound {n : Nat} (f pool : Formula n) :
    (filterMemC f pool).2 ≤ pool.length*(f.length+3)+1 := by
  induction pool with
  | nil => simp [filterMemC]
  | cons cl cs ih =>
    have hc := Exec.memC_bound cl f
    simp only [filterMemC,List.length_cons,Nat.add_mul,Nat.one_mul]
    omega

def canonicalC {n : Nat} (f : Formula n) : Formula n × Nat :=
  let pool := clauseUniverseC n
  let r := filterMemC f pool.1
  (r.1,pool.2+r.2+1)

theorem canonicalC_result {n : Nat} (f : Formula n) : (canonicalC f).1 = canonical f := by
  simp only [canonicalC,filterMemC_result,clauseUniverseC_result]
  rfl

theorem canonicalC_sat {n : Nat} (f : Formula n) (a : Assignment n) :
    Satisfies a (canonicalC f).1 ↔ Satisfies a f := by
  rw [canonicalC_result]
  exact canonical_sat f a

theorem canonicalC_bound {n : Nat} (f : Formula n) :
    (canonicalC f).2 ≤ 50*(n+1)*(n+1)+(2+2*n)*(2+2*n)*(f.length+3)+2 := by
  have hg := clauseUniverseC_bound n
  have hf := filterMemC_bound f (clauseUniverseC n).1
  rw [clauseUniverseC_result,clauseUniverse_length] at hf
  simp only [canonicalC]
  simp only [clauseUniverseC_result]
  omega

end TwoSAT
end SmallDiameterColoring
