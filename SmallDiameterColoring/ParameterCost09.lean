import SmallDiameterColoring.CompositionalCosts
import SmallDiameterColoring.CertifiedPrimes

namespace SmallDiameterColoring
namespace D2

-- These counters count word/list operations of the uninstrumented algorithm.
-- Adding the mathematical observer counters is not charged as an algorithm step.
-- rangeC pays append explicitly; the deliberately simple generator is quadratic.
def rangeC : Nat → Costed.Run (List Nat)
  | 0 => ([],1)
  | n+1 => let xs := rangeC n; let ys := Exec.appendC xs.1 [n]; (ys.1,xs.2+ys.2+2)

theorem rangeC_value (n : Nat) : (rangeC n).1=List.range n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [rangeC,(Exec.appendC_spec _ _).1,ih,List.range_succ]

theorem rangeC_bound (n : Nat) : (rangeC n).2 ≤ 4*(n+1)^2 := by
  induction n with
  | zero => simp [rangeC]
  | succ n ih =>
    simp only [rangeC,(Exec.appendC_spec _ _).2,rangeC_value,List.length_range]
    nlinarith

def cubeScanC (target : Nat) : List Nat → Costed.Run (Option Nat)
  | [] => (none,1)
  | k::ks => if target ≤ k^3 then (some k,8)
    else let rest := cubeScanC target ks; (rest.1,rest.2+8)

theorem cubeScanC_value (target : Nat) (xs : List Nat) :
    (cubeScanC target xs).1=xs.find? (fun k => decide (target≤k^3)) := by
  induction xs with
  | nil => rfl
  | cons k ks ih => by_cases h : target≤k^3 <;> simp [cubeScanC,List.find?_cons,h,ih]

theorem cubeScanC_bound (target : Nat) (xs : List Nat) :
    (cubeScanC target xs).2 ≤ 8*xs.length+1 := by
  induction xs with
  | nil => simp [cubeScanC]
  | cons k ks ih => by_cases h : target≤k^3 <;> simp only [cubeScanC,h,ite_true,ite_false,List.length_cons] <;> omega

def cubeCeilC (target : Nat) : Costed.Run Nat :=
  let xs := rangeC (target+1)
  let found := cubeScanC target xs.1
  (found.1.getD target,xs.2+found.2+2)

theorem cubeCeilC_value (target : Nat) : (cubeCeilC target).1=cubeCeil target := by
  simp only [cubeCeilC,cubeScanC_value,rangeC_value,cubeCeil]

theorem cubeCeilC_bound (target : Nat) : (cubeCeilC target).2 ≤ 20*(target+2)^2 := by
  have hr := rangeC_bound (target+1)
  have hs := cubeScanC_bound target (rangeC (target+1)).1
  rw [rangeC_value,List.length_range] at hs
  simp only [cubeCeilC,rangeC_value]
  nlinarith

def log2C (n : Nat) : Costed.Run Nat :=
  if h : n≥2 then let rest := log2C (n/2); (rest.1+1,rest.2+4) else (0,2)
termination_by n
decreasing_by exact Nat.log2_terminates _ h

theorem log2C_value (n : Nat) : (log2C n).1=Nat.log2 n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rw [log2C,Nat.log2]
    split
    · rename_i hn
      exact congrArg (·+1) (ih _ (Nat.log2_terminates _ hn))
    · rfl

theorem log2C_bound (n : Nat) : (log2C n).2 ≤ 4*(n+1) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rw [log2C]
    split
    · rename_i hn
      have hd := Nat.log2_terminates n hn
      have hh := ih _ hd
      dsimp only
      omega
    · dsimp only; omega

def ellC (initial : Nat) : Costed.Run Nat :=
  let l := log2C (initial+1); (l.1+1,l.2+2)

theorem ellC_value (initial : Nat) : (ellC initial).1=ell initial := by
  simp only [ellC,log2C_value,ell]

theorem ellC_bound (initial : Nat) : (ellC initial).2 ≤ 4*(initial+2)+2 := by
  have hh := log2C_bound (initial+1)
  simpa only [ellC] using Nat.add_le_add_right hh 2

def RC (measure : Nat) := cubeCeilC measure
def DC (measure : Nat) : Costed.Run Nat :=
  let d := cubeCeilC (measure^2); (d.1,d.2+2)
def EC (initial measure : Nat) : Costed.Run Nat :=
  let l := ellC initial
  let e := cubeCeilC (l.1^3*measure^2)
  (e.1,l.2+e.2+6)
def smallCutoffC (initial absolute : Nat) : Costed.Run Nat :=
  let l := ellC initial; (max absolute (l.1^20),l.2+42)

theorem RC_value (measure : Nat) : (RC measure).1=R measure := cubeCeilC_value measure
theorem DC_value (measure : Nat) : (DC measure).1=D measure := by simp only [DC,cubeCeilC_value,D]
theorem EC_value (initial measure : Nat) : (EC initial measure).1=E initial measure := by
  simp only [EC,ellC_value,cubeCeilC_value,E]
theorem smallCutoffC_value (initial absolute : Nat) : (smallCutoffC initial absolute).1=smallCutoff initial absolute := by
  simp only [smallCutoffC,ellC_value,smallCutoff]
theorem RC_bound (measure : Nat) : (RC measure).2 ≤ 20*(measure+2)^2 := cubeCeilC_bound measure
theorem DC_bound (measure : Nat) : (DC measure).2 ≤ 20*(measure^2+2)^2+2 := by
  exact Nat.add_le_add_right (cubeCeilC_bound _) 2
theorem EC_bound (initial measure : Nat) :
    (EC initial measure).2 ≤ 4*(initial+2)+20*((ell initial)^3*measure^2+2)^2+8 := by
  have hl := ellC_bound initial
  have he := cubeCeilC_bound ((ellC initial).1^3*measure^2)
  rw [ellC_value] at he
  simp only [EC,ellC_value]
  omega
theorem smallCutoffC_bound (initial absolute : Nat) :
    (smallCutoffC initial absolute).2 ≤ 4*(initial+2)+44 := by
  exact Nat.add_le_add_right (ellC_bound initial) 42

theorem ell_le_initial09 (initial : Nat) : ell initial ≤ initial+2 := by
  have hh := Nat.log2_le_self (initial+1)
  unfold ell
  omega

end D2
namespace Sampling

def certifiedModuliC (measure : Nat) : Costed.Run Nat :=
  let m := max measure 1
  let xs := D2.rangeC (2*m+1)
  let found := findPrimeC m xs.1
  (found.1.getD 2-1,xs.2+found.2+4)

theorem certifiedModuliC_value (measure : Nat) : (certifiedModuliC measure).1=certifiedModuli measure := by
  simp only [certifiedModuliC,D2.rangeC_value,certifiedModuli,primeSearch]

theorem certifiedModuliC_bound (measure : Nat) : (certifiedModuliC measure).2 ≤ 100*(measure+2)^2 := by
  have hr := D2.rangeC_bound (2*max measure 1+1)
  have hf := findPrimeC_bound (max measure 1) (2*max measure 1) (List.range (2*max measure 1+1))
    (by intro p hp; have hh := List.mem_range.mp hp; omega)
  rw [List.length_range] at hf
  have hm : max measure 1 ≤ measure+1 := by omega
  have hr' : (D2.rangeC (2*max measure 1+1)).2 ≤ 4*(2*(measure+1)+2)^2 :=
    hr.trans (Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left (by omega : 2*max measure 1+1+1 ≤ 2*(measure+1)+2) 2))
  have hf' : (findPrimeC (max measure 1) (List.range (2*max measure 1+1))).2 ≤
      (2*(measure+1)+1)*(6*(2*(measure+1))+6)+1 := hf.trans (by gcongr)
  simp only [certifiedModuliC,D2.rangeC_value]
  nlinarith

def parameterBudget09 (n : Nat) : Nat :=
  12*(n+2)+120*(n+2)^2+20*(n^2+2)^2+20*((n+2)^3*n^2+2)^2+60

theorem parameters_uniform09 (n initial measure absolute : Nat) (hi : initial≤n) (hm : measure≤n) :
    (D2.ellC initial).2+(D2.RC measure).2+(D2.DC measure).2+
      (D2.EC initial measure).2+(D2.smallCutoffC initial absolute).2+
      (certifiedModuliC measure).2 ≤ parameterBudget09 n := by
  have hl := D2.ellC_bound initial
  have hr := D2.RC_bound measure
  have hd := D2.DC_bound measure
  have he := D2.EC_bound initial measure
  have hs := D2.smallCutoffC_bound initial absolute
  have hp := certifiedModuliC_bound measure
  have hell : D2.ell initial ≤ n+2 := Nat.le_trans (D2.ell_le_initial09 initial) (by omega)
  have hr' : 20*(measure+2)^2 ≤ 20*(n+2)^2 := by gcongr
  have hd' : 20*(measure^2+2)^2 ≤ 20*(n^2+2)^2 := by gcongr
  have he' : 20*((D2.ell initial)^3*measure^2+2)^2 ≤ 20*((n+2)^3*n^2+2)^2 := by gcongr
  have hp' : 100*(measure+2)^2 ≤ 100*(n+2)^2 := by gcongr
  unfold parameterBudget09
  omega

theorem parameter_values_bound09 (n initial measure absolute : Nat) (hi : initial≤n) (hm : measure≤n) :
    (D2.ellC initial).1≤n+2 ∧ (D2.RC measure).1≤n ∧ (D2.DC measure).1≤n^2 ∧
    (D2.EC initial measure).1≤(n+2)^3*n^2 ∧
    (D2.smallCutoffC initial absolute).1≤absolute+(n+2)^20 ∧
    1+(certifiedModuliC measure).1≤2*(n+1) := by
  have hell : D2.ell initial≤n+2 := (D2.ell_le_initial09 initial).trans (by omega)
  have hR := (D2.cubeCeil_spec measure).2.1
  have hD := (D2.cubeCeil_spec (measure^2)).2.1
  have hE := (D2.cubeCeil_spec ((D2.ell initial)^3*measure^2)).2.1
  have hE' : (D2.ell initial)^3*measure^2≤(n+2)^3*n^2 := by gcongr
  have hcut : max absolute ((D2.ell initial)^20)≤absolute+(n+2)^20 := by
    have hp : (D2.ell initial)^20≤(n+2)^20 := Nat.pow_le_pow_left hell _
    omega
  have hprime := primeSearch_spec (max measure 1) (by omega)
  have hprime2 := hprime.1.two_le
  have hpbound : 1+certifiedModuli measure≤2*(n+1) := by
    unfold certifiedModuli
    omega
  simp only [D2.ellC_value,D2.RC_value,D2.DC_value,D2.EC_value,D2.smallCutoffC_value,certifiedModuliC_value]
  exact ⟨hell,Nat.le_trans hR hm,Nat.le_trans hD (Nat.pow_le_pow_left hm _),hE.trans hE',hcut,hpbound⟩

end Sampling
end SmallDiameterColoring
