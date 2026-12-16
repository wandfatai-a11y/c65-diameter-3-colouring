import SmallDiameterColoring.C65ParametersReal17
import SmallDiameterColoring.C65Prime17

namespace SmallDiameterColoring.D3C65.Parameters18
open Sampling
 

def constantC18 : Nat := 32
def ell18 (m : Nat) : Nat := SmallDiameterColoring.C65.Parameters17.ell m
def q18 (m : Nat) : Nat := SmallDiameterColoring.C65.Parameters17.q constantC18 m
def delta18 (m : Nat) : Nat := SmallDiameterColoring.C65.Parameters17.delta constantC18 m
def longThreshold18 (m : Nat) : Nat := SmallDiameterColoring.C65.Parameters17.longThreshold constantC18 m
def primeValue18 (m : Nat) : Nat := (strictPrimeC17 m).1.getD 0
def cutoff18 (m : Nat) : Nat := SmallDiameterColoring.C65.Parameters17.cutoff m (primeValue18 m) (q18 m)
def sampleRate18 (m : Nat) : ℚ := (cutoff18 m:ℚ)/primeValue18 m
def phaseFraction18 : ℚ := 1/8192
def longFraction18 : ℚ := 1/6144
def largeCheck18 (m : Nat) : Bool := decide (q18 m<m/10)

theorem primeValue18_spec (m : Nat) (hm : 0<m) :
    (strictPrimeC17 m).1=some (primeValue18 m) ∧ PrimeModulus (primeValue18 m) ∧
      m<primeValue18 m ∧ primeValue18 m≤2*m := by
  obtain ⟨p,he,hp,hlo,hhi⟩ := strictPrimeC17_modulus m hm
  simpa only [primeValue18,he,Option.getD_some] using And.intro he ⟨hp,hlo,hhi⟩

theorem largeCheck18_correct (m : Nat) : largeCheck18 m=true ↔ q18 m<m/10 := by
  simp only [largeCheck18,decide_eq_true_eq]

structure Quantitative18 (m : Nat) : Prop where
  positive : 0<m
  modulus : PrimeModulus (primeValue18 m)
  primeLower : m<primeValue18 m
  primeUpper : primeValue18 m≤2*m
  qLower : 16≤q18 m
  thresholds : delta18 m≤longThreshold18 m
  cutoffPositive : 0<cutoff18 m
  cutoffSmall : 4*cutoff18 m≤q18 m
  cutoffBound : cutoff18 m≤primeValue18 m
  sampleLower : (q18 m:ℚ)/(16*m)≤sampleRate18 m
  sampleUpper : sampleRate18 m≤(q18 m:ℚ)/(8*m)
  margin : (q18 m:ℚ)≤16*(m:ℚ)*sampleRate18 m
  sparseQuarter : 4*cutoff18 m*delta18 m≤primeValue18 m
  loadScale : (6*longThreshold18 m:Nat)≤(m:ℚ)*sampleRate18 m
  ordinaryBudget : 4*(1+delta18 m*delta18 m+longThreshold18 m+delta18 m*longThreshold18 m)≤m
  sixBudget : 4*(1+delta18 m*delta18 m+6*longThreshold18 m+delta18 m*(6*longThreshold18 m))≤m

theorem quantitative18 (m : Nat) (large : largeCheck18 m=true) : Quantitative18 m := by
  have hlarge := (largeCheck18_correct m).mp large
  have qpos : 0<q18 m := SmallDiameterColoring.C65.Parameters17.q_pos (by decide : 0<constantC18) m
  have small : q18 m≤m := hlarge.le.trans (Nat.div_le_self m 10)
  have hm : 0<m := by omega
  obtain ⟨backend,modulus,lower,upper⟩ := primeValue18_spec m hm
  obtain ⟨hell,hq,hde,hj,hjp,hlow,hhigh,hquarter,hqj,hjq,hbudget⟩ :=
    SmallDiameterColoring.C65.Parameters17.simultaneous_parameters (C := constantC18) (m := m) (P := primeValue18 m)
      (by decide) hlarge lower upper
  change 16≤q18 m at hq
  change delta18 m≤longThreshold18 m at hde
  change 0<cutoff18 m at hj
  change cutoff18 m≤primeValue18 m at hjp
  change (q18 m:ℚ)/(16*m)≤sampleRate18 m at hlow
  change sampleRate18 m≤(q18 m:ℚ)/(8*m) at hhigh
  change sampleRate18 m*(delta18 m:ℚ)≤1/4 at hquarter
  change 8*(1+delta18 m*delta18 m+6*longThreshold18 m+delta18 m*(6*longThreshold18 m))≤m at hbudget
  have mpos : (0:ℚ)<m := by exact_mod_cast hm
  have ppos : (0:ℚ)<primeValue18 m := by exact_mod_cast (show 0<primeValue18 m by omega)
  have margin : (q18 m:ℚ)≤16*(m:ℚ)*sampleRate18 m := by
    have b := (div_le_iff₀ (by positivity : (0:ℚ)<16*m)).mp hlow
    nlinarith
  have sparseNat : 4*cutoff18 m*delta18 m≤primeValue18 m := by
    have rearrange : sampleRate18 m*(delta18 m:ℚ)=
        ((cutoff18 m:ℚ)*delta18 m)/primeValue18 m := by unfold sampleRate18; ring
    rw [rearrange] at hquarter
    have b := (div_le_iff₀ ppos).mp hquarter
    have c : (4:ℚ)*cutoff18 m*delta18 m≤primeValue18 m := by nlinarith
    exact_mod_cast c
  have Ebound : 1024*(longThreshold18 m:ℚ)≤2*(q18 m:ℚ) := by
    have h := SmallDiameterColoring.C65.Parameters17.long_scaled (C := constantC18) (m := m) (by decide) small
    norm_num only [constantC18] at h
    exact_mod_cast h
  have load : (6*longThreshold18 m:Nat)≤(m:ℚ)*sampleRate18 m := by
    have nn : (0:ℚ)≤longThreshold18 m := Nat.cast_nonneg _
    push_cast
    nlinarith
  have ordBudget : 4*(1+delta18 m*delta18 m+longThreshold18 m+delta18 m*longThreshold18 m)≤m := by
    nlinarith
  have sixBudget : 4*(1+delta18 m*delta18 m+6*longThreshold18 m+delta18 m*(6*longThreshold18 m))≤m := by
    omega
  exact ⟨hm,modulus,lower,upper,hq,hde,hj,hjq,hjp,hlow,hhigh,margin,sparseNat,load,ordBudget,sixBudget⟩

theorem absolute_base18 : ∃M : Nat,∀m : Nat,M≤m → largeCheck18 m=true := by
  obtain ⟨M,hM⟩ := SmallDiameterColoring.C65.Parameters17.exists_absolute_base (C := constantC18) (by decide)
  exact ⟨M,fun m hm => (largeCheck18_correct m).mpr (hM m hm)⟩

theorem q18_real_bounds {m : Nat} (hm : 0<m) :
    32*Analysis.psi (m:ℝ)≤(q18 m:ℝ) ∧ (q18 m:ℝ)≤128*Analysis.psi (m:ℝ) := by
  simpa only [q18,constantC18,Nat.cast_ofNat,show (4:ℝ)*32=128 by norm_num] using
    SmallDiameterColoring.C65.Parameters17.q_real_bounds (C := constantC18) hm

end SmallDiameterColoring.D3C65.Parameters18
