import Mathlib.Algebra.Order.Floor.Div
import Mathlib.Data.Nat.Sqrt
import Mathlib.Data.Nat.Log
import Mathlib.Tactic

namespace SmallDiameterColoring.C65.Parameters17

def ell (m : Nat) : Nat := Nat.log2 (m+2)+1
def q (C m : Nat) : Nat := C*(Nat.sqrt (m*ell m)+1)
def delta (C m : Nat) : Nat := m ⌈/⌉ q C m
def longThreshold (C m : Nat) : Nat := (m*ell m) ⌈/⌉ q C m
def cutoff (m P Q : Nat) : Nat := (P*Q)/(8*m)
def rate (m P Q : Nat) : ℚ := (cutoff m P Q:ℚ)/P

theorem ell_pos (m : Nat) : 0<ell m := by unfold ell; omega

theorem q_pos {C : Nat} (hC : 0<C) (m : Nat) : 0<q C m := by
  unfold q; positivity

theorem q_ge_C (C m : Nat) : C≤q C m := by unfold q; nlinarith

theorem ceil_cover (a b : Nat) (hb : 0<b) : a≤b*(a ⌈/⌉ b) :=
  (ceilDiv_le_iff_le_mul hb).mp le_rfl

theorem ceil_upper (a b : Nat) : (a ⌈/⌉ b)*b≤a+b := by
  rw [Nat.ceilDiv_eq_add_pred_div]
  exact (Nat.div_mul_le_self _ _).trans (Nat.sub_le _ _)

theorem ceil_mono {a b d : Nat} (hd : 0<d) (hab : a≤b) :
    a ⌈/⌉ d≤b ⌈/⌉ d :=
  (ceilDiv_le_iff_le_mul hd).mpr (hab.trans (ceil_cover b d hd))

theorem delta_le_long {C m : Nat} (hC : 0<C) : delta C m≤longThreshold C m := by
  apply ceil_mono (q_pos hC m)
  have h := ell_pos m
  nlinarith

theorem delta_mul_q (C m : Nat) : delta C m*q C m≤m+q C m :=
  ceil_upper m (q C m)

theorem long_mul_q (C m : Nat) : longThreshold C m*q C m≤m*ell m+q C m :=
  ceil_upper (m*ell m) (q C m)

theorem delta_mul_q_twice {C m : Nat} (small : q C m≤m) :
    delta C m*q C m≤2*m := by have h := delta_mul_q C m; omega

theorem long_mul_q_twice {C m : Nat} (small : q C m≤m) :
    longThreshold C m*q C m≤2*m*ell m := by
  have h := long_mul_q C m
  have hL := ell_pos m
  nlinarith

theorem q_square_lower (C m : Nat) : C*C*(m*ell m)≤q C m*q C m := by
  have lower := (Nat.lt_succ_sqrt' (m*ell m)).le
  have scaled := Nat.mul_le_mul_left (C*C) lower
  simpa only [q,Nat.succ_eq_add_one,pow_two,Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using scaled

theorem cutoff_upper (m P Q : Nat) : 8*m*cutoff m P Q≤P*Q := by
  simpa only [cutoff,Nat.mul_comm] using Nat.div_mul_le_self (P*Q) (8*m)

theorem cutoff_positive {m P Q : Nat} (hm : 0<m) (hP : m<P) (hQ : 16≤Q) :
    0<cutoff m P Q := by
  apply Nat.div_pos
  · nlinarith
  · omega

theorem cutoff_lower {m P Q : Nat} (hm : 0<m) (hP : m<P) (hQ : 16≤Q) :
    P*Q≤16*m*cutoff m P Q := by
  have positive := cutoff_positive hm hP hQ
  have remainder := Nat.mod_lt (P*Q) (by omega : 0<8*m)
  have divmod := Nat.mod_add_div (P*Q) (8*m)
  change P*Q%(8*m)+8*m*cutoff m P Q=P*Q at divmod
  nlinarith

theorem rate_bounds {m P Q : Nat} (hm : 0<m) (hP : m<P) (hQ : 16≤Q) :
    (Q:ℚ)/(16*m)≤rate m P Q ∧ rate m P Q≤(Q:ℚ)/(8*m) := by
  have hp : (0:ℚ)<P := by exact_mod_cast (show 0<P by omega)
  have hmQ : (0:ℚ)<m := by exact_mod_cast hm
  have low : (P:ℚ)*Q≤16*m*cutoff m P Q := by exact_mod_cast cutoff_lower hm hP hQ
  have high : 8*(m:ℚ)*cutoff m P Q≤P*Q := by exact_mod_cast cutoff_upper m P Q
  constructor
  · apply (div_le_div_iff₀ (by positivity : (0:ℚ)<16*m) hp).mpr
    nlinarith
  · apply (div_le_div_iff₀ hp (by positivity : (0:ℚ)<8*m)).mpr
    nlinarith

theorem cutoff_comparable {m P Q : Nat} (hm : 0<m) (hP : m<P) (hP2 : P≤2*m)
    (hQ : 16≤Q) : Q≤16*cutoff m P Q ∧ 4*cutoff m P Q≤Q := by
  have low := cutoff_lower hm hP hQ
  have high := cutoff_upper m P Q
  have ml : m*Q≤P*Q := Nat.mul_le_mul_right Q hP.le
  have pu : P*Q≤2*m*Q := Nat.mul_le_mul_right Q hP2
  constructor
  · have h : m*Q≤m*(16*cutoff m P Q) := by nlinarith
    exact (mul_le_mul_left hm).mp h
  · have h : (2*m)*(4*cutoff m P Q)≤(2*m)*Q := by nlinarith
    exact (mul_le_mul_left (by omega : 0<2*m)).mp h

theorem cutoff_le_modulus {m P Q : Nat} (hm : 0<m) (small : Q≤8*m) :
    cutoff m P Q≤P := by
  have upper := cutoff_upper m P Q
  have rhs : P*Q≤(8*m)*P := by nlinarith
  exact (mul_le_mul_left (by omega : 0<8*m)).mp (upper.trans rhs)

theorem rate_delta_bound {C m P : Nat} (hm : 0<m) (hC : 0<C) (hP : 0<P)
    (small : q C m≤m) : rate m P (q C m)*(delta C m:ℚ)≤1/4 := by
  have upper := cutoff_upper m P (q C m)
  have bound := delta_mul_q_twice small
  have step := (Nat.mul_le_mul_right (delta C m) upper).trans
    (by simpa only [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using Nat.mul_le_mul_left P bound)
  have scaled : (2*m)*(4*cutoff m P (q C m)*delta C m)≤(2*m)*P := by nlinarith
  have cancelled := (mul_le_mul_left (by omega : 0<2*m)).mp scaled
  have rational : 4*(cutoff m P (q C m):ℚ)*delta C m≤P := by exact_mod_cast cancelled
  have hp : (0:ℚ)<P := by exact_mod_cast hP
  unfold rate
  have rewrite : (cutoff m P (q C m):ℚ)/P*delta C m=
      ((cutoff m P (q C m):ℚ)*delta C m)/P := by ring
  rw [rewrite]
  apply (div_le_div_iff₀ hp (by norm_num : (0:ℚ)<4)).mpr
  nlinarith

theorem q_square_lower_without_log (C m : Nat) : C*C*m≤q C m*q C m := by
  have lower := q_square_lower C m
  have logpos := ell_pos m
  have pay : C*C*m≤C*C*(m*ell m) := by
    simpa only [Nat.mul_assoc,Nat.mul_one] using Nat.mul_le_mul_left (C*C*m) logpos
  exact pay.trans lower

theorem constant_square_le_m {C m : Nat} (hm : 0<m) (small : q C m≤m) : C*C≤m := by
  have lower := q_square_lower_without_log C m
  have upper := Nat.mul_self_le_mul_self small
  have cancel : m*(C*C)≤m*m := by nlinarith
  exact (mul_le_mul_left hm).mp cancel

theorem delta_square_scaled {C m : Nat} (hC : 0<C) (small : q C m≤m) :
    C*C*(delta C m*delta C m)≤4*m := by
  have low := q_square_lower_without_log C m
  have upper := delta_mul_q_twice small
  have product : (delta C m*delta C m)*(q C m*q C m)≤4*m*m := by
    convert Nat.mul_self_le_mul_self upper using 1 <;> ring
  have scaled := Nat.mul_le_mul_left (C*C) product
  have paid : C*C*(4*m*m)≤4*m*(q C m*q C m) := by
    convert Nat.mul_le_mul_left (4*m) low using 1 <;> ring
  have cancel : (q C m*q C m)*(C*C*(delta C m*delta C m))≤(q C m*q C m)*(4*m) := by
    calc
      _=C*C*((delta C m*delta C m)*(q C m*q C m)) := by ring
      _≤C*C*(4*m*m) := scaled
      _≤4*m*(q C m*q C m) := paid
      _=_ := by ring
  exact (mul_le_mul_left (mul_pos (q_pos hC m) (q_pos hC m))).mp cancel

theorem delta_long_scaled {C m : Nat} (hC : 0<C) (small : q C m≤m) :
    C*C*(delta C m*longThreshold C m)≤4*m := by
  have low := q_square_lower C m
  have upperD := delta_mul_q_twice small
  have upperE := long_mul_q_twice small
  have product : (delta C m*longThreshold C m)*(q C m*q C m)≤4*m*m*ell m := by
    convert Nat.mul_le_mul upperD upperE using 1 <;> ring
  have scaled := Nat.mul_le_mul_left (C*C) product
  have paid : C*C*(4*m*m*ell m)≤4*m*(q C m*q C m) := by
    convert Nat.mul_le_mul_left (4*m) low using 1 <;> ring
  have cancel : (q C m*q C m)*(C*C*(delta C m*longThreshold C m))≤(q C m*q C m)*(4*m) := by
    calc
      _=C*C*((delta C m*longThreshold C m)*(q C m*q C m)) := by ring
      _≤C*C*(4*m*m*ell m) := scaled
      _≤4*m*(q C m*q C m) := paid
      _=_ := by ring
  exact (mul_le_mul_left (mul_pos (q_pos hC m) (q_pos hC m))).mp cancel

theorem long_scaled {C m : Nat} (hC : 0<C) (small : q C m≤m) :
    C*C*longThreshold C m≤2*q C m := by
  have low := q_square_lower C m
  have upper := long_mul_q_twice small
  have scaled := Nat.mul_le_mul_left (C*C) upper
  have paid : C*C*(2*m*ell m)≤2*(q C m*q C m) := by
    convert Nat.mul_le_mul_left 2 low using 1 <;> ring
  have cancel : q C m*(C*C*longThreshold C m)≤q C m*(2*q C m) := by
    calc
      _=C*C*(longThreshold C m*q C m) := by ring
      _≤C*C*(2*m*ell m) := scaled
      _≤2*(q C m*q C m) := paid
      _=_ := by ring
  exact (mul_le_mul_left (q_pos hC m)).mp cancel

theorem quiet_six_budget {C m : Nat} (hC : 32≤C) (hm : 0<m) (small : q C m≤m) :
    8*(1+delta C m*delta C m+6*longThreshold C m+delta C m*(6*longThreshold C m))≤m := by
  have hCpos : 0<C := by omega
  have hd := delta_square_scaled hCpos small
  have hp := delta_long_scaled hCpos small
  have he := long_scaled hCpos small
  have hc := constant_square_le_m hm small
  let F := 1+delta C m*delta C m+6*longThreshold C m+delta C m*(6*longThreshold C m)
  have expand : C*C*F=C*C+C*C*(delta C m*delta C m)+
      6*(C*C*longThreshold C m)+6*(C*C*(delta C m*longThreshold C m)) := by dsimp [F]; ring
  have bound : C*C*F≤41*m := by rw [expand]; nlinarith
  have square : 328≤C*C := by nlinarith
  have scaled := Nat.mul_le_mul_left 8 bound
  have pay := Nat.mul_le_mul_right m square
  have cancel : (C*C)*(8*F)≤(C*C)*m := by nlinarith
  have answer := (mul_le_mul_left (mul_pos hCpos hCpos)).mp cancel
  exact answer

theorem simultaneous_parameters {C m P : Nat} (hC : 32≤C)
    (large : q C m<m/10) (hP : m<P) (hP2 : P≤2*m) :
    0<ell m ∧ 16≤q C m ∧ delta C m≤longThreshold C m ∧
    0<cutoff m P (q C m) ∧ cutoff m P (q C m)≤P ∧
    (q C m:ℚ)/(16*m)≤rate m P (q C m) ∧
    rate m P (q C m)≤(q C m:ℚ)/(8*m) ∧
    rate m P (q C m)*(delta C m:ℚ)≤1/4 ∧
    q C m≤16*cutoff m P (q C m) ∧ 4*cutoff m P (q C m)≤q C m ∧
    8*(1+delta C m*delta C m+6*longThreshold C m+delta C m*(6*longThreshold C m))≤m := by
  have Cpos : 0<C := by omega
  have Qpos := q_pos Cpos m
  have Qlarge : 16≤q C m := (by omega : 16≤C).trans (q_ge_C C m)
  have small : q C m≤m := large.le.trans (Nat.div_le_self m 10)
  have mpos : 0<m := by omega
  have bounds := rate_bounds mpos hP Qlarge
  have comparable := cutoff_comparable mpos hP hP2 Qlarge
  exact ⟨ell_pos m,Qlarge,delta_le_long Cpos,cutoff_positive mpos hP Qlarge,
    cutoff_le_modulus mpos (by omega),bounds.1,bounds.2,
    rate_delta_bound mpos Cpos (by omega) small,comparable.1,comparable.2,
    quiet_six_budget hC mpos small⟩

end SmallDiameterColoring.C65.Parameters17
