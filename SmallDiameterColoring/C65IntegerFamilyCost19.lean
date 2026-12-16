import SmallDiameterColoring.C65IntegerFamily19

namespace SmallDiameterColoring.D3C65.SamplingCost19
open Exec D3 SIM14 Sampling IntegerWeights18
open SmallDiameterColoring.C65.Geometry17
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

def cutoffBits19 (n p j : Nat) : Nat := n*(n+1)+5*(n+p+j+65)
def massBits19 (n : Nat) : Nat := (n+2)*(n+1)

theorem scalar_power_fee19 (op : BinOp) (a b B : Nat)
    (ha : a≤2^B) (hb : b≤2^B) (hc : evalOp op a b≤2^B) :
    (natOp19 op a b).2≤3+bitTariff19 (B+1) :=
  Nat.add_le_add_left (scalar_size_bound19 op a b _ (size_power_bound19 ha)
    (size_power_bound19 hb) (size_power_bound19 hc)) 3

theorem comparison_power_fee19 (a b B : Nat) (ha : a≤2^B) (hb : b≤2^B) :
    (le19 a b).2≤4+bitTariff19 (B+1) := by
  have small : evalOp .le a b≤2^B := by
    have one : 1≤2^B := Nat.one_le_pow _ _ (by decide)
    simp only [evalOp]
    split <;> omega
  have fee:=scalar_power_fee19 .le a b B ha hb small
  dsimp only [le19,natOp19] at fee ⊢
  omega

theorem cutoff_cap_binary19 (n p j : Nat) :
    (n+p+j+65)^3*denominator18 n≤2^(cutoffBits19 n p j) := by
  let V:=n+p+j+65
  have base : V≤2^V := Nat.lt_two_pow_self.le
  have power : V^3≤2^(3*V) := by simpa only [←Nat.pow_mul,Nat.mul_comm] using Nat.pow_le_pow_left base 3
  have total:=Nat.mul_le_mul power (denominator_binary18 n)
  rw [←Nat.pow_add] at total
  have bigger : 3*V+n*(n+1)≤cutoffBits19 n p j := by unfold cutoffBits19; dsimp [V]; omega
  exact total.trans (Nat.pow_le_pow_right (by decide) bigger)

theorem threshold_bound19 {n : Nat} (m p j : Nat) (hm : m≤n) :
    (threshold19 m j (denominator18 n)).2≤3*bitTariff19 (cutoffBits19 n p j+1)+12 := by
  let V:=n+p+j+65
  let D:=denominator18 n
  let cap:=V^3*D
  have vpos : 0<V := by dsimp [V]; omega
  have dp : 0<D := denominator_pos18 n
  have padded : V^3≤cap := Nat.le_mul_of_pos_right _ dp
  have vcap : V≤cap := (Nat.le_self_pow (by decide : (3:Nat)≠0) V).trans padded
  have dcap : D≤cap := Nat.le_mul_of_pos_left _ (by positivity : 0<V^3)
  have c64 : 64≤V := by dsimp [V]; omega
  have cm : m≤V := hm.trans (by dsimp [V]; omega)
  have cj : j≤V := by dsimp [V]; omega
  have first : 64*m≤V^2 := by simpa only [pow_two] using Nat.mul_le_mul c64 cm
  have second : 64*m*j≤V^3 := by
    have h:=Nat.mul_le_mul first cj
    simpa only [pow_succ,pow_two] using h
  have firstCap : 64*m≤cap := first.trans ((Nat.pow_le_pow_right vpos (by decide : 2≤3)).trans padded)
  have secondCap : 64*m*j≤cap := second.trans padded
  have thirdCap : 64*m*j*D≤cap := Nat.mul_le_mul_right D second
  have bound : cap≤2^(cutoffBits19 n p j) := cutoff_cap_binary19 n p j
  have a:=scalar_power_fee19 .mul 64 m _ ((c64.trans vcap).trans bound) ((cm.trans vcap).trans bound) (firstCap.trans bound)
  have b:=scalar_power_fee19 .mul (64*m) j _ (firstCap.trans bound) ((cj.trans vcap).trans bound) (secondCap.trans bound)
  have c:=scalar_power_fee19 .mul (64*m*j) D _ (secondCap.trans bound) (dcap.trans bound) (thirdCap.trans bound)
  dsimp only [threshold19,mul19,natOp19,evalOp]
  dsimp only [D,natOp19] at a b c
  omega

theorem endpoint_result_bound19 {n : Nat} (u : Fin n) (rows : List (Route n × Nat)) (B : Nat)
    (bits : (rows.map Prod.snd).sum≤2^B) : (endpointRows19 u rows).1≤2^B := by
  rw [endpoint_rows_value19]
  exact (filtered_mass_le19 _ _).trans bits

theorem cutoff_products_binary19 {n p : Nat} (G : EGraph n) (s : State n) (hp : 0<p) (j : Nat)
    (seed : Seed p) (u : Fin n) :
    (endpointRows19 u (markedRows19 G s hp j seed).1).1*p≤2^(cutoffBits19 n p j) := by
  have endpoint:=endpoint_result_bound19 u _ _ (marked_rows_size19 G s hp j seed).2
  have prime : p≤2^(n+p+j+65) := (by omega : p≤n+p+j+65).trans Nat.lt_two_pow_self.le
  have product:=Nat.mul_le_mul endpoint prime
  rw [←Nat.pow_add] at product
  exact product.trans (Nat.pow_le_pow_right (by decide) (by unfold cutoffBits19; ring_nf; omega))

theorem threshold_result_binary19 {n : Nat} (m p j : Nat) (hm : m≤n) :
    64*m*j*denominator18 n≤2^(cutoffBits19 n p j) := by
  let V:=n+p+j+65
  have a : 64≤V := by dsimp [V]; omega
  have b : m≤V := by dsimp [V]; omega
  have c : j≤V := by dsimp [V]; omega
  have pair : 64*m≤V*V := Nat.mul_le_mul a b
  have triple : 64*m*j≤V*V*V := Nat.mul_le_mul pair c
  have first : 64*m*j≤V^3 := by
    calc
      64*m*j≤V*V*V := triple
      _=V^3 := by ring
  exact (Nat.mul_le_mul_right (denominator18 n) first).trans (cutoff_cap_binary19 n p j)

def cutoffRowBudget19 (n p j : Nat) : Nat := 2*endpointBudget19 n (n*n) (massBits19 n)+
  4*bitTariff19 (cutoffBits19 n p j+1)+17

theorem cutoff_row_bound19 {n p : Nat} (G : EGraph n) (s : State n) (hp : 0<p) (j : Nat)
    (seed : Seed p) (row : Route n × Nat) :
    (cutoffRow19 p (64*mu s*j*denominator18 n) (markedRows19 G s hp j seed).1 row).2≤cutoffRowBudget19 n p j := by
  let rows:=(markedRows19 G s hp j seed).1
  let B:=cutoffBits19 n p j
  have size:=marked_rows_size19 G s hp j seed
  have left:=endpoint_rows_bound19 row.1.v rows (massBits19 n) size.2
  have right:=endpoint_rows_bound19 row.1.w rows (massBits19 n) size.2
  have promote : endpointBudget19 n rows.length (massBits19 n)≤endpointBudget19 n (n*n) (massBits19 n) := by
    unfold endpointBudget19
    exact Nat.add_le_add_right (Nat.mul_le_mul_right _ size.1) 3
  have l:=left.trans promote
  have r:=right.trans promote
  have lprod:=cutoff_products_binary19 G s hp j seed row.1.v
  have rprod:=cutoff_products_binary19 G s hp j seed row.1.w
  have lp : (endpointRows19 row.1.v rows).1≤2^B :=
    (endpoint_result_bound19 row.1.v rows (massBits19 n) size.2).trans
      (Nat.pow_le_pow_right (by decide) (by dsimp [B,massBits19,cutoffBits19]; ring_nf; omega))
  have rp : (endpointRows19 row.1.w rows).1≤2^B :=
    (endpoint_result_bound19 row.1.w rows (massBits19 n) size.2).trans
      (Nat.pow_le_pow_right (by decide) (by dsimp [B,massBits19,cutoffBits19]; ring_nf; omega))
  have prime : p≤2^B := by
    apply (Nat.lt_two_pow_self.le : p≤2^p).trans
    exact Nat.pow_le_pow_right (by decide) (by dsimp [B,cutoffBits19]; omega)
  have a:=scalar_power_fee19 .mul (endpointRows19 row.1.v rows).1 p B lp prime lprod
  have b:=scalar_power_fee19 .mul (endpointRows19 row.1.w rows).1 p B rp prime rprod
  have threshold:=threshold_result_binary19 (mu s) p j (D2.mu_le_vertices s)
  have x:=comparison_power_fee19 _ _ B lprod threshold
  have y:=comparison_power_fee19 _ _ B rprod threshold
  unfold cutoffRow19 cutoffRowBudget19
  dsimp only [mul19,natOp19,evalOp,le19] at a b x y ⊢
  dsimp only [rows,B] at l r a b x y
  omega

def familyBudget19 (n L e p j : Nat) : Nat := markedRowsBudget19 n L e p j+measureBudget19 n L+
  factorialBudget19 n+3*bitTariff19 (cutoffBits19 n p j+1)+12+n*n*(cutoffRowBudget19 n p j+4)+5

theorem integer_family_bound19 {n p : Nat} (G : EGraph n) (s : State n) (hp : 0<p) (j : Nat) (seed : Seed p) :
    (integerFamily19 G s hp j seed).2≤familyBudget19 n s.length G.edges.length p j := by
  have mark:=marked_rows_bound19 G s hp j seed
  have measure:=measure_bound19 s
  have fact:=factorial_bound19 n
  have threshold:=threshold_bound19 (mu s) p j (D2.mu_le_vertices s)
  have scan:=Costed.filterM_bound (cutoffRow19 p (64*mu s*j*denominator18 n) (markedRows19 G s hp j seed).1)
    (markedRows19 G s hp j seed).1 (cutoffRowBudget19 n p j) (by intro row hr; exact cutoff_row_bound19 G s hp j seed row)
  have scan':=scan.trans (Nat.add_le_add_right (Nat.mul_le_mul_right _ (marked_rows_size19 G s hp j seed).1) 1)
  unfold integerFamily19 familyBudget19
  dsimp only
  rw [measure_value19,factorial_value19,threshold_value19]
  nlinarith

def scoreBudget19 (n L e p j : Nat) : Nat := familyBudget19 n L e p j+
  n*n*(bitTariff19 (massBits19 n+1)+5)+2

theorem family_score_bound19 {n p : Nat} (G : EGraph n) (s : State n) (hp : 0<p) (j : Nat) (seed : Seed p) :
    (familyScore19 G s hp j seed).2≤scoreBudget19 n s.length G.edges.length p j := by
  have family:=integer_family_bound19 G s hp j seed
  have size:=integer_family_size19 G s hp j seed
  have sum:=sum_rows_bound19 _ (massBits19 n) size.2
  have sum':=sum.trans (Nat.add_le_add_right (Nat.mul_le_mul_right _ size.1) 1)
  unfold familyScore19 scoreBudget19
  dsimp only
  omega

end SmallDiameterColoring.D3C65.SamplingCost19
