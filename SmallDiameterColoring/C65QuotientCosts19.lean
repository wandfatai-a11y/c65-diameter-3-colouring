import SmallDiameterColoring.C65Reconstruction19
import SmallDiameterColoring.CompositionalCosts
import SmallDiameterColoring.C65OrdinaryQueries19

set_option maxRecDepth 10000
set_option maxHeartbeats 1200000

namespace SmallDiameterColoring.D3C65.Reconstruction19
open Exec Costed FiniteQuotient18 SIM14 SIM14.Arithmetic

def ownerBudget19 (N : Nat) : Nat := 30+3*(1+(3*(N+1)+1)^3)

theorem owner_tariff_bound19 (v y u N : Nat) (hv : v≤N) (hy : y≤N) (hu : u≤N) :
    ownerTariff19 v y u≤ownerBudget19 N := by
  have hx : (if u=y then v else u)≤N := by split <;> assumption
  have heq : evalOp .eq u y≤N+1 := by simp [evalOp]; split <;> omega
  have hlt : evalOp .lt (if u=y then v else u) y≤N+1 := by
    change (if (if u=y then v else u)<y then 1 else 0)≤N+1
    by_cases h : (if u=y then v else u)<y <;> simp [h]
  have hsub : evalOp .sub (if u=y then v else u) 1≤N+1 := by simp only [evalOp]; omega
  have a:=scalarCost_bound .eq u y (N+1) (by omega) (by omega) heq
  have b:=scalarCost_bound .lt (if u=y then v else u) y (N+1) (by omega) (by omega) hlt
  have c:=scalarCost_bound .sub (if u=y then v else u) 1 (N+1) (by omega) (by omega) hsub
  unfold ownerTariff19 ownerBudget19
  omega

def quotientAtomC19 {k : Nat} (s : State (k+1)) (v y : Fin (k+1))
    (i : Fin k) (c : Color) (u : Fin (k+1)) : Run Bool :=
  let owned:=ownerNat19 v.val y.val u.val
  let overhead:=ownerTariff19 v.val y.val u.val+scalarCost .eq owned i.val+2
  if owned=i.val then
    let query:=Ordinary19.membershipC19 (u,c) s
    (query.1,overhead+query.2)
  else (true,overhead)

theorem quotient_atom_value19 {k : Nat} (s : State (k+1)) (v y : Fin (k+1))
    (hne : v≠y) (i : Fin k) (c : Color) (u : Fin (k+1)) :
    (quotientAtomC19 s v y i c u).1=decide (owner18 v y hne u=i → sem s u c) := by
  rw [quotientAtomC19,owner_nat_source19 v y hne u]
  by_cases h : owner18 v y hne u=i
  · simp [h,Ordinary19.membership_value19,sem]
  · have hv : (owner18 v y hne u).val≠i.val := by intro e;exact h (Fin.ext e)
    simp [hv,h]

def quotientListC19 {k : Nat} (s : State (k+1)) (v y : Fin (k+1))
    (i : Fin k) (c : Color) : Run Bool :=
  let vs:=ofFnC (fun u : Fin (k+1) => u)
  let result:=allM (quotientAtomC19 s v y i c) vs.1
  (result.1,vs.2+result.2+1)

theorem quotient_list_value19 {k : Nat} (s : State (k+1)) (v y : Fin (k+1))
    (hne : v≠y) (i : Fin k) (c : Color) :
    (quotientListC19 s v y i c).1=decide (quotientList18 s v y hne i c) := by
  simp only [quotientListC19,(ofFnC_spec _).1,allM_value]
  simp_rw [quotient_atom_value19 s v y hne]
  apply Bool.eq_iff_iff.mpr
  simp only [List.all_eq_true,decide_eq_true_eq,quotientList18]
  constructor
  · intro h u
    exact h u (List.mem_ofFn.mpr ⟨u,rfl⟩)
  · intro h u _
    exact h u

def quotientStateC19 {k : Nat} (s : State (k+1)) (v y : Fin (k+1)) : Run (State k) :=
  let items:=atomsC k
  let result:=filterM (fun p => quotientListC19 s v y p.1 p.2) items.1
  (result.1,items.2+result.2+1)

theorem quotient_state_value19 {k : Nat} (s : State (k+1)) (v y : Fin (k+1)) (hne : v≠y) :
    (quotientStateC19 s v y).1=quotientState18 s v y hne := by
  simp only [quotientStateC19,atomsC_result,filterM_value,quotient_list_value19 s v y hne]
  rfl

def quotientAtomBudget19 (N L : Nat) : Nat :=
  ownerBudget19 N+(1+(3*(N+1)+1)^3)+Ordinary19.queryFee19 N*(L+1)+2

theorem quotient_atom_bound19 {k N : Nat} (s : State (k+1)) (v y : Fin (k+1))
    (hne : v≠y) (i : Fin k) (c : Color) (u : Fin (k+1)) (hn : k+1≤N) :
    (quotientAtomC19 s v y i c u).2≤quotientAtomBudget19 N s.length := by
  have hv : v.val≤N := by omega
  have hy : y.val≤N := by omega
  have hu : u.val≤N := by omega
  have own:=owner_tariff_bound19 v.val y.val u.val N hv hy hu
  have owned : ownerNat19 v.val y.val u.val≤N := by
    rw [owner_nat_source19 v y hne u];omega
  have eqout : evalOp .eq (ownerNat19 v.val y.val u.val) i.val≤N+1 := by simp [evalOp];split <;> omega
  have eqcost:=scalarCost_bound .eq _ i.val (N+1) (by omega) (by omega) eqout
  have mem:=Ordinary19.membership_count19 (u,c) s hn (by omega)
  unfold quotientAtomC19 quotientAtomBudget19
  dsimp only
  split <;> dsimp only <;> omega

theorem quotient_list_bound19 {k N : Nat} (s : State (k+1)) (v y : Fin (k+1))
    (hne : v≠y) (i : Fin k) (c : Color) (hn : k+1≤N) :
    (quotientListC19 s v y i c).2≤
      (k+2)+(k+1)*(quotientAtomBudget19 N s.length+2)+2 := by
  have bound:=allM_bound (quotientAtomC19 s v y i c) (ofFnC (fun u : Fin (k+1) => u)).1
    (quotientAtomBudget19 N s.length) (by intro u _;exact quotient_atom_bound19 s v y hne i c u hn)
  simp only [(ofFnC_spec _).1,List.length_ofFn] at bound
  simp only [quotientListC19,(ofFnC_spec _).1,(ofFnC_spec _).2]
  omega

theorem quotient_state_bound19 {k N : Nat} (s : State (k+1)) (v y : Fin (k+1))
    (hne : v≠y) (hn : k+1≤N) :
    (quotientStateC19 s v y).2≤10*k+9+
      3*k*((k+2)+(k+1)*(quotientAtomBudget19 N s.length+2)+6) := by
  have each:=fun (p : Fin k×Color) (_ : p∈atoms k) => quotient_list_bound19 s v y hne p.1 p.2 hn
  have bound:=filterM_bound (fun p : Fin k×Color => quotientListC19 s v y p.1 p.2)
    (atoms k) _ each
  have gen:=atomsC_bound k
  rw [atoms_length] at bound
  simp only [Nat.add_assoc,Nat.reduceAdd] at bound
  unfold quotientStateC19
  dsimp only
  rw [atomsC_result]
  simp only [Nat.add_assoc,Nat.reduceAdd] at *
  omega

theorem quotient_state_polynomial19 {k N : Nat} (s : State (k+1)) (v y : Fin (k+1))
    (hne : v≠y) (hn : k+1≤N) (hs : s.length≤3*N) :
    (quotientStateC19 s v y).2≤1000000000*(SIM14.Propagation.rulesProgram15.length+1)*(N+5)^8 := by
  apply (quotient_state_bound19 s v y hne hn).trans
  unfold quotientAtomBudget19 ownerBudget19
  have fee:=Ordinary19.query_fee_polynomial19 N
  generalize hc : (SIM14.Propagation.rulesProgram15.length+1)=K at fee ⊢
  calc
    _≤10*N+9+3*N*((N+2)+(N+1)*(30+3*(1+(3*(N+1)+1)^3)+
        (1+(3*(N+1)+1)^3)+10000*K*(N+5)^3*(3*N+1)+2+2)+6) := by gcongr <;> omega
    _≤1000000000*K*(N+5)^8 := by
      have kp : 1≤K := by rw [←hc];omega
      have base : 10*N+9+3*N*((N+2)+(N+1)*(30+3*(1+(3*(N+1)+1)^3)+
          (1+(3*(N+1)+1)^3)+10000*K*(N+5)^3*(3*N+1)+2+2)+6)≤
          K*(10*N+9+3*N*((N+2)+(N+1)*(30+3*(1+(3*(N+1)+1)^3)+
          (1+(3*(N+1)+1)^3)+10000*(N+5)^3*(3*N+1)+2+2)+6)) := by
        have scale : ∀a b K : Nat,1≤K → a+K*b≤K*(a+b) := by intros;nlinarith
        convert scale
          (10*N+9+3*N*((N+2)+(N+1)*(30+3*(1+(3*(N+1)+1)^3)+(1+(3*(N+1)+1)^3)+2+2)+6))
          (3*N*(N+1)*(10000*(N+5)^3*(3*N+1))) K kp using 1 <;> ring
      apply base.trans
      have poly : 10*N+9+3*N*((N+2)+(N+1)*(30+3*(1+(3*(N+1)+1)^3)+
          (1+(3*(N+1)+1)^3)+10000*(N+5)^3*(3*N+1)+2+2)+6)≤1000000000*(N+5)^8 := by ring_nf;omega
      simpa only [Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using Nat.mul_le_mul_left K poly

end SmallDiameterColoring.D3C65.Reconstruction19
