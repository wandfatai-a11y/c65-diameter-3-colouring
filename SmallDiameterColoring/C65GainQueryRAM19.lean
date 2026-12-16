import SmallDiameterColoring.C65GainFlatClosure19

namespace SmallDiameterColoring.D3C65.Gain.Physical19
open Exec SIM14 SIM14.Propagation

def queryProgram19 : Program := [(0,memPairBody)]
def queryFactor19 (n : Nat) : Nat := memFactor queryProgram19 (3*n+2)

theorem indexed_mem19 {n : Nat} (xs : State n) (u : Fin n) (c : Color) :
    (memC (u.val,c.val) (xs.map indexPair)).1=(memC (u,c) xs).1 := by
  rw [memC_result,memC_result]
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq]
  constructor
  · intro h
    obtain ⟨⟨v,d⟩,hd,eq⟩ := List.mem_map.mp h
    have vu : v=u := Fin.ext (Prod.mk.inj eq).1
    have dc : d=c := Fin.ext (Prod.mk.inj eq).2
    simpa only [vu,dc] using hd
  · intro h
    exact List.mem_map.mpr ⟨(u,c),h,rfl⟩

theorem dom_query_RAM19 {n : Nat} (s : Flat19 n) (u : Fin n) (c : Color) :
    ∃t,Eval queryProgram19 [pairVal (u.val,c.val),stateVal s.domains] memPairBody
      (boolVal (domQueryC19 s u c).1) t ∧ t≤queryFactor19 n*(s.domains.length+1) := by
  obtain ⟨t,run,cost⟩ := memPair_body_execution queryProgram19 (by rfl)
    (u.val,c.val) (s.domains.map indexPair) (3*n+2)
    (by have hu:=u.isLt; have hc:=c.isLt; constructor <;> omega)
    (by intro p hp; obtain ⟨⟨v,d⟩,_,eq⟩:=List.mem_map.mp hp; subst p; have hv:=v.isLt; have hd:=d.isLt; dsimp [indexPair]; constructor <;> omega)
  refine ⟨t,?_,?_⟩
  · simpa only [stateVal,indexed_mem19,domQueryC19] using run
  · have bound := memC_bound (u.val,c.val) (s.domains.map indexPair)
    rw [List.length_map] at bound
    exact cost.trans (Nat.mul_le_mul_left _ bound)

theorem table_query_RAM19 {n : Nat} (s : Flat19 n)
    (bound : ∀p∈s.tables,p.1≤3*n+2 ∧ p.2≤3*n+2)
    (u v : Fin n) (a b : Color) :
    ∃t,Eval queryProgram19 [pairVal (atomKey19 u a,atomKey19 v b),pairsVal s.tables] memPairBody
      (boolVal (tableQueryC19 s u v a b).1) t ∧ t≤queryFactor19 n*(s.tables.length+1) := by
  obtain ⟨t,run,cost⟩ := memPair_body_execution queryProgram19 (by rfl)
    (atomKey19 u a,atomKey19 v b) s.tables (3*n+2)
    (by have hu:=u.isLt; have hv:=v.isLt; have ha:=a.isLt; have hb:=b.isLt; unfold atomKey19; constructor <;> omega) bound
  exact ⟨t,run,cost.trans (Nat.mul_le_mul_left _ (memC_bound _ _))⟩

theorem queryFactor_polynomial19 (n : Nat) : queryFactor19 n≤10000*(n+3)^3 := by
  have small : 2*(3*n+2)+2≤6*(n+3) := by omega
  have cube := Nat.pow_le_pow_left small 3
  have eq : (6*(n+3))^3=216*(n+3)^3 := by ring
  rw [eq] at cube
  have positive : 0<(n+3)^3 := by positivity
  have one : 1≤(n+3)^3 := by omega
  unfold queryFactor19 memFactor eqBudget queryProgram19
  simp only [List.length_cons,List.length_nil] 
  omega

-- The source operation is a linear list traversal, not a table oracle.
-- These bounds concern the closed membership body; the enclosing closure
-- program still has to compose its own calls, generation and allocations.
theorem table_query_RAM_polynomial19 {n : Nat} (s : Flat19 n)
    (bound : ∀p∈s.tables,p.1≤3*n+2 ∧ p.2≤3*n+2)
    (length : s.tables.length≤9*n*n) (u v : Fin n) (a b : Color) :
    ∃t,Eval queryProgram19 [pairVal (atomKey19 u a,atomKey19 v b),pairsVal s.tables] memPairBody
      (boolVal (tableQueryC19 s u v a b).1) t ∧ t≤10000*(n+3)^3*(9*n*n+1) := by
  obtain ⟨t,run,cost⟩ := table_query_RAM19 s bound u v a b
  exact ⟨t,run,cost.trans (Nat.mul_le_mul (queryFactor_polynomial19 n) (by omega))⟩

end SmallDiameterColoring.D3C65.Gain.Physical19
