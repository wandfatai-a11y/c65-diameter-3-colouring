import SmallDiameterColoring.C65GainStorage18
import SmallDiameterColoring.C65GainClosure17
import SmallDiameterColoring.PropagationProgram14

namespace SmallDiameterColoring.D3C65.Gain.Physical19
open Exec SIM14 SIM14.Propagation

def atomKey19 {n : Nat} (u : Fin n) (c : Color) : Nat := 3*u.val+c.val

theorem atomKey_injective19 {n : Nat} {u v : Fin n} {a b : Color}
    (eq : atomKey19 u a=atomKey19 v b) : u=v ∧ a=b := by
  have ha := a.isLt
  have hb := b.isLt
  unfold atomKey19 at eq
  constructor <;> apply Fin.ext <;> omega

structure Flat19 (n : Nat) where
  domains : State n
  tables : List (Nat × Nat)
  transpose : ∀(u v : Fin n) (a b : Color),
    (atomKey19 u a,atomKey19 v b)∈tables ↔ (atomKey19 v b,atomKey19 u a)∈tables

def decode19 {n : Nat} (s : Flat19 n) : Instance n where
  dom u := Finset.univ.filter (fun c => sem s.domains u c)
  forbidden u v := Finset.univ.filter (fun ab => (atomKey19 u ab.1,atomKey19 v ab.2)∈s.tables)
  transpose := by intro u v a b; simpa only [Finset.mem_filter,Finset.mem_univ,true_and] using s.transpose u v a b

theorem decode_dom19 {n : Nat} (s : Flat19 n) (u : Fin n) (c : Color) :
    c∈(decode19 s).dom u ↔ sem s.domains u c := by simp [decode19]

theorem decode_table19 {n : Nat} (s : Flat19 n) (u v : Fin n) (a b : Color) :
    (a,b)∈(decode19 s).forbidden u v ↔ (atomKey19 u a,atomKey19 v b)∈s.tables := by simp [decode19]

def explicitTables19 {n : Nat} (I : Instance n) : List (Nat × Nat) :=
  ((closureMoves n).filter (fun m => decide ((m.2.1,m.2.2.2)∈I.forbidden m.1 m.2.2.1))).map
    (fun m => (atomKey19 m.1 m.2.1,atomKey19 m.2.2.1 m.2.2.2))

theorem explicitTables_mem19 {n : Nat} (I : Instance n) (u v : Fin n) (a b : Color) :
    (atomKey19 u a,atomKey19 v b)∈explicitTables19 I ↔ (a,b)∈I.forbidden u v := by
  constructor
  · rintro h
    obtain ⟨⟨x,c,y,d⟩,hm,eq⟩ := List.mem_map.mp h
    obtain ⟨xu,ca⟩ := atomKey_injective19 (Prod.mk.inj eq).1
    obtain ⟨yv,db⟩ := atomKey_injective19 (Prod.mk.inj eq).2
    dsimp only at xu ca yv db
    subst x; subst c; subst y; subst d
    exact of_decide_eq_true (List.mem_filter.mp hm).2
  · intro h
    exact List.mem_map.mpr ⟨(u,a,v,b),List.mem_filter.mpr ⟨closureMoves_complete _,decide_eq_true h⟩,rfl⟩

def flatten19 {n : Nat} (I : Instance n) : Flat19 n where
  domains := encodedState I
  tables := explicitTables19 I
  transpose := by intro u v a b; rw [explicitTables_mem19,explicitTables_mem19]; exact I.transpose u v a b

theorem flatten_decode19 {n : Nat} (I : Instance n) : decode19 (flatten19 I)=I := by
  apply Storage18.instance_fields_ext18
  · funext u
    ext c
    exact (decode_dom19 _ u c).trans (encodedState_sem I u c)
  · funext u v
    ext ab
    exact (decode_table19 _ u v ab.1 ab.2).trans (explicitTables_mem19 I u v ab.1 ab.2)

def flattenStored19 {n : Nat} (s : Storage18.Stored18 n) : Flat19 n := flatten19 (Storage18.decode18 s)

theorem flattenStored_decode19 {n : Nat} (s : Storage18.Stored18 n) :
    decode19 (flattenStored19 s)=Storage18.decode18 s := flatten_decode19 _

theorem flatten_lengths19 {n : Nat} (I : Instance n) :
    (flatten19 I).domains.length≤3*n ∧ (flatten19 I).tables.length≤9*n*n := by
  refine ⟨encodedState_length I,?_⟩
  exact (by simpa only [flatten19,explicitTables19,List.length_map,closureMoves_length] using
    List.length_filter_le (fun m : ClosureMove n => decide ((m.2.1,m.2.2.2)∈I.forbidden m.1 m.2.2.1)) (closureMoves n))

theorem flatten_indices19 {n : Nat} (I : Instance n) :
    ∀p∈(flatten19 I).tables,p.1≤3*n+2 ∧ p.2≤3*n+2 := by
  intro p hp
  obtain ⟨⟨u,a,v,b⟩,_,eq⟩ := List.mem_map.mp hp
  subst p
  have hu := u.isLt
  have hv := v.isLt
  have ha := a.isLt
  have hb := b.isLt
  unfold atomKey19
  constructor <;> omega

-- Domain deletion physically traverses/emits a new list; tables remain values.
def eraseFlat19 {n : Nat} (s : Flat19 n) (u : Fin n) (c : Color) : Flat19 n :=
  {s with domains := Exec.erase s.domains u c}

theorem eraseFlat_decode19 {n : Nat} (s : Flat19 n) (u : Fin n) (c : Color) :
    decode19 (eraseFlat19 s u c)=Gain.erase (decode19 s) u c := by
  apply Storage18.instance_fields_ext18
  · funext v
    ext b
    simp only [decode19,eraseFlat19,Gain.erase,restrict,Finset.mem_filter,Finset.mem_univ,true_and]
    rw [Exec.erase_sem]
    simp only [Prod.mk.injEq,not_and_or,ne_eq,decide_eq_true_eq]
  · rfl

end SmallDiameterColoring.D3C65.Gain.Physical19
