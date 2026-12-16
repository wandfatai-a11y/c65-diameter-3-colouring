import SmallDiameterColoring.C65Gain17
import Mathlib.Logic.Equiv.Fin.Basic

namespace SmallDiameterColoring.D3C65.Gain.Storage18

def tableIndex18 {n : Nat} (u v : Fin n) : Fin (n*n) := finProdFinEquiv (u,v)

def tableAt18 {n : Nat} (tables : List Table) (u v : Fin n) : Table :=
  tables.getD (tableIndex18 u v).val ∅

structure Stored18 (n : Nat) where
  domains : List (Finset Color)
  tables : List Table
  domain_length : domains.length=n
  table_length : tables.length=n*n
  transpose : ∀(u v : Fin n) (a b : Color),(a,b)∈tableAt18 tables u v ↔ (b,a)∈tableAt18 tables v u

def decode18 {n : Nat} (s : Stored18 n) : Instance n where
  dom := fun u => s.domains.getD u.val ∅
  forbidden := tableAt18 s.tables
  transpose := s.transpose

theorem get_ofFn18 {A : Type} {n : Nat} (f : Fin n → A) (i : Fin n) (fallback : A) :
    (List.ofFn f).getD i.val fallback=f i := by simp

def materialize18 {n : Nat} (I : Instance n) : Stored18 n where
  domains := List.ofFn I.dom
  tables := List.ofFn fun i : Fin (n*n) =>
    I.forbidden (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2
  domain_length := List.length_ofFn
  table_length := List.length_ofFn
  transpose := by
    intro u v a b
    simp only [tableAt18,get_ofFn18,tableIndex18,Equiv.symm_apply_apply]
    exact I.transpose u v a b

theorem materialized_domains18 {n : Nat} (I : Instance n) (u : Fin n) :
    (decode18 (materialize18 I)).dom u=I.dom u := by simp [decode18,materialize18]

theorem materialized_tables18 {n : Nat} (I : Instance n) (u v : Fin n) :
    (decode18 (materialize18 I)).forbidden u v=I.forbidden u v := by
  simp only [decode18,materialize18,tableAt18,get_ofFn18,tableIndex18,Equiv.symm_apply_apply]

theorem instance_fields_ext18 {n : Nat} (I J : Instance n)
    (domains : I.dom=J.dom) (tables : I.forbidden=J.forbidden) : I=J := by
  cases I
  cases J
  cases domains
  cases tables
  rfl

theorem materialized_instance18 {n : Nat} (I : Instance n) : decode18 (materialize18 I)=I := by
  apply instance_fields_ext18
  · funext u; exact materialized_domains18 I u
  · funext u v; exact materialized_tables18 I u v

theorem materialized_models18 {n : Nat} (I : Instance n) (f : Coloring n) :
    Models (decode18 (materialize18 I)) f ↔ Models I f := by rw [materialized_instance18]

def domainBits18 (D : Finset Color) : List Bool :=
  (List.finRange 3).map fun c => decide (c∈D)

def tableBits18 (F : Table) : List Bool :=
  (List.finRange 3).flatMap fun a => (List.finRange 3).map fun b => decide ((a,b)∈F)

def storageBits18 {n : Nat} (s : Stored18 n) : List Bool :=
  s.domains.flatMap domainBits18 ++ s.tables.flatMap tableBits18

theorem domain_bits_length18 (D : Finset Color) : (domainBits18 D).length=3 := by simp [domainBits18]

theorem table_bits_length18 (F : Table) : (tableBits18 F).length=9 := by
  unfold tableBits18
  rw [Exec.length_flatMap_const _ _ 3 (by intro a ha; simp)]
  simp

theorem storage_bits_length18 {n : Nat} (s : Stored18 n) :
    (storageBits18 s).length=3*n+9*n*n := by
  unfold storageBits18
  rw [List.length_append,Exec.length_flatMap_const _ _ 3 (by intro x hx; exact domain_bits_length18 x),
    Exec.length_flatMap_const _ _ 9 (by intro x hx; exact table_bits_length18 x),
    s.domain_length,s.table_length]
  ring

theorem table_index_bound18 {n : Nat} (u v : Fin n) : (tableIndex18 u v).val<n*n :=
  (tableIndex18 u v).isLt

end SmallDiameterColoring.D3C65.Gain.Storage18
