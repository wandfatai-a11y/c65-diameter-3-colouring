import SmallDiameterColoring.C65GainCloseContract19
import SmallDiameterColoring.C65Reconstruction19
import SmallDiameterColoring.CompositionalCosts

namespace SmallDiameterColoring.D3C65.Gain.Physical19
open Exec SIM14 SIM14.Propagation Reconstruction19 FiniteQuotient18
set_option maxRecDepth 10000
set_option maxHeartbeats 1800000

-- A palette has exactly three physical entries. The equivalence is a specification
-- field: executable code below only traverses words, never applies this function.
structure PaletteWords19 where
  words : List Color
  length : words.length=3
  spec : Palette
  represents : ∀a : Color,words.getD a.val 0=spec a

def paletteQueryC19 {k : Nat} (p : PaletteWords19) (y i : Fin (k+1)) (a : Color) : Color×Nat :=
  let queried:=colorGetC19 p.words a.val
  (if i=y then queried.1 else a,queried.2+scalarCost .eq i.val y.val+4)

theorem paletteQuery_source19 {k : Nat} (p : PaletteWords19) (y i : Fin (k+1)) (a : Color) :
    (paletteQueryC19 p y i a).1=Phase18.mergePalettes18 y p.spec i a := by
  simp only [paletteQueryC19,(colorGet_spec19 p.words a.val).1,p.represents,Phase18.mergePalettes18]
  split <;> rfl

def ownerQueryC19 {k : Nat} (x y i : Fin (k+1)) : Nat×Nat :=
  (ownerNat19 x.val y.val i.val,ownerTariff19 x.val y.val i.val)

def scanTariff19 (n : Nat) : Nat := 1000*(n+3)^3

def physicalCellC19 {n : Nat} (s : Flat19 n) (i j : Fin n) (a b : Color) : Bool×Nat :=
  let queried:=tableQueryC19 s i j a b
  (queried.1,scanTariff19 n*queried.2+scalarCost .mul 3 i.val+scalarCost .add (3*i.val) a.val+
    scalarCost .mul 3 j.val+scalarCost .add (3*j.val) b.val+6)

def quotientUnaryC19 {k : Nat} (s : Flat19 (k+1)) (x y : Fin (k+1))
    (p : PaletteWords19) (u : Fin k) (a : Color) (i : Fin (k+1)) : Bool×Nat :=
  let owned:=ownerQueryC19 x y i
  let color:=paletteQueryC19 p y i a
  let queried:=domQueryC19 s i color.1
  (decide (owned.1≠u.val)||queried.1,owned.2+color.2+scanTariff19 (k+1)*queried.2+scalarCost .eq owned.1 u.val+6)

def quotientInternalC19 {k : Nat} (s : Flat19 (k+1)) (x y : Fin (k+1))
    (p : PaletteWords19) (u : Fin k) (a : Color) (ij : Fin (k+1)×Fin (k+1)) : Bool×Nat :=
  let oi:=ownerQueryC19 x y ij.1
  let oj:=ownerQueryC19 x y ij.2
  let ai:=paletteQueryC19 p y ij.1 a
  let aj:=paletteQueryC19 p y ij.2 a
  let queried:=physicalCellC19 s ij.1 ij.2 ai.1 aj.1
  (!(decide (oi.1=u.val)&&decide (oj.1=u.val)&&queried.1),
    oi.2+oj.2+ai.2+aj.2+queried.2+scalarCost .eq oi.1 u.val+scalarCost .eq oj.1 u.val+10)

def quotientDomainC19 {k : Nat} (s : Flat19 (k+1)) (x y : Fin (k+1))
    (p : PaletteWords19) (ua : Fin k×Color) : Bool×Nat :=
  let unary:=Costed.allM (quotientUnaryC19 s x y p ua.1 ua.2) (List.finRange (k+1))
  let internal:=Costed.allM (quotientInternalC19 s x y p ua.1 ua.2)
    ((List.finRange (k+1)).product (List.finRange (k+1)))
  (unary.1&&internal.1,unary.2+internal.2+6)

def quotientExternalC19 {k : Nat} (s : Flat19 (k+1)) (x y : Fin (k+1))
    (p : PaletteWords19) (m : ClosureMove k) (ij : Fin (k+1)×Fin (k+1)) : Bool×Nat :=
  let oi:=ownerQueryC19 x y ij.1
  let oj:=ownerQueryC19 x y ij.2
  let ai:=paletteQueryC19 p y ij.1 m.2.1
  let aj:=paletteQueryC19 p y ij.2 m.2.2.2
  let queried:=physicalCellC19 s ij.1 ij.2 ai.1 aj.1
  (!(decide (oi.1=m.1.val)&&decide (oj.1=m.2.2.1.val)&&queried.1),
    oi.2+oj.2+ai.2+aj.2+queried.2+scalarCost .eq oi.1 m.1.val+scalarCost .eq oj.1 m.2.2.1.val+10)

def quotientForbiddenC19 {k : Nat} (s : Flat19 (k+1)) (x y : Fin (k+1))
    (p : PaletteWords19) (m : ClosureMove k) : Bool×Nat :=
  let all:=Costed.allM (quotientExternalC19 s x y p m)
    ((List.finRange (k+1)).product (List.finRange (k+1)))
  (decide (m.1≠m.2.2.1)&& !all.1,all.2+scalarCost .eq m.1.val m.2.2.1.val+6)

private theorem all_fin19 {N : Nat} (f : Fin N→Costed.Run Bool) (P : Fin N→Prop)
    [DecidablePred P] (spec : ∀i,(f i).1=decide (P i)) :
    (Costed.allM f (List.finRange N)).1=decide (∀i,P i) := by
  apply Bool.eq_iff_iff.mpr
  simp [Costed.allM_value,spec]

private theorem all_pairs19 {N : Nat} (f : (Fin N×Fin N)→Costed.Run Bool) (P : Fin N→Fin N→Prop)
    [∀i,DecidablePred (P i)] (spec : ∀i j,(f (i,j)).1=decide (P i j)) :
    (Costed.allM f ((List.finRange N).product (List.finRange N))).1=decide (∀i j,P i j) := by
  apply Bool.eq_iff_iff.mpr
  simp [Costed.allM_value,List.mem_product,spec]

theorem quotientUnary_source19 {k : Nat} (s : Flat19 (k+1)) (x y : Fin (k+1)) (ne : x≠y)
    (p : PaletteWords19) (u : Fin k) (a : Color) (i : Fin (k+1)) :
    (quotientUnaryC19 s x y p u a i).1=decide (owner18 x y ne i=u →
      Phase18.mergePalettes18 y p.spec i a∈(decode19 s).dom i) := by
  simp only [quotientUnaryC19,ownerQueryC19,owner_nat_source19 x y ne,paletteQuery_source19,
    domQueryC19,memC_result]
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.or_eq_true,decide_eq_true_eq,decode_dom19,sem]
  rw [Fin.ext_iff]
  tauto

theorem quotientInternal_source19 {k : Nat} (s : Flat19 (k+1)) (x y : Fin (k+1)) (ne : x≠y)
    (p : PaletteWords19) (u : Fin k) (a : Color) (i j : Fin (k+1)) :
    (quotientInternalC19 s x y p u a (i,j)).1=decide (owner18 x y ne i=u → owner18 x y ne j=u →
      (Phase18.mergePalettes18 y p.spec i a,Phase18.mergePalettes18 y p.spec j a)∉(decode19 s).forbidden i j) := by
  simp only [quotientInternalC19,ownerQueryC19,owner_nat_source19 x y ne,paletteQuery_source19,
    physicalCellC19,tableQueryC19,memC_result]
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.not_eq_true',Bool.and_eq_false_iff,decide_eq_false_iff_not,decide_eq_true_eq,decode_table19]
  simp only [Fin.ext_iff]
  tauto

theorem quotientDomain_source19 {k : Nat} (s : Flat19 (k+1)) (x y : Fin (k+1)) (ne : x≠y)
    (p : PaletteWords19) (u : Fin k) (a : Color) :
    (quotientDomainC19 s x y p (u,a)).1=
      decide (a∈quotientDom (decode19 s) (owner18 x y ne) (Phase18.mergePalettes18 y p.spec) u) := by
  have unary:=all_fin19 (quotientUnaryC19 s x y p u a) _ (quotientUnary_source19 s x y ne p u a)
  have internal:=all_pairs19 (quotientInternalC19 s x y p u a) _ (quotientInternal_source19 s x y ne p u a)
  simp only [quotientDomainC19,unary,internal,quotientDom,Finset.mem_filter,Finset.mem_univ,true_and,
    ]
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true,decide_eq_true_eq]

theorem quotientExternal_source19 {k : Nat} (s : Flat19 (k+1)) (x y : Fin (k+1)) (ne : x≠y)
    (p : PaletteWords19) (m : ClosureMove k) (i j : Fin (k+1)) :
    (quotientExternalC19 s x y p m (i,j)).1=decide (¬(owner18 x y ne i=m.1 ∧ owner18 x y ne j=m.2.2.1 ∧
      (Phase18.mergePalettes18 y p.spec i m.2.1,Phase18.mergePalettes18 y p.spec j m.2.2.2)∈(decode19 s).forbidden i j)) := by
  simp only [quotientExternalC19,ownerQueryC19,owner_nat_source19 x y ne,paletteQuery_source19,
    physicalCellC19,tableQueryC19,memC_result]
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.not_eq_true',Bool.and_eq_false_iff,decide_eq_false_iff_not,decide_eq_true_eq,decode_table19]
  simp only [Fin.ext_iff]
  tauto

theorem quotientForbidden_source19 {k : Nat} (s : Flat19 (k+1)) (x y : Fin (k+1)) (ne : x≠y)
    (p : PaletteWords19) (m : ClosureMove k) :
    (quotientForbiddenC19 s x y p m).1=
      decide ((m.2.1,m.2.2.2)∈quotientTable (decode19 s) (owner18 x y ne) (Phase18.mergePalettes18 y p.spec) m.1 m.2.2.1) := by
  have external:=all_pairs19 (quotientExternalC19 s x y p m) _ (quotientExternal_source19 s x y ne p m)
  simp only [quotientForbiddenC19,external,quotientTable_mem]
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true,decide_eq_true_eq,Bool.not_eq_true',decide_eq_false_iff_not,not_forall,not_not]

def quotientDomainsC19 {k : Nat} (s : Flat19 (k+1)) (x y : Fin (k+1))
    (p : PaletteWords19) : Costed.Run (State k) :=
  Costed.filterM (quotientDomainC19 s x y p) (Exec.atoms k)

def quotientKeyC19 {k : Nat} (m : ClosureMove k) : (Nat×Nat)×Nat :=
  ((atomKey19 m.1 m.2.1,atomKey19 m.2.2.1 m.2.2.2),
    scalarCost .mul 3 m.1.val+scalarCost .add (3*m.1.val) m.2.1.val+
    scalarCost .mul 3 m.2.2.1.val+scalarCost .add (3*m.2.2.1.val) m.2.2.2.val+6)

def quotientTablesC19 {k : Nat} (s : Flat19 (k+1)) (x y : Fin (k+1))
    (p : PaletteWords19) : Costed.Run (List (Nat×Nat)) :=
  let selected:=Costed.filterM (quotientForbiddenC19 s x y p) (closureMoves k)
  let encoded:=Costed.mapM quotientKeyC19 selected.1
  (encoded.1,selected.2+encoded.2+4)

theorem quotientDomains_source19 {k : Nat} (s : Flat19 (k+1)) (x y : Fin (k+1)) (ne : x≠y)
    (p : PaletteWords19) :
    (quotientDomainsC19 s x y p).1=
      encodedState (quotient (decode19 s) (owner18 x y ne) (Phase18.mergePalettes18 y p.spec)) := by
  simp only [quotientDomainsC19,Costed.filterM_value,encodedState,Exec.encode,quotient]
  apply List.filter_congr
  intro a ha
  exact quotientDomain_source19 s x y ne p a.1 a.2

theorem quotientTables_source19 {k : Nat} (s : Flat19 (k+1)) (x y : Fin (k+1)) (ne : x≠y)
    (p : PaletteWords19) :
    (quotientTablesC19 s x y p).1=
      explicitTables19 (quotient (decode19 s) (owner18 x y ne) (Phase18.mergePalettes18 y p.spec)) := by
  simp only [quotientTablesC19,Costed.mapM_value,Costed.filterM_value,quotientKeyC19,explicitTables19,quotient]
  congr 1
  apply List.filter_congr
  intro a ha
  exact quotientForbidden_source19 s x y ne p a

-- Materialization occurs before close and before recursion. The proof-only spec
-- fields are not queried by any runtime function above.
def quotientC19 {k : Nat} (s : Flat19 (k+1)) (x y : Fin (k+1)) (ne : x≠y)
    (p : PaletteWords19) : Flat19 k×Nat :=
  let domains:=quotientDomainsC19 s x y p
  let tables:=quotientTablesC19 s x y p
  (⟨domains.1,tables.1,by
    intro u v a b
    rw [quotientTables_source19 s x y ne p,explicitTables_mem19,explicitTables_mem19]
    exact (quotient (decode19 s) (owner18 x y ne) (Phase18.mergePalettes18 y p.spec)).transpose u v a b⟩,
    domains.2+tables.2+100*(k+4)^3)

theorem quotient_source19 {k : Nat} (s : Flat19 (k+1)) (x y : Fin (k+1)) (ne : x≠y)
    (p : PaletteWords19) :
    decode19 (quotientC19 s x y ne p).1=
      quotient (decode19 s) (owner18 x y ne) (Phase18.mergePalettes18 y p.spec) := by
  apply Storage18.instance_fields_ext18
  · funext u
    ext a
    rw [decode_dom19]
    change sem (quotientDomainsC19 s x y p).1 u a ↔ _
    rw [quotientDomains_source19 s x y ne p]
    exact encodedState_sem _ u a
  · funext u v
    ext ab
    rw [decode_table19]
    change (atomKey19 u ab.1,atomKey19 v ab.2)∈(quotientTablesC19 s x y p).1 ↔ _
    rw [quotientTables_source19 s x y ne p,explicitTables_mem19]

theorem quotient_shape19 {k : Nat} (s : Flat19 (k+1)) (x y : Fin (k+1)) (ne : x≠y)
    (p : PaletteWords19) :
    (quotientC19 s x y ne p).1.domains.length≤3*k ∧
    (quotientC19 s x y ne p).1.tables.length≤9*k*k ∧
    ∀t∈(quotientC19 s x y ne p).1.tables,t.1≤3*k+3 ∧ t.2≤3*k+3 := by
  have domains:=quotientDomains_source19 s x y ne p
  have tables:=quotientTables_source19 s x y ne p
  change (quotientDomainsC19 s x y p).1.length≤3*k ∧ (quotientTablesC19 s x y p).1.length≤9*k*k ∧ _
  rw [domains,tables]
  refine ⟨encodedState_length _,(flatten_lengths19 _).2,?_⟩
  intro t ht
  change t∈(quotientTablesC19 s x y p).1 at ht
  rw [tables] at ht
  have bound:=flatten_indices19 (quotient (decode19 s) (owner18 x y ne) (Phase18.mergePalettes18 y p.spec)) t ht
  omega

def mergeC19 {k : Nat} (s : Flat19 (k+1)) (x y : Fin (k+1)) (ne : x≠y)
    (p : PaletteWords19) : Flat19 k×Nat :=
  let materialized:=quotientC19 s x y ne p
  let closed:=closeC19 materialized.1
  (closed.1,materialized.2+closed.2+4)

theorem merge_source19 {k : Nat} (s : Flat19 (k+1)) (x y : Fin (k+1)) (ne : x≠y)
    (p : PaletteWords19) :
    decode19 (mergeC19 s x y ne p).1=Phase18.mergeGain18 (decode19 s) x y ne p.spec := by
  simp only [mergeC19,Phase18.mergeGain18,close_result19,quotient_source19]

end SmallDiameterColoring.D3C65.Gain.Physical19
