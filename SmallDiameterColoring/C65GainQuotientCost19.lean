import SmallDiameterColoring.C65GainFlatQuotient19

namespace SmallDiameterColoring.D3C65.Gain.Physical19
open Exec SIM14 SIM14.Propagation Reconstruction19
set_option maxRecDepth 10000
set_option maxHeartbeats 1800000

private theorem scalar_cap19 (k : Nat) (op : BinOp) (a b : Nat)
    (ha : a≤3*k+6) (hb : b≤3*k+6) (hr : evalOp op a b≤3*k+6) :
    scalarCost op a b≤scanTariff19 (k+1) := by
  have base:=Arithmetic.scalarCost_bound op a b (3*k+6) ha hb hr
  have arithmetic : 1+(3*(3*k+6)+1)^3≤scanTariff19 (k+1) := by unfold scanTariff19;ring_nf;omega
  exact base.trans arithmetic

private theorem eq_cap19 (k a b : Nat) (ha : a≤3*k+6) (hb : b≤3*k+6) :
    scalarCost .eq a b≤scanTariff19 (k+1) := by
  apply scalar_cap19 k .eq a b ha hb
  simp only [evalOp]
  split <;> omega

private theorem owner_cap19 {k : Nat} (x y i : Fin (k+1)) :
    (ownerQueryC19 x y i).2≤3*scanTariff19 (k+1)+30 := by
  have hx:=x.isLt;have hy:=y.isLt;have hi:=i.isLt
  let t:=if i.val=y.val then x.val else i.val
  have ht : t≤k+1 := by dsimp only [t];split <;> omega
  have hEq:=eq_cap19 k i.val y.val (by omega) (by omega)
  have hLt : scalarCost .lt t y.val≤scanTariff19 (k+1) := by
    apply scalar_cap19 k .lt t y.val (by omega) (by omega)
    simp only [evalOp];split <;> omega
  have hSub : scalarCost .sub t 1≤scanTariff19 (k+1) := by
    apply scalar_cap19 k .sub t 1 (by omega) (by omega)
    simp only [evalOp];omega
  dsimp only [ownerQueryC19,ownerTariff19]
  change 30+scalarCost .eq i.val y.val+scalarCost .lt t y.val+scalarCost .sub t 1≤_
  omega

private theorem owner_value_cap19 {k : Nat} (x y i : Fin (k+1)) : (ownerQueryC19 x y i).1≤k+1 := by
  have hx:=x.isLt;have hi:=i.isLt
  simp only [ownerQueryC19,ownerNat19]
  split <;> split <;> omega

private theorem palette_cap19 {k : Nat} (p : PaletteWords19) (y i : Fin (k+1)) (a : Color) :
    (paletteQueryC19 p y i a).2≤scanTariff19 (k+1)+11 := by
  have hi:=i.isLt;have hy:=y.isLt
  have cost:=(colorGet_spec19 p.words a.val).2
  rw [p.length] at cost
  have eq:=eq_cap19 k i.val y.val (by omega) (by omega)
  dsimp only [paletteQueryC19]
  omega

private theorem cell_cap19 {k : Nat} (s : Flat19 (k+1)) (i j : Fin (k+1)) (a b : Color) :
    (physicalCellC19 s i j a b).2≤scanTariff19 (k+1)*(s.tables.length+5)+6 := by
  have hi:=i.isLt;have hj:=j.isLt;have ha:=a.isLt;have hb:=b.isLt
  have mi:=scalar_cap19 k .mul 3 i.val (by omega) (by omega) (by simp only [evalOp];omega)
  have ai:=scalar_cap19 k .add (3*i.val) a.val (by omega) (by omega) (by simp only [evalOp];omega)
  have mj:=scalar_cap19 k .mul 3 j.val (by omega) (by omega) (by simp only [evalOp];omega)
  have aj:=scalar_cap19 k .add (3*j.val) b.val (by omega) (by omega) (by simp only [evalOp];omega)
  have cost:=memC_bound (atomKey19 i a,atomKey19 j b) s.tables
  have scaled:=Nat.mul_le_mul_left (scanTariff19 (k+1)) cost
  dsimp only [physicalCellC19,tableQueryC19]
  nlinarith

def quotientUnit19 {k : Nat} (s : Flat19 (k+1)) : Nat :=
  scanTariff19 (k+1)*(s.domains.length+s.tables.length+20)+100

theorem quotientUnary_cost19 {k : Nat} (s : Flat19 (k+1)) (x y : Fin (k+1))
    (p : PaletteWords19) (u : Fin k) (a : Color) (i : Fin (k+1)) :
    (quotientUnaryC19 s x y p u a i).2≤quotientUnit19 s := by
  have o:=owner_cap19 x y i
  have oc:=owner_value_cap19 x y i
  have aCost:=palette_cap19 p y i a
  have qCost:=memC_bound (i,(paletteQueryC19 p y i a).1) s.domains
  have scaled:=Nat.mul_le_mul_left (scanTariff19 (k+1)) qCost
  have hu:=u.isLt
  have eq:=eq_cap19 k (ownerQueryC19 x y i).1 u.val (by omega) (by omega)
  unfold quotientUnaryC19 quotientUnit19
  dsimp only [domQueryC19]
  nlinarith

private theorem pair_cost19 {k : Nat} (s : Flat19 (k+1)) (x y : Fin (k+1))
    (p : PaletteWords19) (u v : Fin k) (a b : Color) (i j : Fin (k+1)) :
    (ownerQueryC19 x y i).2+(ownerQueryC19 x y j).2+
      (paletteQueryC19 p y i a).2+(paletteQueryC19 p y j b).2+
      (physicalCellC19 s i j (paletteQueryC19 p y i a).1 (paletteQueryC19 p y j b).1).2+
      scalarCost .eq (ownerQueryC19 x y i).1 u.val+scalarCost .eq (ownerQueryC19 x y j).1 v.val+10
      ≤quotientUnit19 s := by
  have oi:=owner_cap19 x y i;have oj:=owner_cap19 x y j
  have ci:=owner_value_cap19 x y i;have cj:=owner_value_cap19 x y j
  have ai:=palette_cap19 p y i a;have aj:=palette_cap19 p y j b
  have cell:=cell_cap19 s i j (paletteQueryC19 p y i a).1 (paletteQueryC19 p y j b).1
  have hu:=u.isLt;have hv:=v.isLt
  have ei:=eq_cap19 k (ownerQueryC19 x y i).1 u.val (by omega) (by omega)
  have ej:=eq_cap19 k (ownerQueryC19 x y j).1 v.val (by omega) (by omega)
  unfold quotientUnit19
  nlinarith

theorem quotientInternal_cost19 {k : Nat} (s : Flat19 (k+1)) (x y : Fin (k+1))
    (p : PaletteWords19) (u : Fin k) (a : Color) (ij : Fin (k+1)×Fin (k+1)) :
    (quotientInternalC19 s x y p u a ij).2≤quotientUnit19 s :=
  pair_cost19 s x y p u u a a ij.1 ij.2

theorem quotientExternal_cost19 {k : Nat} (s : Flat19 (k+1)) (x y : Fin (k+1))
    (p : PaletteWords19) (m : ClosureMove k) (ij : Fin (k+1)×Fin (k+1)) :
    (quotientExternalC19 s x y p m ij).2≤quotientUnit19 s :=
  pair_cost19 s x y p m.1 m.2.2.1 m.2.1 m.2.2.2 ij.1 ij.2

def quotientDomainFee19 {k : Nat} (s : Flat19 (k+1)) : Nat :=
  ((k+1)+(k+1)*(k+1))*(quotientUnit19 s+2)+8

def quotientForbiddenFee19 {k : Nat} (s : Flat19 (k+1)) : Nat :=
  ((k+1)*(k+1))*(quotientUnit19 s+2)+scanTariff19 (k+1)+7

theorem quotientDomain_cost19 {k : Nat} (s : Flat19 (k+1)) (x y : Fin (k+1))
    (p : PaletteWords19) (ua : Fin k×Color) :
    (quotientDomainC19 s x y p ua).2≤quotientDomainFee19 s := by
  have unary:=Costed.allM_bound (quotientUnaryC19 s x y p ua.1 ua.2) (List.finRange (k+1))
    (quotientUnit19 s) (fun i _ => quotientUnary_cost19 s x y p ua.1 ua.2 i)
  have internal:=Costed.allM_bound (quotientInternalC19 s x y p ua.1 ua.2)
    ((List.finRange (k+1)).product (List.finRange (k+1))) (quotientUnit19 s)
    (fun ij _ => quotientInternal_cost19 s x y p ua.1 ua.2 ij)
  have plen : ((List.finRange (k+1)).product (List.finRange (k+1))).length=(k+1)*(k+1) := by
    change ((List.finRange (k+1)) ×ˢ (List.finRange (k+1))).length=_
    simp only [List.length_product,List.length_finRange]
  rw [plen] at internal
  simp only [List.length_finRange] at unary
  dsimp only [quotientDomainC19,quotientDomainFee19]
  nlinarith

theorem quotientForbidden_cost19 {k : Nat} (s : Flat19 (k+1)) (x y : Fin (k+1))
    (p : PaletteWords19) (m : ClosureMove k) :
    (quotientForbiddenC19 s x y p m).2≤quotientForbiddenFee19 s := by
  have all:=Costed.allM_bound (quotientExternalC19 s x y p m)
    ((List.finRange (k+1)).product (List.finRange (k+1))) (quotientUnit19 s)
    (fun ij _ => quotientExternal_cost19 s x y p m ij)
  have plen : ((List.finRange (k+1)).product (List.finRange (k+1))).length=(k+1)*(k+1) := by
    change ((List.finRange (k+1)) ×ˢ (List.finRange (k+1))).length=_
    simp only [List.length_product,List.length_finRange]
  rw [plen] at all
  have hu:=m.1.isLt;have hv:=m.2.2.1.isLt
  have eq:=eq_cap19 k m.1.val m.2.2.1.val (by omega) (by omega)
  dsimp only [quotientForbiddenC19,quotientForbiddenFee19]
  omega

theorem quotientKey_cost19 {k : Nat} (m : ClosureMove k) :
    (quotientKeyC19 m).2≤4*scanTariff19 (k+1)+6 := by
  have hi:=m.1.isLt;have hj:=m.2.2.1.isLt;have ha:=m.2.1.isLt;have hb:=m.2.2.2.isLt
  have mi:=scalar_cap19 k .mul 3 m.1.val (by omega) (by omega) (by simp only [evalOp];omega)
  have ai:=scalar_cap19 k .add (3*m.1.val) m.2.1.val (by omega) (by omega) (by simp only [evalOp];omega)
  have mj:=scalar_cap19 k .mul 3 m.2.2.1.val (by omega) (by omega) (by simp only [evalOp];omega)
  have aj:=scalar_cap19 k .add (3*m.2.2.1.val) m.2.2.2.val (by omega) (by omega) (by simp only [evalOp];omega)
  unfold quotientKeyC19
  omega

theorem quotient_cost19 {k : Nat} (s : Flat19 (k+1)) (x y : Fin (k+1)) (ne : x≠y)
    (p : PaletteWords19) (hl : s.domains.length≤3*(k+1)) (ht : s.tables.length≤9*(k+1)*(k+1)) :
    (quotientC19 s x y ne p).2≤1000000000*(k+4)^10 := by
  have domains:=Costed.filterM_bound (quotientDomainC19 s x y p) (Exec.atoms k) (quotientDomainFee19 s)
    (fun ua _ => quotientDomain_cost19 s x y p ua)
  have selected:=Costed.filterM_bound (quotientForbiddenC19 s x y p) (closureMoves k) (quotientForbiddenFee19 s)
    (fun m _ => quotientForbidden_cost19 s x y p m)
  let xs:=(Costed.filterM (quotientForbiddenC19 s x y p) (closureMoves k)).1
  have emitted:=Costed.mapM_bound quotientKeyC19 xs (4*scanTariff19 (k+1)+6)
    (fun m _ => quotientKey_cost19 m)
  have xsBound : xs.length≤9*k*k := by
    dsimp only [xs]
    rw [Costed.filterM_value]
    exact (List.length_filter_le _ _).trans (by rw [closureMoves_length])
  have emittedBound:=emitted.trans (by nlinarith : xs.length*(4*scanTariff19 (k+1)+6+3)+1≤(9*k*k)*(4*scanTariff19 (k+1)+9)+1)
  simp only [Exec.atoms_length,closureMoves_length] at domains selected
  have unitBound : quotientUnit19 s≤scanTariff19 (k+1)*(3*(k+1)+9*(k+1)*(k+1)+20)+100 := by
    unfold quotientUnit19
    have paid:=Nat.mul_le_mul_left (scanTariff19 (k+1)) (show s.domains.length+s.tables.length+20≤3*(k+1)+9*(k+1)*(k+1)+20 by omega)
    omega
  have domainPaid:=Nat.mul_le_mul_left (3*k) (Nat.add_le_add_right
    (Nat.add_le_add_right (Nat.mul_le_mul_left ((k+1)+(k+1)*(k+1)) (Nat.add_le_add_right unitBound 2)) 8) 4)
  have tablePaid:=Nat.mul_le_mul_left (9*k*k) (Nat.add_le_add_right
    (Nat.add_le_add_right (Nat.add_le_add_right (Nat.mul_le_mul_left ((k+1)*(k+1)) (Nat.add_le_add_right unitBound 2)) (scanTariff19 (k+1))) 7) 4)
  change (quotientDomainsC19 s x y p).2+(quotientTablesC19 s x y p).2+100*(k+4)^3≤_
  unfold quotientDomainsC19 quotientTablesC19
  change _+(_+(Costed.mapM quotientKeyC19 xs).2+4)+_≤_
  unfold quotientDomainFee19 at domains
  unfold quotientForbiddenFee19 at selected
  have numerical : (3*k)*(((k+1)+(k+1)*(k+1))*(scanTariff19 (k+1)*(3*(k+1)+9*(k+1)*(k+1)+20)+100+2)+8+4)+1+
      ((9*k*k)*(((k+1)*(k+1))*(scanTariff19 (k+1)*(3*(k+1)+9*(k+1)*(k+1)+20)+100+2)+scanTariff19 (k+1)+7+4)+1+
       ((9*k*k)*(4*scanTariff19 (k+1)+9)+1)+4)+100*(k+4)^3≤1000000000*(k+4)^10 := by
    unfold scanTariff19
    ring_nf
    omega
  omega

theorem merge_cost19 {k : Nat} (s : Flat19 (k+1)) (x y : Fin (k+1)) (ne : x≠y)
    (p : PaletteWords19) (hl : s.domains.length≤3*(k+1)) (ht : s.tables.length≤9*(k+1)*(k+1)) :
    (mergeC19 s x y ne p).2≤1000100000*(k+4)^10 := by
  have built:=quotient_cost19 s x y ne p hl ht
  have shape:=quotient_shape19 s x y ne p
  have closed:=close_polynomial19 (quotientC19 s x y ne p).1 shape.1 shape.2.1
  have growth : 100000*(k+3)^5+4≤100000*(k+4)^10 := by ring_nf;omega
  change (quotientC19 s x y ne p).2+(closeC19 (quotientC19 s x y ne p).1).2+4≤_
  nlinarith

end SmallDiameterColoring.D3C65.Gain.Physical19
