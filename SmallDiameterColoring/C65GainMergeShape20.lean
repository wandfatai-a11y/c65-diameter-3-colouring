import SmallDiameterColoring.C65GainMergeBound20

namespace SmallDiameterColoring.D3C65.Gain.Physical20
open Exec Physical19
set_option maxRecDepth 10000
set_option maxHeartbeats 1000000

theorem closeRaw_domains_sublist20 {n : Nat} (s : Flat19 n) :
    (closeRawC19 s).1.domains.Sublist s.domains := by
  rw [closeRawC19]
  split
  · exact List.Sublist.refl _
  · rename_i m found
    have recurse:=closeRaw_domains_sublist20 (eraseC19 s m.2.2.1 m.2.2.2).1
    apply recurse.trans
    rw [(erase_result19 s _ _).1]
    exact List.filter_sublist
termination_by s.domains.length
decreasing_by
  all_goals
    rw [(erase_result19 _ _ _).1]
    apply erase_decreases
    apply (decode_dom19 _ _ _).mp
    apply (findClosureMove_some _ _ ?_).2.1
    unfold findClosureMove
    rw [←find_result19]
    assumption

theorem close_domains_sublist20 {n : Nat} (s : Flat19 n) :
    (closeC19 s).1.domains.Sublist s.domains := by
  have normalize : (normalizeC19 s).1.domains.Sublist s.domains := by
    change (normalizeDomainsC19 s s.domains).1.Sublist s.domains
    rw [normalizeDomains_result19]
    exact List.filter_sublist
  exact (closeRaw_domains_sublist20 (normalizeC19 s).1).trans normalize

theorem merge_physical_shape20 {k : Nat} (s : Flat19 (k+1)) (x y : Fin (k+1)) (ne : x≠y) (p : PaletteWords19) :
    (mergeC19 s x y ne p).1.domains.length≤3*k ∧
    (mergeC19 s x y ne p).1.tables.length≤9*k*k ∧
    ∀z∈(mergeC19 s x y ne p).1.tables,z.1≤3*k+3 ∧ z.2≤3*k+3 := by
  have raw:=quotient_shape19 s x y ne p
  have shorter:=(close_domains_sublist20 (quotientC19 s x y ne p).1).length_le
  change (closeC19 (quotientC19 s x y ne p).1).1.domains.length≤3*k ∧ _
  refine ⟨shorter.trans raw.1,?_⟩
  change (closeC19 (quotientC19 s x y ne p).1).1.tables.length≤9*k*k ∧
    ∀z∈(closeC19 (quotientC19 s x y ne p).1).1.tables,z.1≤3*k+3 ∧ z.2≤3*k+3
  rw [close_tables19]
  exact raw.2

theorem merge_physical_nodup20 {k : Nat} (s : Flat19 (k+1)) (x y : Fin (k+1)) (ne : x≠y) (p : PaletteWords19) :
    (mergeC19 s x y ne p).1.domains.Nodup := by
  have raw : (quotientC19 s x y ne p).1.domains.Nodup := by
    change (quotientDomainsC19 s x y p).1.Nodup
    rw [quotientDomains_source19 s x y ne p]
    exact encodedState_nodup _
  exact raw.sublist (close_domains_sublist20 (quotientC19 s x y ne p).1)

end SmallDiameterColoring.D3C65.Gain.Physical20
