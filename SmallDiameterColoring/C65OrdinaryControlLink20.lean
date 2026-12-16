import SmallDiameterColoring.C65CatalogTransport20

namespace SmallDiameterColoring.D3C65.OrdinaryControl20
open SIM14 SIM14.Catalog20
set_option maxRecDepth 12000
set_option maxHeartbeats 1000000

theorem lookup_key_mem20 (P : Program) (label : Nat) (body : Expr) (h:lookup P label=some body) :
    label∈P.map Prod.fst := by
  unfold lookup at h
  obtain ⟨entry,found,_⟩:=Option.map_eq_some_iff.mp h
  have member:=List.mem_of_find?_eq_some found
  have key:=List.find?_some found
  refine List.mem_map.mpr ⟨entry,member,?_⟩
  simpa only [beq_iff_eq] using key

theorem preserve_of_keys20 (P Q : Program)
    (keys:∀label∈P.map Prod.fst,lookup Q label=lookup P label) : PreservesLookup20 P Q := by
  intro label body found
  exact (keys label (lookup_key_mem20 P label body found)).trans found

end SmallDiameterColoring.D3C65.OrdinaryControl20
