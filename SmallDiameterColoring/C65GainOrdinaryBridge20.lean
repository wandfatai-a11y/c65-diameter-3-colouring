import SmallDiameterColoring.C65GainMergeShape20

namespace SmallDiameterColoring.D3C65.Gain.Physical20
open Exec Physical19 FiniteQuotient18 SmallDiameterColoring.C65.Geometry17
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

def ordinaryLists20 {n : Nat} (s : State n) (u : Fin n) : Finset Color :=
  Finset.univ.filter (fun c => decide (sem s u c))

theorem ordinary_lists_mem20 {n : Nat} (s : State n) (u : Fin n) (c : Color) :
    c∈ordinaryLists20 s u ↔ sem s u c := by simp [ordinaryLists20]

theorem ordinary_table_mem20 {n : Nat} (G : EGraph n) (L : Fin n→Finset Color)
    (u v : Fin n) (a b : Color) :
    (a,b)∈(ordinary G.graph L).forbidden u v ↔ G.graph.Adj u v ∧ a=b := by
  by_cases edge:G.graph.Adj u v <;> simp [ordinary,edge,identityTable_mem]

def identityPaletteData20 : PaletteWords19 :=
  ⟨[0,1,2],rfl,Equiv.refl Color,by intro a;fin_cases a <;> rfl⟩

theorem merge_palettes_identity20 {k : Nat} (y : Fin (k+1)) :
    Phase18.mergePalettes18 y identityPaletteData20.spec=fun _ => Equiv.refl Color := by
  funext u
  unfold Phase18.mergePalettes18
  split <;> rfl

/-- Exact instance equality is proved before using the physical representation.
Independence of the merged fibre is essential for the unary part. -/
theorem quotient_ordinary_identity20 {k : Nat} (G : EGraph (k+1)) (s : State (k+1))
    (x y : Fin (k+1)) (ne : x≠y) (nonadj : ¬G.graph.Adj x y) :
    quotient (ordinary G.graph (ordinaryLists20 s)) (owner18 x y ne)
      (Phase18.mergePalettes18 y identityPaletteData20.spec)=
    ordinary (quotientGraph18 G x y ne).graph (ordinaryLists20 (quotientState18 s x y ne)) := by
  have independent:=owner_legal18 G x y ne nonadj
  rw [merge_palettes_identity20]
  apply Storage18.instance_fields_ext18
  · funext u
    ext a
    change a∈quotientDom (ordinary G.graph (ordinaryLists20 s)) (owner18 x y ne)
      (fun _ => Equiv.refl Color) u ↔ a∈ordinaryLists20 (quotientState18 s x y ne) u
    rw [ordinary_lists_mem20,quotient_sem18]
    simp only [quotientDom,Finset.mem_filter,Finset.mem_univ,true_and,Equiv.refl_apply,ordinary]
    constructor
    · intro h i hi
      exact (ordinary_lists_mem20 s i a).mp (h.1 i hi)
    · intro h
      refine ⟨fun i hi => (ordinary_lists_mem20 s i a).mpr (h i hi),?_⟩
      intro i j hi hj bad
      by_cases edge:G.graph.Adj i j
      · exact independent i j edge (hi.trans hj.symm)
      · simpa only [if_neg edge,Finset.not_mem_empty] using bad
  · funext u v
    ext ab
    rcases ab with ⟨a,b⟩
    change (a,b)∈quotientTable (ordinary G.graph (ordinaryLists20 s)) (owner18 x y ne)
      (fun _ => Equiv.refl Color) u v ↔ _
    rw [quotientTable_mem,ordinary_table_mem20]
    simp only [Equiv.refl_apply,ordinary_table_mem20]
    change (u≠v ∧ ∃i j,owner18 x y ne i=u ∧ owner18 x y ne j=v ∧ (G.graph.Adj i j ∧ a=b)) ↔
      ((u,v)∈(quotientGraph18 G x y ne).edges ∧ a=b)
    change _ ↔ ((u,v)∈quotientEdges18 G x y ne ∧ a=b)
    rw [edges_member18]
    constructor
    · rintro ⟨neq,i,j,hi,hj,edge,same⟩
      exact ⟨⟨neq,i,j,hi,hj,edge⟩,same⟩
    · rintro ⟨⟨neq,i,j,hi,hj,edge⟩,same⟩
      exact ⟨neq,i,j,hi,hj,edge,same⟩

-- This is a data specification. Its construction is not claimed to be free:
-- the paid graph-to-table embedding program is a separate obligation.
def ordinaryFlat20 {n : Nat} (G : EGraph n) (s : State n) : Flat19 n where
  domains:=s
  tables:=explicitTables19 (ordinary G.graph (ordinaryLists20 s))
  transpose:=by
    intro u v a b
    rw [explicitTables_mem19,explicitTables_mem19]
    exact (ordinary G.graph (ordinaryLists20 s)).transpose u v a b

theorem decode_ordinary_flat20 {n : Nat} (G : EGraph n) (s : State n) :
    decode19 (ordinaryFlat20 G s)=ordinary G.graph (ordinaryLists20 s) := by
  apply Storage18.instance_fields_ext18
  · funext u
    ext c
    rw [decode_dom19]
    exact (ordinary_lists_mem20 s u c).symm
  · funext u v
    ext ab
    rw [decode_table19]
    exact explicitTables_mem19 _ _ _ _ _

theorem ordinary_raw_domains20 {k : Nat} (G : EGraph (k+1)) (s : State (k+1))
    (x y : Fin (k+1)) (ne : x≠y) (nonadj : ¬G.graph.Adj x y) :
    (quotientC19 (ordinaryFlat20 G s) x y ne identityPaletteData20).1.domains=quotientState18 s x y ne := by
  change (quotientDomainsC19 (ordinaryFlat20 G s) x y identityPaletteData20).1=_
  rw [quotientDomains_source19,decode_ordinary_flat20,quotient_ordinary_identity20 G s x y ne nonadj]
  change Exec.encode (fun u c => decide (c∈ordinaryLists20 (quotientState18 s x y ne) u))=
    Exec.encode (fun u c => decide (quotientList18 s x y ne u c))
  apply congrArg Exec.encode
  funext u c
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq]
  exact (ordinary_lists_mem20 _ _ _).trans (quotient_sem18 s x y ne u c)

theorem ordinary_raw_shadow_edges20 {k : Nat} (G : EGraph (k+1)) (s : State (k+1))
    (x y : Fin (k+1)) (ne : x≠y) (nonadj : ¬G.graph.Adj x y) :
    (shadowGraph20 (quotientC19 (ordinaryFlat20 G s) x y ne identityPaletteData20).1).edges=
      quotientEdges18 G x y ne := by
  have adj (u v : Fin k) : strongAdjacency20 (quotientC19 (ordinaryFlat20 G s) x y ne identityPaletteData20).1 u v=
      decide (adjacency18 G x y ne u v) := by
    apply Bool.eq_iff_iff.mpr
    rw [strong_adjacency_spec20,quotient_source19,decode_ordinary_flat20,quotient_ordinary_identity20 G s x y ne nonadj]
    simp only [decide_eq_true_eq]
    exact (ordinary_shadow (quotientGraph18 G x y ne).graph _ u v).trans (edges_member18 G x y ne u v)
  change shadowEdges20 _=_
  rw [shadow_edges_canonical20]
  simp only [adj,allPairs,List.product,List.filter_flatMap,List.filter_map,quotientEdges18,Function.comp_def]

end SmallDiameterColoring.D3C65.Gain.Physical20
