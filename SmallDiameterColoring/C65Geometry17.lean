import SmallDiameterColoring.D3PairAvailability12
import Mathlib.Data.List.ProdSigma

namespace SmallDiameterColoring.C65.Geometry17
open Exec D3

structure Route (n : Nat) where
  v : Fin n
  a : Fin n
  b : Fin n
  w : Fin n
deriving DecidableEq

def vertices {n : Nat} (p : Route n) : List (Fin n) := [p.v,p.a,p.b,p.w]

def Valid {n : Nat} (J : EGraph n) (s : State n) (p : Route n) : Prop :=
  Ternary s p.v ∧ Ternary s p.a ∧ Ternary s p.b ∧ Ternary s p.w ∧
    J.graph.Adj p.v p.a ∧ J.graph.Adj p.a p.b ∧ J.graph.Adj p.b p.w ∧
    (vertices p).Nodup

def reverse {n : Nat} (p : Route n) : Route n := ⟨p.w,p.b,p.a,p.v⟩

theorem reverse_valid {n : Nat} (J : EGraph n) (s : State n) (p : Route n)
    (h : Valid J s p) : Valid J s (reverse p) := by
  obtain ⟨hv,ha,hb,hw,hva,hab, hbw,hn⟩ := h
  refine ⟨hw,hb,ha,hv,J.symm hbw,J.symm hab,J.symm hva,?_⟩
  have rev : (vertices p).reverse.Nodup := List.nodup_reverse.mpr hn
  simpa only [vertices,reverse,List.reverse_cons,List.reverse_nil,List.nil_append,
    List.singleton_append,List.cons_append] using rev

def orient {n : Nat} (J : EGraph n) (s : State n) (p : Route n) : Route n :=
  if degreeU J s p.b ≤ degreeU J s p.a then p else reverse p

theorem orient_valid {n : Nat} (J : EGraph n) (s : State n) (p : Route n)
    (h : Valid J s p) : Valid J s (orient J s p) := by
  unfold orient; split
  · exact h
  · exact reverse_valid J s p h

theorem orient_degree {n : Nat} (J : EGraph n) (s : State n) (p : Route n) :
    degreeU J s (orient J s p).b ≤ degreeU J s (orient J s p).a := by
  unfold orient; split
  · assumption
  · simp only [reverse]; omega

theorem valid_first_degree_two {n : Nat} (J : EGraph n) (s : State n) (p : Route n)
    (hp : Valid J s p) : 2≤degreeU J s p.a := by
  have hv := (mem_neighborsU J s p.a p.v).mpr ⟨J.symm hp.2.2.2.2.1,hp.1⟩
  have hb := (mem_neighborsU J s p.a p.b).mpr ⟨hp.2.2.2.2.2.1,hp.2.2.1⟩
  have hne : p.v≠p.b := by
    have hn := (List.nodup_cons.mp hp.2.2.2.2.2.2.2).1
    intro h
    exact hn (by simp [vertices,h])
  have hs : ({p.v,p.b} : Finset (Fin n))⊆(neighborsU J s p.a).toFinset := by
    intro x hx
    rcases Finset.mem_insert.mp hx with hx | hx
    · subst x; exact List.mem_toFinset.mpr hv
    · have hx' := Finset.mem_singleton.mp hx
      subst x; exact List.mem_toFinset.mpr hb
  have card := (Finset.card_le_card hs).trans (List.toFinset_card_le _)
  have hc : ({p.v,p.b} : Finset (Fin n)).card=2 := by simp [hne]
  rw [hc,neighborsU_length] at card
  exact card

theorem valid_second_degree_two {n : Nat} (J : EGraph n) (s : State n) (p : Route n)
    (hp : Valid J s p) : 2≤degreeU J s p.b :=
  valid_first_degree_two J s (reverse p) (reverse_valid J s p hp)

def allPairs (n : Nat) : List (Fin n × Fin n) :=
  (List.finRange n).product (List.finRange n)

theorem allPairs_mem {n : Nat} (e : Fin n × Fin n) : e∈allPairs n := by
  rcases e with ⟨a,b⟩
  change (a,b)∈(List.finRange n) ×ˢ (List.finRange n)
  simp [List.mem_product,List.mem_ofFn]

theorem allPairs_nodup (n : Nat) : (allPairs n).Nodup :=
  (finRange_nodup n).product (finRange_nodup n)

theorem allPairs_length (n : Nat) : (allPairs n).length=n*n := by
  change ((List.finRange n) ×ˢ (List.finRange n)).length=n*n
  simp [List.length_product]

def interiorOK {n : Nat} (J : EGraph n) (s : State n) (e ab : Fin n × Fin n) : Bool :=
  decide (Ternary s ab.1 ∧ Ternary s ab.2 ∧ J.graph.Adj e.1 ab.1 ∧
    J.graph.Adj ab.1 ab.2 ∧ J.graph.Adj ab.2 e.2)

def rawChoice {n : Nat} (J : EGraph n) (s : State n) (e : Fin n × Fin n) : Route n :=
  let ab := ((allPairs n).find? (interiorOK J s e)).getD e
  ⟨e.1,ab.1,ab.2,e.2⟩

theorem chosen_interiors {n : Nat} (J : EGraph n) (s : State n) (e : Fin n × Fin n)
    (he : ExactThreeH J s e.1 e.2) :
    Ternary s (rawChoice J s e).a ∧ Ternary s (rawChoice J s e).b ∧
      J.graph.Adj e.1 (rawChoice J s e).a ∧
      J.graph.Adj (rawChoice J s e).a (rawChoice J s e).b ∧
      J.graph.Adj (rawChoice J s e).b e.2 := by
  obtain ⟨_,a,b,ha,hb,hva,hab,hbw⟩ := he
  have existsSome : ∃ ab, (allPairs n).find? (interiorOK J s e)=some ab := by
    cases hf : (allPairs n).find? (interiorOK J s e) with
    | some ab => exact ⟨ab,rfl⟩
    | none =>
      have hn := List.find?_eq_none.mp hf (a,b) (allPairs_mem _)
      have hy : interiorOK J s e (a,b)=true := by
        simp only [interiorOK,decide_eq_true_eq]
        exact ⟨ha,hb,hva,hab,hbw⟩
      exact False.elim (hn hy)
  obtain ⟨ab,hf⟩ := existsSome
  have hvalid := List.find?_some hf
  simpa only [rawChoice,hf,Option.getD_some,interiorOK,decide_eq_true_eq] using hvalid

theorem rawChoice_valid {n : Nat} (J : EGraph n) (s : State n) (e : Fin n × Fin n)
    (hv : Ternary s e.1) (hw : Ternary s e.2)
    (he : ExactThreeH J s e.1 e.2) : Valid J s (rawChoice J s e) := by
  obtain ⟨ha,hb,hva,hab,hbw⟩ := chosen_interiors J s e he
  have hne : e.1≠e.2 := by intro h; exact he.1 (Or.inl h.symm)
  have hva' : e.1≠(rawChoice J s e).a := by
    intro h; exact J.irrefl e.1 (h ▸ hva)
  have hab' : (rawChoice J s e).a≠(rawChoice J s e).b := by
    intro h; exact J.irrefl _ (h ▸ hab)
  have hbw' : (rawChoice J s e).b≠e.2 := by
    intro h; exact J.irrefl _ (h ▸ hbw)
  have hvb' : e.1≠(rawChoice J s e).b := by
    intro h
    exact he.1 (Or.inr (Or.inl (h ▸ hbw)))
  have haw' : (rawChoice J s e).a≠e.2 := by
    intro h
    exact he.1 (Or.inr (Or.inl (h ▸ hva)))
  refine ⟨hv,ha,hb,hw,hva,hab,hbw,?_⟩
  simp only [vertices,rawChoice,List.nodup_cons,List.mem_cons,List.mem_singleton,
    List.not_mem_nil,List.nodup_nil,not_false_eq_true,and_true,not_or]
  exact ⟨⟨hva',hvb',hne⟩,⟨hab',haw'⟩,hbw'⟩

def canonicalPairs {n : Nat} (J : EGraph n) (s : State n) : List (Fin n × Fin n) :=
  (allPairs n).filter fun e => decide
    (Ternary s e.1 ∧ Ternary s e.2 ∧ e.1<e.2 ∧ ExactThreeH J s e.1 e.2)

theorem canonicalPairs_mem {n : Nat} (J : EGraph n) (s : State n) (e : Fin n × Fin n) :
    e∈canonicalPairs J s ↔ Ternary s e.1 ∧ Ternary s e.2 ∧
      e.1<e.2 ∧ ExactThreeH J s e.1 e.2 := by
  simp [canonicalPairs,allPairs_mem]

theorem canonicalPairs_nodup {n : Nat} (J : EGraph n) (s : State n) :
    (canonicalPairs J s).Nodup := (allPairs_nodup n).filter _

def orientedChoice {n : Nat} (J : EGraph n) (s : State n) (e : Fin n × Fin n) : Route n :=
  orient J s (rawChoice J s e)

def endKey {n : Nat} (p : Route n) : Fin n × Fin n :=
  if p.v<p.w then (p.v,p.w) else (p.w,p.v)

theorem orientedChoice_key {n : Nat} (J : EGraph n) (s : State n) (e : Fin n × Fin n)
    (he : e.1<e.2) : endKey (orientedChoice J s e)=e := by
  unfold orientedChoice orient
  split
  · simpa only [endKey,rawChoice,he,if_pos] using Prod.eta e
  · have hn : ¬e.2<e.1 := not_lt_of_ge he.le
    simpa only [endKey,reverse,rawChoice,hn,if_false] using Prod.eta e

def selectedPaths {n : Nat} (J : EGraph n) (s : State n) : List (Route n) :=
  (canonicalPairs J s).map (orientedChoice J s)

theorem selected_end_keys {n : Nat} (J : EGraph n) (s : State n) :
    (selectedPaths J s).map endKey=canonicalPairs J s := by
  rw [selectedPaths,List.map_map]
  conv_rhs => rw [←List.map_id (canonicalPairs J s)]
  apply List.map_congr_left
  intro e he
  exact orientedChoice_key J s e ((canonicalPairs_mem J s e).mp he).2.2.1

theorem selected_no_duplicate_endpoints {n : Nat} (J : EGraph n) (s : State n) :
    ((selectedPaths J s).map endKey).Nodup := by
  rw [selected_end_keys]
  exact canonicalPairs_nodup J s

theorem selected_valid {n : Nat} (J : EGraph n) (s : State n) (p : Route n)
    (hp : p∈selectedPaths J s) : Valid J s p := by
  obtain ⟨e,he,rfl⟩ := List.mem_map.mp hp
  obtain ⟨hv,hw,_,hex⟩ := (canonicalPairs_mem J s e).mp he
  exact orient_valid J s _ (rawChoice_valid J s e hv hw hex)

theorem selected_orientation {n : Nat} (J : EGraph n) (s : State n) (p : Route n)
    (hp : p∈selectedPaths J s) : degreeU J s p.b≤degreeU J s p.a := by
  obtain ⟨e,_,rfl⟩ := List.mem_map.mp hp
  exact orient_degree J s _

theorem selected_endpoint_injective {n : Nat} (J : EGraph n) (s : State n)
    (p q : Route n) (hp : p∈selectedPaths J s) (hq : q∈selectedPaths J s)
    (hv : p.v=q.v) (hw : p.w=q.w) : p=q := by
  apply List.inj_on_of_nodup_map (selected_no_duplicate_endpoints J s) hp hq
  simp only [endKey,hv,hw]

theorem selected_count {n : Nat} (J : EGraph n) (s : State n) :
    (selectedPaths J s).length=(canonicalPairs J s).toFinset.card := by
  rw [selectedPaths,List.length_map,List.toFinset_card_of_nodup (canonicalPairs_nodup J s)]

theorem ordered_pairs_twice {n : Nat} (J : EGraph n) (s : State n) :
    (relationPairs s (ExactThreeH J s)).card≤2*(selectedPaths J s).length := by
  let K := (canonicalPairs J s).toFinset
  have subset : relationPairs s (ExactThreeH J s)⊆K∪K.image Prod.swap := by
    intro e he
    obtain ⟨_,hv,hw,hex⟩ := Finset.mem_filter.mp he
    have hne : e.1≠e.2 := by intro h; exact hex.1 (Or.inl h.symm)
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · apply Finset.mem_union_left
      exact List.mem_toFinset.mpr ((canonicalPairs_mem J s e).mpr ⟨hv,hw,hlt,hex⟩)
    · apply Finset.mem_union_right
      exact Finset.mem_image.mpr ⟨e.swap,List.mem_toFinset.mpr
        ((canonicalPairs_mem J s e.swap).mpr ⟨hw,hv,hgt,exactThreeH_reverse J s _ _ hex⟩),by simp⟩
  have union := (Finset.card_le_card subset).trans (Finset.card_union_le _ _)
  have image := Finset.card_image_le (s := K) (f := Prod.swap)
  have count := selected_count J s
  change (selectedPaths J s).length=K.card at count
  omega

theorem quiet_selected_abundance {n : Nat} (J G : EGraph n)
    (hJG : RoutingSubgraph J G) (s : State n) (hs : Saturated G s) (hr : reject s=false)
    (D E : Nat) (hD : 0<D)
    (h1 : ∀ v, Binary s v ∨ Ternary s v → degreeU J s v<D)
    (h2 : NoB2 J s E) (h3 : ∀ v, Ternary s v → dest3Count J s v<E)
    (hd : DiameterAtMostThree (simpleOf J)) (small : 4*(1+D*D+E+D*E)≤mu s) :
    mu s*mu s≤4*(selectedPaths J s).length := by
  have old := variants_AB_from_diameter J G hJG s hs hr D E hD h1 h2 h3 hd
  have chosen := ordered_pairs_twice J s
  have paid := Nat.mul_le_mul_left (mu s) small
  nlinarith

theorem selected_length_bound {n : Nat} (J : EGraph n) (s : State n) :
    (selectedPaths J s).length≤n*n := by
  have bound := List.length_filter_le (fun e : Fin n × Fin n => decide
    (Ternary s e.1 ∧ Ternary s e.2 ∧ e.1<e.2 ∧ ExactThreeH J s e.1 e.2)) (allPairs n)
  simpa only [selectedPaths,List.length_map,canonicalPairs,allPairs_length] using bound

theorem selected_ternary_bound {n : Nat} (J : EGraph n) (s : State n) :
    (selectedPaths J s).length≤mu s*mu s := by
  rw [selected_count]
  have subset : (canonicalPairs J s).toFinset⊆relationPairs s (fun _ _ => True) := by
    intro e he
    obtain ⟨hv,hw,_,_⟩ := (canonicalPairs_mem J s e).mp (List.mem_toFinset.mp he)
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hv,hw,True.intro⟩
  exact (Finset.card_le_card subset).trans (all_ternary_pairs_card s).le

end SmallDiameterColoring.C65.Geometry17
