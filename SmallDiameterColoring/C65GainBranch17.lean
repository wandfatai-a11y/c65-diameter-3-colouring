import SmallDiameterColoring.C65GainQuotient17

namespace SmallDiameterColoring.D3C65.Gain

def relationOfCommon (gx gy : Palette) : Palette := gx.trans gy.symm

theorem relationOfCommon_apply (gx gy : Palette) (s : Color) :
    gy (relationOfCommon gx gy s)=gx s := by simp [relationOfCommon]

theorem unequal_branch_two_exclusions (gx gy : Palette) (s t : Color)
    (h : t≠relationOfCommon gx gy s) : gx s≠gy t := by
  intro bad
  apply h
  apply gy.injective
  simpa only [relationOfCommon_apply] using bad.symm

def unequalPairs (h : Palette) : Finset (Color × Color) :=
  Finset.univ.filter (fun st => st.2≠h st.1)

theorem unequalPairs_exact (h : Palette) (s t : Color) :
    (s,t)∈unequalPairs h ↔ t≠h s := by simp [unequalPairs]

theorem unequalPairs_card (h : Palette) : (unequalPairs h).card=6 := by
  have hex : unequalPairs h=Finset.univ.biUnion (fun s : Color =>
      (Finset.univ.erase (h s)).image (fun t => (s,t))) := by
    ext ⟨s,t⟩
    simp only [unequalPairs_exact,Finset.mem_biUnion,Finset.mem_univ,true_and,
      Finset.mem_image,Finset.mem_erase]
    constructor
    · intro ht; exact ⟨s,t,⟨ht,True.intro⟩,rfl⟩
    · rintro ⟨s',t',⟨ht,_⟩,hst⟩
      cases hst
      exact ht
  rw [hex,Finset.card_biUnion]
  · have each : ∀s : Color,((Finset.univ.erase (h s)).image (fun t => (s,t))).card=2 := by
      intro s
      rw [Finset.card_image_of_injective _ (fun a b h => (Prod.mk.inj h).2)]
      simp
    simp only [each]
    decide
  · intro s hs t ht hst
    apply Finset.disjoint_left.mpr
    intro st h1 h2
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp h1
    obtain ⟨b,hb,he⟩ := Finset.mem_image.mp h2
    exact hst (Prod.mk.inj he).1.symm

theorem correspondence_branch_cover (h : Palette) (s t : Color) :
    t=h s ∨ (s,t)∈unequalPairs h := by
  rw [unequalPairs_exact]
  exact eq_or_ne t (h s)

def residualTwo {n : Nat} (I : Instance n) (x y a : Fin n) (s t : Color) : Finset Color :=
  (I.dom a).filter (fun c => (s,c)∉I.forbidden x a ∧ (t,c)∉I.forbidden y a)

theorem residualTwo_card_le_one {n : Nat} (I : Instance n) (x y a : Fin n)
    (gx gy : Palette) (hx : StrongWitness (I.forbidden x a) gx)
    (hy : StrongWitness (I.forbidden y a) gy) (s t : Color)
    (ht : t≠relationOfCommon gx gy s) : (residualTwo I x y a s t).card ≤ 1 := by
  have distinct := unequal_branch_two_exclusions gx gy s t ht
  have sub : residualTwo I x y a s t ⊆
      ((Finset.univ : Finset Color).erase (gx s)).erase (gy t) := by
    intro c hc
    have hr := (Finset.mem_filter.mp hc).2
    apply Finset.mem_erase.mpr
    refine ⟨?_,Finset.mem_erase.mpr ⟨?_,Finset.mem_univ _⟩⟩
    · intro he; exact hr.2 (he ▸ hy t)
    · intro he; exact hr.1 (he ▸ hx s)
  have bound : (((Finset.univ : Finset Color).erase (gx s)).erase (gy t)).card=1 := by
    rw [Finset.card_erase_of_mem (by simp [distinct.symm])]
    simp
  exact (Finset.card_le_card sub).trans (by omega)

theorem residualTwo_solution_kept {n : Nat} (I : Instance n) (x y a : Fin n)
    (s t : Color) (c : Fin n → Color) (hc : Models I c) (hx : c x=s) (hy : c y=t) :
    c a∈residualTwo I x y a s t := by
  apply Finset.mem_filter.mpr
  exact ⟨hc.1 a,by simpa only [hx] using hc.2 x a,by simpa only [hy] using hc.2 y a⟩

-- Concrete adjacent gain triangle. The x-y preferred gain is identity,
-- but the common-neighbour correspondence is swap(0,1), and its branch lives.
def swap01 : Palette := Equiv.swap 0 1

def matchingTable (g : Palette) : Table := Finset.univ.filter (fun ab => ab.2=g ab.1)

theorem matchingTable_mem (g : Palette) (a b : Color) :
    (a,b)∈matchingTable g ↔ b=g a := by simp [matchingTable]

theorem matchingTable_strong (g : Palette) : StrongWitness (matchingTable g) g := by
  intro a; simp [matchingTable]

def adjacentExample : Instance 3 where
  dom _ := Finset.univ
  forbidden u v := if u=v then ∅ else if (u=1 ∧ v=2) ∨ (u=2 ∧ v=1)
    then matchingTable swap01 else identityTable
  transpose := by
    intro u v a b
    fin_cases u <;> fin_cases v <;> fin_cases a <;> fin_cases b <;> decide

def exampleColor : Fin 3 → Color := ![0,1,2]

theorem adjacent_example_models : Models adjacentExample exampleColor := by decide

theorem adjacent_example_edge : (strongShadow adjacentExample).Adj 0 1 := by
  refine ⟨by decide,Equiv.refl Color,?_⟩
  simpa [adjacentExample] using identity_strong

theorem adjacent_example_correspondence :
    exampleColor 1=relationOfCommon (Equiv.refl Color) swap01 (exampleColor 0) := by decide

theorem adjacent_example_direct_gain_different :
    relationOfCommon (Equiv.refl Color) swap01≠Equiv.refl Color := by decide

theorem internal_loop_fixed_points (g : Palette) (a : Color) :
    (a,a)∈matchingTable g ↔ g a=a := by simp [matchingTable,eq_comm]

theorem table_card_at_most_nine (F : Table) : F.card ≤ 9 := by
  calc
    F.card ≤ Fintype.card (Color × Color) := Finset.card_le_univ _
    _ = 9 := by decide

end SmallDiameterColoring.D3C65.Gain
