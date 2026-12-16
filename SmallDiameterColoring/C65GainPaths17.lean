import SmallDiameterColoring.C65GainProgress17

namespace SmallDiameterColoring.D3C65.Gain

def transportedList (L : Finset Color) (f : Palette) : Finset Color := L.image f.symm

theorem transportedList_mem (L : Finset Color) (f : Palette) (a : Color) :
    a∈transportedList L f ↔ f a∈L := by
  constructor
  · rintro h
    obtain ⟨b,hb,h⟩ := Finset.mem_image.mp h
    simpa only [←h,Equiv.apply_symm_apply] using hb
  · intro h
    exact Finset.mem_image.mpr ⟨f a,h,by simp⟩

theorem transportedList_card (L : Finset Color) (f : Palette) :
    (transportedList L f).card=L.card :=
  Finset.card_image_of_injective _ f.symm.injective

theorem binary_path_palette_chain (A B : Finset Color) (f g : Palette)
    (ha : A.card=2) (hb : B.card=2) :
    ∃ c d e : Color,c≠d ∧ d≠e ∧
      (∀ a,a∈A ↔ a=f c ∨ a=f d) ∧ (∀ b,b∈B ↔ b=g d ∨ b=g e) := by
  have aa : (transportedList A f).card=2 := by rw [transportedList_card,ha]
  have bb : (transportedList B g).card=2 := by rw [transportedList_card,hb]
  obtain ⟨a,b,hab,heq⟩ := Finset.card_eq_two.mp aa
  obtain ⟨p,q,hpq,heq'⟩ := Finset.card_eq_two.mp bb
  obtain ⟨c,d,e,hcd,hde,hA,hB⟩ := D3.binary_pair_chain a b p q hab hpq
  have ha' : ∀ z,z∈transportedList A f ↔ z=c ∨ z=d := by
    intro z
    rw [heq]
    simpa using (hA z)
  have hb' : ∀ z,z∈transportedList B g ↔ z=d ∨ z=e := by
    intro z
    rw [heq']
    simpa using (hB z)
  refine ⟨c,d,e,hcd,hde,?_,?_⟩
  · intro z
    have t := ha' (f.symm z)
    rw [transportedList_mem] at t
    simpa only [Equiv.apply_symm_apply,Equiv.symm_apply_eq] using t
  · intro z
    have t := hb' (g.symm z)
    rw [transportedList_mem] at t
    simpa only [Equiv.apply_symm_apply,Equiv.symm_apply_eq] using t

private theorem singleton_from_only {A : Finset Color} (hne : A.Nonempty) (c : Color)
    (only : ∀a∈A,a=c) : A={c} := by
  obtain ⟨a,ha⟩ := hne
  have hc : c∈A := (only a ha) ▸ ha
  ext b
  exact ⟨fun hb => Finset.mem_singleton.mpr (only b hb),fun hb => (Finset.mem_singleton.mp hb) ▸ hc⟩

theorem strong_binary_path3_pin {n : Nat} (I : Instance n) (x a b w : Fin n)
    (g0 g1 g2 : Palette) (h0 : StrongWitness (I.forbidden x a) g0)
    (h1 : StrongWitness (I.forbidden a b) g1) (h2 : StrongWitness (I.forbidden b w) g2)
    (ha : (I.dom a).card=2) (hb : (I.dom b).card=2) :
    ∃ pinColor blocked : Color,∀ J : Instance n,
      (∀u,J.dom u⊆I.dom u) → (∀u v,I.forbidden u v⊆J.forbidden u v) →
      Closed J → (∀u,(J.dom u).Nonempty) → J.dom x={pinColor} → blocked∉J.dom w := by
  obtain ⟨c,d,e,hcd,hde,hA,hB⟩ := binary_path_palette_chain (I.dom a) (I.dom b)
    g0 (g0.trans g1) ha hb
  refine ⟨c,g2 ((g0.trans g1) e),?_⟩
  intro J shrinks tables closed nonempty hx
  have aSingleton : J.dom a={g0 d} := by
    apply singleton_from_only (nonempty a)
    intro k hk
    rcases (hA k).mp (shrinks a hk) with he|he
    · exact False.elim (closed x a c k hx hk (he ▸ tables x a (h0 c)))
    · exact he
  have bSingleton : J.dom b={(g0.trans g1) e} := by
    apply singleton_from_only (nonempty b)
    intro k hk
    rcases (hB k).mp (shrinks b hk) with he|he
    · exact False.elim (closed a b (g0 d) k aSingleton hk
        (by simpa only [Equiv.trans_apply] using he ▸ tables a b (h1 (g0 d))))
    · exact he
  intro bad
  exact closed b w ((g0.trans g1) e) (g2 ((g0.trans g1) e)) bSingleton bad
    (tables b w (h2 ((g0.trans g1) e)))

theorem strong_binary_path2_pin {n : Nat} (I : Instance n) (x a w : Fin n)
    (g0 g1 : Palette) (h0 : StrongWitness (I.forbidden x a) g0)
    (h1 : StrongWitness (I.forbidden a w) g1) (ha : (I.dom a).card=2) :
    ∃ pinColor blocked : Color,∀ J : Instance n,
      (∀u,J.dom u⊆I.dom u) → (∀u v,I.forbidden u v⊆J.forbidden u v) →
      Closed J → (∀u,(J.dom u).Nonempty) → J.dom x={pinColor} → blocked∉J.dom w := by
  obtain ⟨c,d,hcd,he⟩ := Finset.card_eq_two.mp ha
  refine ⟨g0.symm c,g1 d,?_⟩
  intro J shrinks tables closed nonempty hx
  have aSingleton : J.dom a={d} := by
    apply singleton_from_only (nonempty a)
    intro k hk
    have hs : k=c ∨ k=d := by simpa only [he,Finset.mem_insert,Finset.mem_singleton] using shrinks a hk
    rcases hs with h|h
    · exact False.elim (closed x a (g0.symm c) k hx hk
        (by simpa only [Equiv.apply_symm_apply,h] using tables x a (h0 (g0.symm c))))
    · exact h
  exact fun bad => closed a w d (g1 d) aSingleton bad (tables a w (h1 d))

end SmallDiameterColoring.D3C65.Gain
