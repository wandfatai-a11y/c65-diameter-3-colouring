import SmallDiameterColoring.C65Gain17
import SmallDiameterColoring.D3Quotient12

namespace SmallDiameterColoring.D3C65.Gain

def quotientDom {n k : Nat} (I : Instance n) (owner : Fin n → Fin k)
    (f : Fin n → Palette) (u : Fin k) : Finset Color :=
  Finset.univ.filter (fun a =>
    (∀ i,owner i=u → f i a∈I.dom i) ∧
    ∀ i j,owner i=u → owner j=u → (f i a,f j a)∉I.forbidden i j)

def quotientTable {n k : Nat} (I : Instance n) (owner : Fin n → Fin k)
    (f : Fin n → Palette) (u v : Fin k) : Table :=
  Finset.univ.filter (fun ab => u≠v ∧ ∃ i j,
    owner i=u ∧ owner j=v ∧ (f i ab.1,f j ab.2)∈I.forbidden i j)

theorem quotientTable_mem {n k : Nat} (I : Instance n) (owner : Fin n → Fin k)
    (f : Fin n → Palette) (u v : Fin k) (a b : Color) :
    (a,b)∈quotientTable I owner f u v ↔ u≠v ∧ ∃ i j,
      owner i=u ∧ owner j=v ∧ (f i a,f j b)∈I.forbidden i j := by simp [quotientTable]

theorem quotientTable_transpose {n k : Nat} (I : Instance n) (owner : Fin n → Fin k)
    (f : Fin n → Palette) (u v : Fin k) (a b : Color) :
    (a,b)∈quotientTable I owner f u v ↔ (b,a)∈quotientTable I owner f v u := by
  rw [quotientTable_mem,quotientTable_mem]
  constructor
  · rintro ⟨h,i,j,hi,hj,hf⟩
    exact ⟨h.symm,j,i,hj,hi,(I.transpose i j _ _).mp hf⟩
  · rintro ⟨h,i,j,hi,hj,hf⟩
    exact ⟨h.symm,j,i,hj,hi,(I.transpose i j _ _).mp hf⟩

def quotient {n k : Nat} (I : Instance n) (owner : Fin n → Fin k)
    (f : Fin n → Palette) : Instance k where
  dom := quotientDom I owner f
  forbidden := quotientTable I owner f
  transpose := quotientTable_transpose I owner f

def lift {n k : Nat} (owner : Fin n → Fin k) (f : Fin n → Palette)
    (d : Fin k → Color) : Fin n → Color := fun i => f i (d (owner i))

theorem quotient_models_exact {n k : Nat} (I : Instance n) (owner : Fin n → Fin k)
    (f : Fin n → Palette) (d : Fin k → Color) :
    Models (quotient I owner f) d ↔ Models I (lift owner f d) := by
  constructor
  · rintro ⟨hd,hf⟩
    have hd' : ∀u,
        (∀i,owner i=u → f i (d u)∈I.dom i) ∧
        ∀i j,owner i=u → owner j=u → (f i (d u),f j (d u))∉I.forbidden i j :=
      fun u => (Finset.mem_filter.mp (hd u)).2
    refine ⟨fun i => (hd' (owner i)).1 i rfl,?_⟩
    intro i j bad
    by_cases h : owner i=owner j
    · exact (hd' (owner i)).2 i j rfl h.symm (by simpa only [lift,h] using bad)
    · exact hf (owner i) (owner j)
        ((quotientTable_mem I owner f _ _ _ _).mpr ⟨h,i,j,rfl,rfl,bad⟩)
  · rintro ⟨hd,hf⟩
    constructor
    · intro u
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _,?_,?_⟩
      · intro i hi
        simpa only [lift,hi] using hd i
      · intro i j hi hj
        simpa only [lift,hi,hj] using hf i j
    · intro u v hbad
      obtain ⟨hne,i,j,hi,hj,hf'⟩ := (quotientTable_mem I owner f _ _ _ _).mp hbad
      exact hf i j (by simpa only [lift,hi,hj] using hf')

theorem lift_injective {n k : Nat} (owner : Fin n → Fin k) (f : Fin n → Palette)
    (onto : Function.Surjective owner) : Function.Injective (lift owner f) := by
  intro a b heq
  funext u
  obtain ⟨i,rfl⟩ := onto u
  exact (f i).injective (congrFun heq i)

def Guarded {n k : Nat} (owner : Fin n → Fin k) (f : Fin n → Palette)
    (c : Fin n → Color) : Prop := ∀i j,owner i=owner j → (f i).symm (c i)=(f j).symm (c j)

instance {n k : Nat} (owner : Fin n → Fin k) (f : Fin n → Palette)
    (c : Fin n → Color) : Decidable (Guarded owner f c) :=
  inferInstanceAs (Decidable (∀i j,owner i=owner j → (f i).symm (c i)=(f j).symm (c j)))

def descend {n k : Nat} (rep : Fin k → Fin n) (f : Fin n → Palette)
    (c : Fin n → Color) : Fin k → Color := fun u => (f (rep u)).symm (c (rep u))

theorem guarded_lift_descend {n k : Nat} (owner : Fin n → Fin k) (rep : Fin k → Fin n)
    (section_rep : ∀u,owner (rep u)=u) (f : Fin n → Palette) (c : Fin n → Color)
    (hc : Guarded owner f c) : lift owner f (descend rep f c)=c := by
  funext i
  have h := hc (rep (owner i)) i (section_rep (owner i))
  simp only [lift,descend,h,Equiv.apply_symm_apply]

theorem quotient_guarded_models {n k : Nat} (I : Instance n) (owner : Fin n → Fin k)
    (rep : Fin k → Fin n) (section_rep : ∀u,owner (rep u)=u)
    (f : Fin n → Palette) (c : Fin n → Color) (hc : Guarded owner f c) :
    Models (quotient I owner f) (descend rep f c) ↔ Models I c := by
  rw [quotient_models_exact,guarded_lift_descend owner rep section_rep f c hc]

theorem lifted_guarded {n k : Nat} (owner : Fin n → Fin k) (f : Fin n → Palette)
    (d : Fin k → Color) : Guarded owner f (lift owner f d) := by
  intro i j h
  simp only [lift,Equiv.symm_apply_apply,h]

theorem descend_lift {n k : Nat} (owner : Fin n → Fin k) (rep : Fin k → Fin n)
    (section_rep : ∀u,owner (rep u)=u) (f : Fin n → Palette) (d : Fin k → Color) :
    descend rep f (lift owner f d)=d := by
  funext u
  simp only [descend,lift,section_rep,Equiv.symm_apply_apply]

def guardedSolutionEquiv {n k : Nat} (I : Instance n) (owner : Fin n → Fin k)
    (rep : Fin k → Fin n) (section_rep : ∀u,owner (rep u)=u) (f : Fin n → Palette) :
    {d : Fin k → Color // Models (quotient I owner f) d} ≃
      {c : Fin n → Color // Models I c ∧ Guarded owner f c} where
  toFun d := ⟨lift owner f d, (quotient_models_exact I owner f d).mp d.property,
    lifted_guarded owner f d⟩
  invFun c := ⟨descend rep f c,
    (quotient_guarded_models I owner rep section_rep f c c.property.2).mpr c.property.1⟩
  left_inv := by intro d; apply Subtype.ext; exact descend_lift owner rep section_rep f d
  right_inv := by intro c; apply Subtype.ext; exact guarded_lift_descend owner rep section_rep f c c.property.2

def ternarySet {n : Nat} (I : Instance n) : Finset (Fin n) :=
  Finset.univ.filter (fun u => I.dom u=Finset.univ)

theorem quotient_ternary_owner {n k : Nat} (I : Instance n) (owner : Fin n → Fin k)
    (f : Fin n → Palette) (i : Fin n)
    (hi : owner i∈ternarySet (quotient I owner f)) : i∈ternarySet I := by
  have full := (Finset.mem_filter.mp hi).2
  have all : ∀a : Color,a∈(quotient I owner f).dom (owner i) := by simp [full]
  have original : I.dom i=Finset.univ := by
    apply Finset.eq_univ_iff_forall.mpr
    intro a
    have hc := (Finset.mem_filter.mp (all ((f i).symm a))).2.1 i rfl
    simpa using hc
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,original⟩

theorem quotient_ternary_count_le {n k : Nat} (I : Instance n) (owner : Fin n → Fin k)
    (f : Fin n → Palette) (onto : Function.Surjective owner) :
    (ternarySet (quotient I owner f)).card ≤ (ternarySet I).card := by
  have sub : ternarySet (quotient I owner f) ⊆ (ternarySet I).image owner := by
    intro u hu
    obtain ⟨i,rfl⟩ := onto u
    exact Finset.mem_image.mpr ⟨i,quotient_ternary_owner I owner f i hu,rfl⟩
  exact (Finset.card_le_card sub).trans (Finset.card_image_le)

theorem quotient_two_ternaries_drop {n k : Nat} (I : Instance n) (owner : Fin n → Fin k)
    (f : Fin n → Palette) (onto : Function.Surjective owner) (x y : Fin n)
    (hne : x≠y) (hx : x∈ternarySet I) (hy : y∈ternarySet I) (hxy : owner x=owner y) :
    (ternarySet (quotient I owner f)).card+1 ≤ (ternarySet I).card := by
  have sub : ternarySet (quotient I owner f) ⊆ (ternarySet I).image owner := by
    intro u hu
    obtain ⟨i,rfl⟩ := onto u
    exact Finset.mem_image.mpr ⟨i,quotient_ternary_owner I owner f i hu,rfl⟩
  have notinj : ¬Set.InjOn owner (ternarySet I) := by
    intro h
    exact hne (h hx hy hxy)
  have neq : ((ternarySet I).image owner).card≠(ternarySet I).card := by
    intro he
    exact notinj (Finset.card_image_iff.mp he)
  have bounded := Finset.card_image_le (s := ternarySet I) (f := owner)
  have target := Finset.card_le_card sub
  omega

theorem internal_constraint_kept {n k : Nat} (I : Instance n) (owner : Fin n → Fin k)
    (f : Fin n → Palette) (i j : Fin n) (h : owner i=owner j) (a : Color)
    (ha : a∈(quotient I owner f).dom (owner i)) : (f i a,f j a)∉I.forbidden i j := by
  exact (Finset.mem_filter.mp ha).2.2 i j rfl h.symm

theorem parallel_constraint_kept {n k : Nat} (I : Instance n) (owner : Fin n → Fin k)
    (f : Fin n → Palette) (i j : Fin n) (h : owner i≠owner j) (a b : Color)
    (ha : (f i a,f j b)∈I.forbidden i j) :
    (a,b)∈(quotient I owner f).forbidden (owner i) (owner j) :=
  (quotientTable_mem I owner f _ _ _ _).mpr ⟨h,i,j,rfl,rfl,ha⟩

theorem quotient_strong_image {n k : Nat} (I : Instance n) (owner : Fin n → Fin k)
    (f : Fin n → Palette) (i j : Fin n) (h : owner i≠owner j)
    (g : Palette) (hg : StrongWitness (I.forbidden i j) g) :
    StrongWitness ((quotient I owner f).forbidden (owner i) (owner j))
      (((f i).trans g).trans (f j).symm) := by
  intro a
  apply parallel_constraint_kept I owner f i j h
  simpa using hg (f i a)

theorem quotient_shadow_image {n k : Nat} (I : Instance n) (owner : Fin n → Fin k)
    (f : Fin n → Palette) {i j : Fin n} (ha : (strongShadow I).Adj i j)
    (h : owner i≠owner j) : (strongShadow (quotient I owner f)).Adj (owner i) (owner j) :=
  ⟨h,_,quotient_strong_image I owner f i j h _ ha.2.choose_spec⟩

private theorem rebase_walk {α : Type*} {G : SimpleGraph α} {u v w : α}
    (h : u=v) (p : G.Walk v w) : ∃ r : G.Walk u w,r.length=p.length := by
  subst v
  exact ⟨p,rfl⟩

theorem quotient_walk_compression {n k : Nat} (I : Instance n) (owner : Fin n → Fin k)
    (f : Fin n → Palette) {i j : Fin n} (p : (strongShadow I).Walk i j) :
    ∃ q : (strongShadow (quotient I owner f)).Walk (owner i) (owner j),q.length ≤ p.length := by
  induction p with
  | nil => exact ⟨.nil,Nat.le_refl _⟩
  | @cons u v w edge rest ih =>
    obtain ⟨q,hq⟩ := ih
    by_cases h : owner u=owner v
    · obtain ⟨r,hr⟩ := rebase_walk h q
      exact ⟨r,by rw [hr]; simp only [SimpleGraph.Walk.length_cons]; omega⟩
    · exact ⟨.cons (quotient_shadow_image I owner f edge h) q,by
        simp only [SimpleGraph.Walk.length_cons]; omega⟩

theorem quotient_shadow_diameter {n k : Nat} (I : Instance n) (owner : Fin n → Fin k)
    (f : Fin n → Palette) (onto : Function.Surjective owner)
    (hd : D3.DiameterAtMostThree (strongShadow I)) :
    D3.DiameterAtMostThree (strongShadow (quotient I owner f)) := by
  intro u v
  obtain ⟨i,rfl⟩ := onto u
  obtain ⟨j,rfl⟩ := onto v
  obtain ⟨p,hp⟩ := hd i j
  obtain ⟨q,hq⟩ := quotient_walk_compression I owner f p
  exact ⟨q,hq.trans hp⟩

end SmallDiameterColoring.D3C65.Gain
