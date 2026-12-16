import SmallDiameterColoring.D3BinaryPaths12
import Mathlib.Data.Fintype.Perm
import Mathlib.Combinatorics.SimpleGraph.Basic

namespace SmallDiameterColoring.D3C65.Gain

abbrev Table := Finset (Color × Color)
abbrev Palette := Equiv.Perm Color

structure Instance (n : Nat) where
  dom : Fin n → Finset Color
  forbidden : Fin n → Fin n → Table
  transpose : ∀ u v a b, (a,b) ∈ forbidden u v ↔ (b,a) ∈ forbidden v u

def Models {n : Nat} (I : Instance n) (c : Fin n → Color) : Prop :=
  (∀ u, c u ∈ I.dom u) ∧ ∀ u v, (c u,c v) ∉ I.forbidden u v

instance {n : Nat} (I : Instance n) (c : Fin n → Color) : Decidable (Models I c) :=
  inferInstanceAs (Decidable ((∀ u, c u ∈ I.dom u) ∧ ∀ u v, (c u,c v) ∉ I.forbidden u v))

def StrongWitness (F : Table) (g : Palette) : Prop := ∀ a, (a,g a) ∈ F

instance (F : Table) (g : Palette) : Decidable (StrongWitness F g) :=
  inferInstanceAs (Decidable (∀ a, (a,g a) ∈ F))

def completePermutations (F : Table) : Finset Palette :=
  Finset.univ.filter (StrongWitness F)

theorem completePermutations_exact (F : Table) (g : Palette) :
    g ∈ completePermutations F ↔ StrongWitness F g := by simp [completePermutations]

theorem palette_card : Fintype.card Palette=6 := by
  rw [Fintype.card_perm]; decide

theorem completePermutations_card (F : Table) : (completePermutations F).card ≤ 6 := by
  calc
    _ ≤ Fintype.card Palette := Finset.card_le_univ _
    _ = 6 := palette_card

def strongShadow {n : Nat} (I : Instance n) : SimpleGraph (Fin n) where
  Adj u v := u≠v ∧ ∃ g, StrongWitness (I.forbidden u v) g
  symm := by
    rintro u v ⟨hne,g,hg⟩
    refine ⟨hne.symm,g.symm,?_⟩
    intro a
    apply (I.transpose u v _ _).mp
    simpa using hg (g.symm a)
  loopless := by intro u h; exact h.1 rfl

instance {n : Nat} (I : Instance n) : DecidableRel (strongShadow I).Adj := by
  intro u v
  change Decidable (u≠v ∧ ∃ g,StrongWitness (I.forbidden u v) g)
  infer_instance

theorem models_avoid_preferred {n : Nat} {I : Instance n} {c : Fin n → Color}
    (hc : Models I c) {u v : Fin n} {g : Palette}
    (hg : StrongWitness (I.forbidden u v) g) : c v≠g (c u) := by
  intro h
  exact hc.2 u v (h ▸ hg (c u))

def Closed {n : Nat} (I : Instance n) : Prop :=
  ∀ u v a b, I.dom u={a} → b∈I.dom v → (a,b)∉I.forbidden u v

theorem closed_no_singleton_ternary {n : Nat} (I : Instance n) (hc : Closed I)
    (u v : Fin n) (a : Color) (hu : I.dom u={a}) (hv : I.dom v=Finset.univ)
    (g : Palette) (hg : StrongWitness (I.forbidden u v) g) : False := by
  exact hc u v a (g a) hu (by simp [hv]) (hg a)

def restrict {n : Nat} (I : Instance n) (keep : Fin n → Color → Bool) : Instance n where
  dom u := (I.dom u).filter (fun a => keep u a=true)
  forbidden := I.forbidden
  transpose := I.transpose

theorem restrict_models {n : Nat} (I : Instance n) (keep : Fin n → Color → Bool)
    (c : Fin n → Color) :
    Models (restrict I keep) c ↔ Models I c ∧ ∀ u,keep u (c u)=true := by
  simp only [Models,restrict,Finset.mem_filter]
  constructor
  · rintro ⟨h,hf⟩
    exact ⟨⟨fun u => (h u).1,hf⟩,fun u => (h u).2⟩
  · rintro ⟨⟨h,hf⟩,hk⟩
    exact ⟨fun u => ⟨h u,hk u⟩,hf⟩

def pin {n : Nat} (I : Instance n) (u : Fin n) (a : Color) : Instance n :=
  restrict I (fun v b => decide (v≠u ∨ b=a))

def erase {n : Nat} (I : Instance n) (u : Fin n) (a : Color) : Instance n :=
  restrict I (fun v b => decide (v≠u ∨ b≠a))

theorem pin_models {n : Nat} (I : Instance n) (u : Fin n) (a : Color)
    (c : Fin n → Color) : Models (pin I u a) c ↔ Models I c ∧ c u=a := by
  rw [pin,restrict_models]
  simp only [decide_eq_true_eq]
  constructor
  · exact fun ⟨hc,h⟩ => ⟨hc,(h u).resolve_left (not_not_intro rfl)⟩
  · rintro ⟨hc,h⟩
    refine ⟨hc,fun v => ?_⟩
    by_cases hv : v=u
    · exact Or.inr (hv ▸ h)
    · exact Or.inl hv

theorem erase_models {n : Nat} (I : Instance n) (u : Fin n) (a : Color)
    (c : Fin n → Color) : Models (erase I u a) c ↔ Models I c ∧ c u≠a := by
  rw [erase,restrict_models]
  simp only [decide_eq_true_eq]
  constructor
  · exact fun ⟨hc,h⟩ => ⟨hc,(h u).resolve_left (not_not_intro rfl)⟩
  · rintro ⟨hc,h⟩
    refine ⟨hc,fun v => ?_⟩
    by_cases hv : v=u
    · exact Or.inr (hv ▸ h)
    · exact Or.inl hv

theorem pin_erase_cover {n : Nat} (I : Instance n) (u : Fin n) (a : Color)
    (c : Fin n → Color) :
    Models I c ↔ Models (pin I u a) c ∨ Models (erase I u a) c := by
  rw [pin_models,erase_models]
  by_cases h : c u=a <;> simp [h]

def pruneFrom {n : Nat} (I : Instance n) (u : Fin n) (a : Color) : Instance n :=
  restrict I (fun v b => decide ((a,b)∉I.forbidden u v))

theorem pruneFrom_exact_under_pin {n : Nat} (I : Instance n) (u : Fin n) (a : Color)
    (c : Fin n → Color) (hpin : c u=a) :
    Models (pruneFrom I u a) c ↔ Models I c := by
  rw [pruneFrom,restrict_models]
  constructor
  · exact And.left
  · intro hc
    refine ⟨hc,?_⟩
    intro v
    simpa only [decide_eq_true_eq,←hpin] using hc.2 u v

def normalizeLoops {n : Nat} (I : Instance n) : Instance n :=
  restrict I (fun u a => decide ((a,a)∉I.forbidden u u))

theorem normalizeLoops_models {n : Nat} (I : Instance n) (c : Fin n → Color) :
    Models (normalizeLoops I) c ↔ Models I c := by
  rw [normalizeLoops,restrict_models]
  exact ⟨And.left,fun hc => ⟨hc,fun u => by simpa using hc.2 u u⟩⟩

def transportTable (F : Table) (f g : Palette) : Table :=
  Finset.univ.filter (fun ab => (f ab.1,g ab.2)∈F)

theorem transportTable_mem (F : Table) (f g : Palette) (a b : Color) :
    (a,b)∈transportTable F f g ↔ (f a,g b)∈F := by simp [transportTable]

theorem transport_preferred (F : Table) (f g h : Palette)
    (hh : StrongWitness F h) :
    StrongWitness (transportTable F f g) ((f.trans h).trans g.symm) := by
  intro a
  rw [transportTable_mem]
  simpa using hh (f a)

theorem local_path_transport (g f : Palette) (a b : Color) :
    (f.trans g) b≠g (f a) ↔ b≠a := by simp

theorem local_transport_dom (L : Finset Color) (f : Palette) (a : Color) :
    a∈Finset.univ.filter (fun b => f b∈L) ↔ f a∈L := by simp

def identityTable : Table := Finset.univ.filter (fun ab => ab.1=ab.2)

theorem identityTable_mem (a b : Color) : (a,b)∈identityTable ↔ a=b := by simp [identityTable]

theorem identity_strong : StrongWitness identityTable (Equiv.refl Color) := by
  intro a; simp [identityTable]

def ordinary {n : Nat} (G : SmallDiameterColoring.Graph n) [DecidableRel G.Adj]
    (L : Fin n → Finset Color) : Instance n where
  dom := L
  forbidden u v := if G.Adj u v then identityTable else ∅
  transpose := by
    intro u v a b
    have h : G.Adj u v ↔ G.Adj v u := ⟨G.symm,G.symm⟩
    simp only [h]
    by_cases ha : G.Adj v u <;> simp [ha,identityTable,eq_comm]

theorem ordinary_models {n : Nat} (G : SmallDiameterColoring.Graph n) [DecidableRel G.Adj]
    (L : Fin n → Finset Color) (c : Fin n → Color) :
    Models (ordinary G L) c ↔ SmallDiameterColoring.Valid G (fun u a => a∈L u) c := by
  simp only [Models,ordinary,SmallDiameterColoring.Valid]
  constructor
  · rintro ⟨hl,hf⟩
    exact ⟨hl,fun u v h => by simpa only [if_pos h,identityTable_mem] using hf u v⟩
  · rintro ⟨hl,hg⟩
    exact ⟨hl,fun u v => by by_cases h : G.Adj u v <;> simp [h,identityTable_mem,hg u v]⟩

theorem ordinary_shadow {n : Nat} (G : SmallDiameterColoring.Graph n) [DecidableRel G.Adj]
    (L : Fin n → Finset Color) (u v : Fin n) :
    (strongShadow (ordinary G L)).Adj u v ↔ G.Adj u v := by
  constructor
  · rintro ⟨hne,g,hg⟩
    by_contra h
    have bad := hg 0
    simpa [ordinary,h] using bad
  · intro h
    exact ⟨fun he => G.irrefl u (he ▸ h),Equiv.refl Color,by simpa [ordinary,h] using identity_strong⟩

end SmallDiameterColoring.D3C65.Gain
