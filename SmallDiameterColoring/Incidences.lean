import SmallDiameterColoring.D2Structure

namespace SmallDiameterColoring
namespace Exec

-- guess is an algorithm input. A solution is used only in conditional proofs.
def pin {n : Nat} (s : State n) (seeds : List (Fin n)) (guess : Coloring n) : State n :=
  s.filter fun p => decide (p.1 ∈ seeds → p.2 = guess p.1)

theorem pin_sem {n : Nat} (s : State n) (seeds : List (Fin n)) (guess : Coloring n)
    (v : Fin n) (c : Color) :
    sem (pin s seeds guess) v c ↔ sem s v c ∧ (v ∈ seeds → c = guess v) := by
  simp only [sem,pin,List.mem_filter,decide_eq_true_eq]

theorem pin_valid {n : Nat} (g : EGraph n) (s : State n) (seeds : List (Fin n))
    (guess f : Coloring n) :
    Valid g.graph (sem (pin s seeds guess)) f ↔
      Valid g.graph (sem s) f ∧ ∀ v ∈ seeds, f v = guess v := by
  constructor
  · intro h
    exact ⟨⟨fun v => ((pin_sem s seeds guess v _).mp (h.1 v)).1,h.2⟩,
      fun v hv => ((pin_sem s seeds guess v _).mp (h.1 v)).2 hv⟩
  · rintro ⟨h,hg⟩
    exact ⟨fun v => (pin_sem s seeds guess v _).mpr ⟨h.1 v,hg v⟩,h.2⟩

def pinChild {n : Nat} (g : EGraph n) (s : State n) (seeds : List (Fin n))
    (guess : Coloring n) : State n := saturate g (pin s seeds guess)

theorem pinChild_valid {n : Nat} (g : EGraph n) (s : State n) (seeds : List (Fin n))
    (guess f : Coloring n) : Valid g.graph (sem (pinChild g s seeds guess)) f ↔
      Valid g.graph (sem s) f ∧ ∀ v ∈ seeds, f v = guess v :=
  ((saturate_spec g (pin s seeds guess)).2.2.2 f).trans (pin_valid g s seeds guess f)

theorem pinChild_restricts {n : Nat} (g : EGraph n) (s : State n) (seeds : List (Fin n))
    (guess : Coloring n) : Restricts (sem (pinChild g s seeds guess)) (sem s) := by
  intro v c h
  exact ((pin_sem s seeds guess v c).mp ((saturate_spec g _).2.1 v c h)).1

theorem pinChild_singleton {n : Nat} (g : EGraph n) (s : State n) (seeds : List (Fin n))
    (guess f : Coloring n) (h : Valid g.graph (sem (pinChild g s seeds guess)) f)
    (v : Fin n) (hv : v ∈ seeds) : SingletonAt (sem (pinChild g s seeds guess)) v (f v) := by
  have hf := (pinChild_valid g s seeds guess f).mp h
  intro c
  constructor
  · intro hc
    have hh := (pin_sem s seeds guess v c).mp ((saturate_spec g _).2.1 v c hc)
    exact (hh.2 hv).trans (hf.2 v hv).symm
  · intro he; exact he ▸ h.1 v

theorem third_unique (a b c k : Color) (hab : a ≠ b)
    (hca : c ≠ a) (hcb : c ≠ b) (hka : k ≠ a) (hkb : k ≠ b) : k = c := by
  rcases three_colors a b c k hab (Ne.symm hca) (Ne.symm hcb) with he | he | he
  · exact False.elim (hka he)
  · exact False.elim (hkb he)
  · exact he

theorem two_fixed_force {n : Nat} (g : EGraph n) (t : State n) (f : Coloring n)
    (hs : Saturated g t) (hf : Valid g.graph (sem t) f) (u z x : Fin n)
    (hux : g.graph.Adj u x) (hzx : g.graph.Adj z x) (hd : f u ≠ f z)
    (hu : SingletonAt (sem t) u (f u)) (hz : SingletonAt (sem t) z (f z)) :
    SingletonAt (sem t) x (f x) := by
  intro k
  constructor
  · intro hk
    apply third_unique (f u) (f z) (f x) k hd
    · exact Ne.symm (hf.2 u x hux)
    · exact Ne.symm (hf.2 z x hzx)
    · intro he; exact saturated_excludes g t hs u x (f u) hu hux (he ▸ hk)
    · intro he; exact saturated_excludes g t hs z x (f z) hz hzx (he ▸ hk)
  · intro he; exact he ▸ hf.1 x

def Route {n : Nat} (g : EGraph n) (s : State n) (u w z x : Fin n) : Prop :=
  Ternary s x ∧ g.graph.Adj x u ∧ g.graph.Adj x w ∧ (x = z ∨ g.graph.Adj z x)

instance {n : Nat} (g : EGraph n) (s : State n) (u w z x : Fin n) :
    Decidable (Route g s u w z x) := by unfold Route; infer_instance

def Incidence {n : Nat} (g : EGraph n) (s : State n) (r w u z : Fin n) : Prop :=
  u ≠ w ∧ Ternary s u ∧ Ternary s w ∧ Ternary s r ∧ Ternary s z ∧
    g.graph.Adj r z ∧ ∃ x, Route g s u w z x

def routeWitness {n : Nat} (g : EGraph n) (s : State n) (u w z : Fin n) : Option (Fin n) :=
  (List.finRange n).find? fun x => decide (Route g s u w z x)

theorem routeWitness_some {n : Nat} (g : EGraph n) (s : State n) (u w z x : Fin n)
    (h : routeWitness g s u w z = some x) : Route g s u w z x :=
  of_decide_eq_true (List.find?_eq_some_iff_append.mp h).1

theorem routeWitness_none {n : Nat} (g : EGraph n) (s : State n) (u w z : Fin n) :
    routeWitness g s u w z = none ↔ ¬ ∃ x, Route g s u w z x := by
  constructor
  · intro h he
    obtain ⟨x,hx⟩ := he
    have hh := (List.find?_eq_none.mp h) x (List.mem_ofFn.mpr ⟨x,rfl⟩)
    simp [hx] at hh
  · intro h
    apply List.find?_eq_none.mpr
    intro x hx hh
    exact h ⟨x,of_decide_eq_true hh⟩

-- This statement quantifies over EVERY stored route witness, not a specially
-- chosen witness from the averaging proof.
theorem route_direct {n : Nat} (g : EGraph n) (s t : State n) (f : Coloring n)
    (hs : Saturated g t) (hf : Valid g.graph (sem t) f) (u w z x : Fin n)
    (hr : Route g s u w z x) (_huw : f u = f w) (huz : f u ≠ f z)
    (hu : SingletonAt (sem t) u (f u)) (hz : SingletonAt (sem t) z (f z)) :
    ¬ Ternary t w := by
  rcases hr.2.2.2 with he | hzx
  · subst x
    exact saturated_no_singleton_ternary g t hs z w (f z) hz hr.2.2.1
  · have hx := two_fixed_force g t f hs hf u z x (g.symm hr.2.1) hzx huz hu hz
    exact saturated_no_singleton_ternary g t hs x w (f x) hx hr.2.2.1

theorem route_reverse {n : Nat} (g : EGraph n) (s t : State n) (f : Coloring n)
    (hs : Saturated g t) (hf : Valid g.graph (sem t) f) (u w z x : Fin n)
    (hr : Route g s u w z x) (huw : f u = f w) (huz : f u ≠ f z)
    (hw : SingletonAt (sem t) w (f w)) (hz : SingletonAt (sem t) z (f z)) :
    ¬ Ternary t u := by
  apply route_direct g s t f hs hf w u z x
  · exact ⟨hr.1,hr.2.2.1,hr.2.1,hr.2.2.2⟩
  · exact huw.symm
  · exact fun he => huz (huw.trans he)
  · exact hw
  · exact hz

theorem anchor_from_ball {n : Nat} (g : EGraph n) (s : State n)
    (r x : Fin n) (hx : Ternary s x) (hxr : x ≠ r) (hb : RadiusTwo g s r x) :
    ∃ z, Ternary s z ∧ g.graph.Adj r z ∧ (x = z ∨ g.graph.Adj z x) := by
  rcases hb with he | he | ⟨z,hz,hrz,hzx⟩
  · exact False.elim (hxr he)
  · exact ⟨x,hx,he,Or.inl rfl⟩
  · exact ⟨z,hz,hrz,Or.inr hzx⟩

theorem anchor_color {n : Nat} (g : EGraph n) (s : State n) (f : Coloring n)
    (hf : Valid g.graph (sem s) f) (r u z : Fin n) (hrz : g.graph.Adj r z)
    (hru : f r = f u) : f u ≠ f z := by
  intro h
  exact hf.2 r z hrz (hru.trans h)

theorem pinned_route_direct {n : Nat} (g : EGraph n) (s : State n) (f guess : Coloring n)
    (u w z x : Fin n) (hr : Route g s u w z x) (huw : f u = f w) (huz : f u ≠ f z)
    (hf : Valid g.graph (sem s) f) (hg : ∀ v ∈ [u,z], f v = guess v) :
    ¬ Ternary (pinChild g s [u,z] guess) w := by
  have hv := (pinChild_valid g s [u,z] guess f).mpr ⟨hf,hg⟩
  exact route_direct g s _ f (saturate_spec g _).1 hv u w z x hr huw huz
    (pinChild_singleton g s _ guess f hv u (by simp))
    (pinChild_singleton g s _ guess f hv z (by simp))

theorem pinned_route_reverse {n : Nat} (g : EGraph n) (s : State n) (f guess : Coloring n)
    (u w z x : Fin n) (hr : Route g s u w z x) (huw : f u = f w) (huz : f u ≠ f z)
    (hf : Valid g.graph (sem s) f) (hg : ∀ v ∈ [w,z], f v = guess v) :
    ¬ Ternary (pinChild g s [w,z] guess) u := by
  have hv := (pinChild_valid g s [w,z] guess f).mpr ⟨hf,hg⟩
  exact route_reverse g s _ f (saturate_spec g _).1 hv u w z x hr huw huz
    (pinChild_singleton g s _ guess f hv w (by simp))
    (pinChild_singleton g s _ guess f hv z (by simp))

theorem useful_incidence {n : Nat} (g : EGraph n) (s : State n) (f : Coloring n)
    (hf : Valid g.graph (sem s) f) (r w u x : Fin n)
    (hr : Ternary s r) (hw : Ternary s w) (hu : Ternary s u) (hx : Ternary s x)
    (huw : u ≠ w) (hru : f r = f u) (hxu : g.graph.Adj x u)
    (hxw : g.graph.Adj x w) (hb : RadiusTwo g s r x) :
    ∃ z, Incidence g s r w u z := by
  have hxr : x ≠ r := by intro he; exact hf.2 x u hxu (he ▸ hru)
  obtain ⟨z,hz,hrz,hzx⟩ := anchor_from_ball g s r x hx hxr hb
  exact ⟨z,huw,hu,hw,hr,hz,hrz,x,hx,hxu,hxw,hzx⟩

instance {n : Nat} (g : EGraph n) (s : State n) (r w u z : Fin n) :
    Decidable (Incidence g s r w u z) := by
  unfold Incidence
  exact decidable_of_iff
    (u ≠ w ∧ Ternary s u ∧ Ternary s w ∧ Ternary s r ∧ Ternary s z ∧
      g.graph.Adj r z ∧ ∃ x ∈ List.finRange n, Route g s u w z x) (by
        constructor
        · rintro ⟨h1,h2,h3,h4,h5,h6,x,_,hx⟩
          exact ⟨h1,h2,h3,h4,h5,h6,x,hx⟩
        · rintro ⟨h1,h2,h3,h4,h5,h6,x,hx⟩
          exact ⟨h1,h2,h3,h4,h5,h6,x,List.mem_ofFn.mpr ⟨x,rfl⟩,hx⟩)

end Exec
end SmallDiameterColoring
