import SmallDiameterColoring.C65PhaseTree18
import SmallDiameterColoring.C65PhaseEnvelope18

namespace SmallDiameterColoring.D3C65.Controller18
open Exec Phase Analysis18

inductive ProgressTree18 {n : Nat} (q : Nat) : PhaseTree18 n → Prop where
  | rejected (s : State n) : ProgressTree18 q (.rejected s)
  | exit (s : State n) : ProgressTree18 q (.exit s)
  | step (s : State n) (v : Fin n) (c : Color) (l r : PhaseTree18 n)
      (left : ProgressTree18 q l) (right : ProgressTree18 q r)
      (dropLeft : mu l.state+1≤mu s) (dropRight : mu r.state+1≤mu s)
      (longPaid : reject r.state=false → q≤6144*(mu s-mu r.state)) :
      ProgressTree18 q (.step s v c l r)

theorem addresses_nodup18 {n : Nat} (t : PhaseTree18 n) : t.addresses.Nodup := by
  induction t with
  | rejected s => simp [PhaseTree18.addresses]
  | exit s => simp [PhaseTree18.addresses]
  | step s v c l r ihl ihr =>
    apply List.Nodup.cons
    · simp [PhaseTree18.addresses]
    · apply List.pairwise_append.mpr
      refine ⟨List.Nodup.map (f:=List.cons false) (by intro a b he; exact (List.cons.inj he).2) ihl,
        List.Nodup.map (f:=List.cons true) (by intro a b he; exact (List.cons.inj he).2) ihr,?_⟩
      intro a ha b hb he
      obtain ⟨x,hx,rfl⟩ := List.mem_map.mp ha
      obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hb
      have bad := (List.cons.inj he).1
      contradiction

theorem at_addresses18 {n : Nat} (t : PhaseTree18 n) (xs : List Bool) :
    xs∈t.addresses ↔ ∃u,t.at xs=some u := by
  induction t generalizing xs with
  | rejected s => cases xs <;> simp [PhaseTree18.addresses,PhaseTree18.at]
  | exit s => cases xs <;> simp [PhaseTree18.addresses,PhaseTree18.at]
  | step s v c l r ihl ihr =>
    cases xs with
    | nil => simp [PhaseTree18.addresses,PhaseTree18.at]
    | cons b bs => cases b <;>
      simpa [PhaseTree18.addresses,PhaseTree18.at] using (by first | exact ihl bs | exact ihr bs)

theorem rejected_address_empty18 {n : Nat} (t : PhaseTree18 n)
    (ht : reject t.state=true) (proper : ∀s v c l r,t=.step s v c l r → reject s=false)
    (haddr : xs∈t.addresses) : xs=[] := by
  cases t with
  | rejected s => simpa [PhaseTree18.addresses] using haddr
  | exit s => simpa [PhaseTree18.addresses] using haddr
  | step s v c l r => have h := proper s v c l r rfl; simp [PhaseTree18.state,h] at ht

def RejectLeaves18 {n : Nat} : PhaseTree18 n → Prop
  | .rejected _ | .exit _ => True
  | .step s _ _ l r => reject s=false ∧ RejectLeaves18 l ∧ RejectLeaves18 r

theorem progress_address18 {n : Nat} {q : Nat} {t : PhaseTree18 n}
    (hp : ProgressTree18 q t) (proper : RejectLeaves18 t) (xs : List Bool)
    (hx : xs∈t.addresses) :
    ∃u,t.at xs=some u ∧ xs.length+mu u.state≤mu t.state ∧
      q*(longPositions xs).length≤6144*(mu t.state-mu u.state)+q ∧
      (reject u.state=false → q*(longPositions xs).length≤6144*(mu t.state-mu u.state)) := by
  induction hp generalizing xs with
  | rejected s =>
    have he : xs=[] := by simpa [PhaseTree18.addresses] using hx
    subst xs
    exact ⟨.rejected s,rfl,by simp,by simp [longPositions],by simp [longPositions]⟩
  | exit s =>
    have he : xs=[] := by simpa [PhaseTree18.addresses] using hx
    subst xs
    exact ⟨.exit s,rfl,by simp,by simp [longPositions],by simp [longPositions]⟩
  | step s v c l r hl hr dl dr paid ihl ihr =>
    have pl := proper.2.1
    have pr := proper.2.2
    cases xs with
    | nil => exact ⟨.step s v c l r,rfl,by simp,by simp [longPositions],by simp [longPositions]⟩
    | cons bit bs =>
      cases bit
      · have member : bs∈l.addresses := by simpa [PhaseTree18.addresses] using hx
        obtain ⟨u,whereU,len,budget,survive⟩ := ihl pl bs member
        have mono : mu u.state≤mu l.state := by omega
        refine ⟨u,by simpa [PhaseTree18.at] using whereU,?_,?_,?_⟩
        · change bs.length+1+mu u.state≤mu s; omega
        · change q*(longPositions (false::bs)).length≤6144*(mu s-mu u.state)+q
          simp only [longPositions,List.length_map]
          omega
        · intro hu
          have b := survive hu
          change q*(longPositions (false::bs)).length≤6144*(mu s-mu u.state)
          simp only [longPositions,List.length_map]
          omega
      · have member : bs∈r.addresses := by simpa [PhaseTree18.addresses] using hx
        by_cases rej : reject r.state=true
        · have empty : bs=[] := rejected_address_empty18 r rej
            (by intro ss vv cc ll rr he; subst r; exact pr.1) member
          subst bs
          refine ⟨r,by simp [PhaseTree18.at],?_,?_,?_⟩
          · change 1+mu r.state≤mu s; omega
          · change q*(longPositions [true]).length≤6144*(mu s-mu r.state)+q
            simp [longPositions]
          · intro good; simp [rej] at good
        · have alive : reject r.state=false := by cases h : reject r.state <;> simp_all
          have firstPaid := paid alive
          obtain ⟨u,whereU,len,budget,survive⟩ := ihr pr bs member
          have mono : mu u.state≤mu r.state := by omega
          refine ⟨u,by simpa [PhaseTree18.at] using whereU,?_,?_,?_⟩
          · change bs.length+1+mu u.state≤mu s; omega
          · change q*(longPositions (true::bs)).length≤6144*(mu s-mu u.state)+q
            simp only [longPositions,List.length_cons,List.length_map,Nat.mul_add,Nat.mul_one]
            omega
          · intro hu
            have b := survive hu
            change q*(longPositions (true::bs)).length≤6144*(mu s-mu u.state)
            simp only [longPositions,List.length_cons,List.length_map,Nat.mul_add,Nat.mul_one]
            omega

theorem actual_tree_trace_bound18 {n q : Nat} {t : PhaseTree18 n}
    (hq : 0<q) (hp : ProgressTree18 q t) (proper : RejectLeaves18 t) :
    t.addresses.length≤(mu t.state+2)^(6144*mu t.state/q+3) := by
  let codes := t.addresses.toFinset
  have bounds : ∀xs∈codes,xs.length≤mu t.state := by
    intro xs hx
    obtain ⟨u,whereU,len,budget,survive⟩ := progress_address18 hp proper xs (List.mem_toFinset.mp hx)
    omega
  have longs : ∀xs∈codes,(longPositions xs).length≤6144*mu t.state/q+1 := by
    intro xs hx
    obtain ⟨u,whereU,len,budget,survive⟩ := progress_address18 hp proper xs (List.mem_toFinset.mp hx)
    have top : q*(longPositions xs).length≤6144*mu t.state+q := by omega
    have div := (Nat.le_div_iff_mul_le hq).mpr (by simpa [Nat.mul_comm] using top)
    have sum : (6144*mu t.state+q)/q=6144*mu t.state/q+1 := Nat.add_div_right _ hq
    omega
  have count := phase_trace_count codes (mu t.state+1) (6144*mu t.state/q+1)
    (fun xs hx => (bounds xs hx).trans (by omega)) longs
  have card : codes.card=t.addresses.length := List.toFinset_card_of_nodup (addresses_nodup18 t)
  rw [card] at count
  have up := Nat.pow_le_pow_right (show 0<mu t.state+2 by omega)
    (show 6144*mu t.state/q+1+1≤6144*mu t.state/q+3 by omega)
  exact count.trans (by simpa only [Nat.add_assoc] using up)

end SmallDiameterColoring.D3C65.Controller18
