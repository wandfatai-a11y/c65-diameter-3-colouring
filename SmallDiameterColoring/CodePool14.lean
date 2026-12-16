import SmallDiameterColoring.ControlMachine14
import Mathlib.Data.List.Infix

namespace SmallDiameterColoring.SIM14.Code

def children : Expr → List Expr
  | .var _ | .lit _ | .nil => []
  | .pair a b | .bin _ a b | .letE a b => [a,b]
  | .fst e | .snd e | .isnil e => [e]
  | .ite c yes no => [c,yes,no]
  | .call _ es => es

mutual
def subcodes : Expr → List Expr
  | e@(.var _) | e@(.lit _) | e@(.nil) => [e]
  | e@(.pair a b) | e@(.bin _ a b) | e@(.letE a b) => e::(subcodes a++subcodes b)
  | e@(.fst x) | e@(.snd x) | e@(.isnil x) => e::subcodes x
  | e@(.ite c yes no) => e::(subcodes c++subcodes yes++subcodes no)
  | e@(.call _ es) => e::listCodes es
termination_by e => sizeOf e
decreasing_by all_goals simp_wf; all_goals omega
def listCodes : List Expr → List Expr
  | [] => []
  | e::es => subcodes e++listCodes es
termination_by es => sizeOf es
decreasing_by all_goals simp_wf; all_goals omega
end

theorem self_mem_subcodes (e : Expr) : e∈subcodes e := by
  cases e <;> rw [subcodes] <;> exact List.mem_cons_self

theorem mem_listCodes {e : Expr} {es : List Expr} (h : e∈es) : e∈listCodes es := by
  induction es with
  | nil => simp at h
  | cons a es ih =>
    rw [listCodes]
    rcases List.mem_cons.mp h with he | ht
    · subst e
      exact List.mem_append_left _ (self_mem_subcodes a)
    · exact List.mem_append_right _ (ih ht)

def Closed (pool : List Expr) : Prop := ∀ e∈pool, ∀ c∈children e, c∈pool

theorem closed_append {a b : List Expr} (ha : Closed a) (hb : Closed b) : Closed (a++b) := by
  intro e he c hc
  rcases List.mem_append.mp he with he | he
  · exact List.mem_append_left _ (ha e he c hc)
  · exact List.mem_append_right _ (hb e he c hc)

theorem closed_root {e : Expr} {forest : List Expr}
    (hc : ∀ c∈children e,c∈forest) (hf : Closed forest) : Closed (e::forest) := by
  intro d hd c hchild
  rcases List.mem_cons.mp hd with he | ht
  · subst d
    exact List.mem_cons_of_mem _ (hc c hchild)
  · exact List.mem_cons_of_mem _ (hf d ht c hchild)

mutual
theorem subcodes_closed (e : Expr) : Closed (subcodes e) := by
  cases e with
  | var i =>
    rw [subcodes]
    intro d hd c hc
    simp only [List.mem_singleton] at hd
    subst d
    simp [children] at hc
  | lit n =>
    rw [subcodes]
    intro d hd c hc
    simp only [List.mem_singleton] at hd
    subst d
    simp [children] at hc
  | nil =>
    rw [subcodes]
    intro d hd c hc
    simp only [List.mem_singleton] at hd
    subst d
    simp [children] at hc
  | pair a b =>
    rw [subcodes]
    apply closed_root
    · intro c hc
      simp [children] at hc
      rcases hc with ha | hb
      · rw [ha]; exact List.mem_append_left _ (self_mem_subcodes a)
      · rw [hb]; exact List.mem_append_right _ (self_mem_subcodes b)
    · exact closed_append (subcodes_closed a) (subcodes_closed b)
  | bin op a b =>
    rw [subcodes]
    apply closed_root
    · intro c hc
      simp [children] at hc
      rcases hc with ha | hb
      · rw [ha]; exact List.mem_append_left _ (self_mem_subcodes a)
      · rw [hb]; exact List.mem_append_right _ (self_mem_subcodes b)
    · exact closed_append (subcodes_closed a) (subcodes_closed b)
  | letE a b =>
    rw [subcodes]
    apply closed_root
    · intro c hc
      simp [children] at hc
      rcases hc with ha | hb
      · rw [ha]; exact List.mem_append_left _ (self_mem_subcodes a)
      · rw [hb]; exact List.mem_append_right _ (self_mem_subcodes b)
    · exact closed_append (subcodes_closed a) (subcodes_closed b)
  | fst e =>
    rw [subcodes]
    apply closed_root
    · intro c hc; simp [children] at hc; subst c; exact self_mem_subcodes e
    · exact subcodes_closed e
  | snd e =>
    rw [subcodes]
    apply closed_root
    · intro c hc; simp [children] at hc; subst c; exact self_mem_subcodes e
    · exact subcodes_closed e
  | isnil e =>
    rw [subcodes]
    apply closed_root
    · intro c hc; simp [children] at hc; subst c; exact self_mem_subcodes e
    · exact subcodes_closed e
  | ite c yes no =>
    rw [subcodes]
    apply closed_root
    · intro d hd
      simp [children] at hd
      rcases hd with hc | hy | hn
      · rw [hc]; exact List.mem_append_left _ (List.mem_append_left _ (self_mem_subcodes c))
      · rw [hy]; exact List.mem_append_left _ (List.mem_append_right _ (self_mem_subcodes yes))
      · rw [hn]; exact List.mem_append_right _ (self_mem_subcodes no)
    · exact closed_append (closed_append (subcodes_closed c) (subcodes_closed yes)) (subcodes_closed no)
  | call label es =>
    rw [subcodes]
    exact closed_root (fun _ hc => mem_listCodes hc) (listCodes_closed es)
termination_by sizeOf e
decreasing_by all_goals simp_wf; all_goals omega

theorem listCodes_closed (es : List Expr) : Closed (listCodes es) := by
  cases es with
  | nil => intro e he; simp [listCodes] at he
  | cons e es =>
    rw [listCodes]
    exact closed_append (subcodes_closed e) (listCodes_closed es)
termination_by sizeOf es
decreasing_by all_goals simp_wf; all_goals omega
end

def pool (p : Program) (entry : Expr) : List Expr := listCodes (entry::p.map Prod.snd)

theorem pool_closed (p : Program) (entry : Expr) : Closed (pool p entry) := listCodes_closed _

theorem entry_mem_pool (p : Program) (entry : Expr) : entry∈pool p entry :=
  mem_listCodes (List.mem_cons_self)

theorem lookup_mem_pool {p : Program} {label : Nat} {body : Expr} (entry : Expr)
    (h : lookup p label=some body) : body∈pool p entry := by
  obtain ⟨record,hfind,hbody⟩ := Option.map_eq_some_iff.mp h
  have hm := List.mem_of_find?_eq_some hfind
  apply mem_listCodes
  apply List.mem_cons_of_mem
  exact List.mem_map.mpr ⟨record,hm,hbody⟩

-- A code position has a bounded natural index, independent of the data input.
theorem finite_code_reference {p : Program} {entry e : Expr} (h : e∈pool p entry) :
    ∃ pc : Fin (pool p entry).length,
      (pool p entry)[pc.val]'pc.isLt=e ∧ pc.val.size≤(pool p entry).length.size := by
  obtain ⟨i,hi,he⟩ := List.mem_iff_getElem.mp h
  exact ⟨⟨i,hi⟩,he,Nat.size_le_size (Nat.le_of_lt hi)⟩

def argumentTails : Expr → List (List Expr)
  | .call _ es => es.tails
  | _ => []

def listPool (p : Program) (entry : Expr) : List (List Expr) :=
  []::(pool p entry).flatMap argumentTails

def labelPool (p : Program) (entry : Expr) : List Nat :=
  (pool p entry).filterMap fun e => match e with | .call label _ => some label | _ => none

def codeWidth (p : Program) (entry : Expr) : Nat :=
  (max (pool p entry).length (max (listPool p entry).length (labelPool p entry).length)).size+1

theorem arguments_mem_listPool {p : Program} {entry : Expr} {label : Nat} {es : List Expr}
    (h : Expr.call label es∈pool p entry) : es∈listPool p entry := by
  apply List.mem_cons_of_mem
  apply List.mem_flatMap.mpr
  exact ⟨.call label es,h,by simp [argumentTails,List.mem_tails]⟩

theorem nil_mem_listPool (p : Program) (entry : Expr) : []∈listPool p entry := List.mem_cons_self

theorem listPool_tail {p : Program} {entry : Expr} {es : List Expr}
    (h : es∈listPool p entry) : es.tail∈listPool p entry := by
  rcases List.mem_cons.mp h with he | ht
  · rw [he]
    exact nil_mem_listPool _ _
  · obtain ⟨e,he,hes⟩ := List.mem_flatMap.mp ht
    cases e <;> simp only [argumentTails] at hes
    all_goals try simp only [List.not_mem_nil] at hes
    case call label args =>
      apply List.mem_cons_of_mem
      apply List.mem_flatMap.mpr
      refine ⟨.call label args,he,?_⟩
      apply (List.mem_tails _ _).mpr
      exact (List.tail_suffix es).trans ((List.mem_tails _ _).mp hes)

theorem call_label_mem {p : Program} {entry : Expr} {label : Nat} {es : List Expr}
    (h : Expr.call label es∈pool p entry) : label∈labelPool p entry :=
  List.mem_filterMap.mpr ⟨.call label es,h,rfl⟩

theorem argument_mem_pool {p : Program} {entry : Expr} {es : List Expr}
    (h : es∈listPool p entry) {e : Expr} (he : e∈es) : e∈pool p entry := by
  rcases List.mem_cons.mp h with hz | ht
  · rw [hz] at he
    simp at he
  · obtain ⟨code,hcode,hes⟩ := List.mem_flatMap.mp ht
    cases code <;> simp only [argumentTails] at hes
    all_goals try simp only [List.not_mem_nil] at hes
    case call label args =>
      have hm : e∈args := List.IsSuffix.subset ((List.mem_tails _ _).mp hes) he
      exact pool_closed p entry (.call label args) hcode e hm

theorem code_index_width {p : Program} {entry e : Expr} (h : e∈pool p entry) :
    ∃ pc : Fin (pool p entry).length, (pool p entry)[pc.val]'pc.isLt=e ∧ pc.val.size≤codeWidth p entry := by
  obtain ⟨pc,hpc,hsize⟩ := finite_code_reference h
  have hw := Nat.size_le_size (Nat.le_max_left (pool p entry).length
    (max (listPool p entry).length (labelPool p entry).length))
  exact ⟨pc,hpc,hsize.trans (by unfold codeWidth; omega)⟩

theorem list_index_width {p : Program} {entry : Expr} {es : List Expr} (h : es∈listPool p entry) :
    ∃ pc : Fin (listPool p entry).length, (listPool p entry)[pc.val]'pc.isLt=es ∧ pc.val.size≤codeWidth p entry := by
  obtain ⟨i,hi,he⟩ := List.mem_iff_getElem.mp h
  have hs := Nat.size_le_size (Nat.le_of_lt hi)
  have hb : (listPool p entry).length≤max (pool p entry).length
      (max (listPool p entry).length (labelPool p entry).length) := le_max_of_le_right (le_max_left _ _)
  have hw := Nat.size_le_size hb
  exact ⟨⟨i,hi⟩,he,hs.trans (by unfold codeWidth; omega)⟩

theorem label_index_width {p : Program} {entry : Expr} {label : Nat} (h : label∈labelPool p entry) :
    ∃ pc : Fin (labelPool p entry).length, (labelPool p entry)[pc.val]'pc.isLt=label ∧ pc.val.size≤codeWidth p entry := by
  obtain ⟨i,hi,he⟩ := List.mem_iff_getElem.mp h
  have hs := Nat.size_le_size (Nat.le_of_lt hi)
  have hb : (labelPool p entry).length≤max (pool p entry).length
      (max (listPool p entry).length (labelPool p entry).length) := le_max_of_le_right (le_max_right _ _)
  have hw := Nat.size_le_size hb
  exact ⟨⟨i,hi⟩,he,hs.trans (by unfold codeWidth; omega)⟩

end SmallDiameterColoring.SIM14.Code
