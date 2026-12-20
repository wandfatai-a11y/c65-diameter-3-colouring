import Round23Memory
import Round23IO
import Round23Trace

namespace SmallDiameterColoring.SIM24.Loader
open SIM14 (Value)
open CommonMemory14
open SIM23 (Counted)
open SIM16.BinaryInput (valueBits)
open SIM16.UnaryAddress (unaryReference unaryReference_length)
open Round23.Memory (heapCode cellCode)
open BinaryEquality10 (frame)
open InputEncoding10 (words)

-- A postfix wire protocol. The atom field is the same framed binary word
-- used by valueBits. No address, heap cell, or result of initialize15 is input.
def wire : Value → List Bool
  | .nil => [false,false]
  | .nat n => false::true::frame n.bits
  | .pair a b => wire a ++ wire b ++ [true]

theorem wire_length (v : Value) : (wire v).length = (valueBits v).length := by
  induction v <;> simp_all [wire,valueBits] <;> omega

def cells (h : Heap) : List Bool := (h.map fun c => true::frame (cellCode c)).flatten

theorem cells_append (h k : Heap) : cells (h++k) = cells h ++ cells k := by
  simp [cells]

theorem public_heap (h : Heap) : heapCode h = cells h ++ [false] := by
  induction h with
  | nil => rfl
  | cons c h ih => simp [heapCode,words,cells,List.append_assoc] at ih ⊢; rw [ih]

inductive Label
  | scan | tag | atomTag | atomBit | takeRight | takeLeft | putRight
  | inc | copyCount | restoreCount | finish | done | fail
  deriving DecidableEq, Fintype, Repr

abbrev Stmt := Turing.TM2.Stmt (fun _ : Fin 6 => Bool) Label (Option Bool)
abbrev Cfg := Turing.TM2.Cfg (fun _ : Fin 6 => Bool) Label (Option Bool)

def go (c : Label) : Stmt := .load (fun _ => none) (.goto (fun _ => c))

def push (k : Fin 6) (b : Bool) (q : Stmt) : Stmt := .push k (fun _ => b) q

def pushBits (k : Fin 6) (bs : List Bool) (q : Stmt) : Stmt :=
  bs.foldr (push k) q

def popCase (k : Fin 6) (empty zero one : Stmt) : Stmt :=
  .pop k (fun _ b => b)
    (.branch Option.isNone empty (.branch (fun b => b.getD false) one zero))

def stuff (bs : List Bool) : List Bool := bs.flatMap (fun b => [true,b])

def heapBits (bs : List Bool) (q : Stmt) : Stmt := pushBits 3 bs q
def payload (bs : List Bool) (q : Stmt) : Stmt := heapBits (stuff bs) q

-- 0 input, 1 pending results, 2 address counter, 3 reverse heap,
-- 4 work stack (right reference or counter), 5 emitted heap.
def program : Label → Stmt
  | .scan => popCase 0 (push 5 false (go .finish)) (go .tag)
      (heapBits [true,true,true] (go .takeRight))
  | .tag => popCase 0 (go .fail) (push 1 true (go .scan))
      (heapBits [true,true,false] (go .atomTag))
  | .atomTag => popCase 0 (go .fail) (heapBits [true,false,false] (go .inc))
      (payload [true] (go .atomBit))
  | .atomBit => popCase 0 (go .fail) (payload [false] (go .atomTag))
      (payload [true] (go .atomTag))
  | .takeRight => popCase 1 (go .fail) (push 4 false (go .takeRight)) (payload [true] (go .takeLeft))
  | .takeLeft => popCase 1 (go .fail) (payload [true,false] (go .takeLeft))
      (payload [false,true] (go .putRight))
  | .putRight => popCase 4 (heapBits (stuff [false,false]++[false]) (go .inc))
      (payload [true,false] (go .putRight)) (go .fail)
  | .inc => push 2 false (push 1 true (go .copyCount))
  | .copyCount => popCase 2 (go .restoreCount) (push 4 false (go .copyCount)) (go .fail)
  | .restoreCount => popCase 4 (go .scan) (push 1 false (push 2 false (go .restoreCount))) (go .fail)
  | .finish => popCase 3 (go .done) (push 5 false (go .finish)) (push 5 true (go .finish))
  | .done | .fail => .halt

def machine : Turing.FinTM2 where
  K := Fin 6
  k₀ := 0
  k₁ := 5
  Γ := fun _ => Bool
  Λ := Label
  main := .scan
  σ := Option Bool
  initialState := none
  m := program

def depth : Stmt → Nat
  | .push _ _ p | .pop _ _ p | .peek _ _ p | .load _ p => 1+depth p
  | .branch _ p q => 1+max (depth p) (depth q)
  | .goto _ | .halt => 1

theorem statement_bound (q : Label) : depth (program q) ≤ 32 := by
  cases q <;> decide

def step := Turing.TM2.step program

def banks (i v k h s o : List Bool) (j : Fin 6) : List Bool :=
  if j=0 then i else if j=1 then v else if j=2 then k else if j=3 then h else if j=4 then s else o

def cfg (c : Label) (i v k h s o : List Bool) : Cfg :=
  ⟨some c,none,banks i v k h s o⟩

def refWord (p : Nat) : List Bool := unaryReference p ++ [true]

def ready (h : Heap) (i v : List Bool) : Cfg :=
  cfg .scan i v (unaryReference h.length) (cells h).reverse [] []

abbrev Steps := Counted (fun a b : Cfg => step a = some b)

private theorem one {a b : Cfg} (h : step a = some b) : Steps 1 a b := .next h (.zero _)

private theorem add {a b c : Cfg} {m n : Nat} (r : Steps m a b) (s : Steps n b c) :
    Steps (m+n) a c := r.compose s

private theorem runTicks {a b : Cfg} {n : Nat} (run : Steps n a b) :
    Nonempty (Turing.EvalsToInTime step a (some b) n) := by
  induction run with
  | zero => exact ⟨Turing.EvalsToInTime.refl _ _⟩
  | next h _ ih =>
    obtain ⟨tail⟩ := ih
    exact ⟨Turing.EvalsToInTime.trans step 1 _ _ _ _ ⟨⟨1,h⟩,le_rfl⟩ tail⟩

private theorem upd0 (i v k h s o x : List Bool) :
    Function.update (banks i v k h s o) 0 x = banks x v k h s o := by
  funext j; fin_cases j <;> simp [banks]
private theorem upd1 (i v k h s o x : List Bool) :
    Function.update (banks i v k h s o) 1 x = banks i x k h s o := by
  funext j; fin_cases j <;> simp [banks]
private theorem upd2 (i v k h s o x : List Bool) :
    Function.update (banks i v k h s o) 2 x = banks i v x h s o := by
  funext j; fin_cases j <;> simp [banks]
private theorem upd3 (i v k h s o x : List Bool) :
    Function.update (banks i v k h s o) 3 x = banks i v k x s o := by
  funext j; fin_cases j <;> simp [banks]
private theorem upd4 (i v k h s o x : List Bool) :
    Function.update (banks i v k h s o) 4 x = banks i v k h x o := by
  funext j; fin_cases j <;> simp [banks]
private theorem upd5 (i v k h s o x : List Bool) :
    Function.update (banks i v k h s o) 5 x = banks i v k h s x := by
  funext j; fin_cases j <;> simp [banks]

macro "stack_step" : tactic => `(tactic|
  simp [step,cfg,program,go,popCase,push,pushBits,heapBits,payload,stuff,
    Turing.TM2.step,Turing.TM2.stepAux,upd0,upd1,upd2,upd3,upd4,upd5,banks])

private theorem stuff_append (a b : List Bool) :
    stuff (a++b) = stuff a ++ stuff b := by simp [stuff]

private theorem atomLoop (bits tail refs counter acc : List Bool) :
    Steps (frame bits).length
      (cfg .atomTag (frame bits++tail) refs counter acc [] [])
      (cfg .inc tail refs counter (false::(stuff (frame bits)).reverse++acc) [] []) := by
  induction bits generalizing acc with
  | nil =>
    change Steps 1 (cfg .atomTag (false::tail) refs counter acc [] [])
      (cfg .inc tail refs counter (false::false::true::acc) [] [])
    exact one (by stack_step)
  | cons b bs ih =>
    have a : Steps 1
        (cfg .atomTag (true::b::(frame bs++tail)) refs counter acc [] [])
        (cfg .atomBit (b::(frame bs++tail)) refs counter (true::true::acc) [] []) :=
      one (by stack_step)
    have z : Steps 1 (cfg .atomBit (b::(frame bs++tail)) refs counter (true::true::acc) [] [])
        (cfg .atomTag (frame bs++tail) refs counter (b::true::true::true::acc) [] []) :=
      one (by cases b <;> stack_step)
    have price : (frame (b::bs)).length = (1+1)+(frame bs).length := by simp [frame]; omega
    rw [price]
    simpa [frame,stuff,List.append_assoc] using
      add (add a z) (ih (b::true::true::true::acc))

private theorem unary_shift (j : Nat) (w : List Bool) :
    unaryReference j ++ false::w = unaryReference (j+1) ++ w := by
  induction j with
  | zero => rfl
  | succ j ih =>
    change false::(unaryReference j++false::w) = false::(unaryReference (j+1)++w)
    rw [ih]

private theorem copyCounter (j : Nat) (input refs acc temp : List Bool) :
    Steps (j+1) (cfg .copyCount input refs (unaryReference j) acc temp [])
      (cfg .restoreCount input refs [] acc (unaryReference j++temp) []) := by
  induction j generalizing temp with
  | zero =>
    apply one
    change step (cfg .copyCount input refs [] acc temp []) =
      some (cfg .restoreCount input refs [] acc temp [])
    stack_step
  | succ j ih =>
    have first : Steps 1
        (cfg .copyCount input refs (false::unaryReference j) acc temp [])
        (cfg .copyCount input refs (unaryReference j) acc (false::temp) []) :=
      one (by stack_step)
    have all := add first (ih (false::temp))
    rw [unary_shift] at all
    convert all using 1 <;> omega

private theorem restoreCounter (j : Nat) (input refs counter acc : List Bool) :
    Steps (j+1) (cfg .restoreCount input refs counter acc (unaryReference j) [])
      (cfg .scan input (unaryReference j++refs) (unaryReference j++counter) acc [] []) := by
  induction j generalizing refs counter with
  | zero => exact one (by change step (cfg .restoreCount input refs counter acc [] []) = some (cfg .scan input refs counter acc [] []); stack_step)
  | succ j ih =>
    have first : Steps 1
        (cfg .restoreCount input refs counter acc (false::unaryReference j) [])
        (cfg .restoreCount input (false::refs) (false::counter) acc (unaryReference j) []) :=
      one (by stack_step)
    have all := add first (ih (false::refs) (false::counter))
    rw [unary_shift,unary_shift] at all
    convert all using 1 <;> omega

private theorem increment (h : Heap) (c : Cell) (input refs : List Bool) :
    Steps (2*h.length+5)
      (cfg .inc input refs (unaryReference h.length) (cells (h++[c])).reverse [] [])
      (ready (h++[c]) input (refWord (h.length+1)++refs)) := by
  let acc := (cells (h++[c])).reverse
  have a : Steps 1 (cfg .inc input refs (unaryReference h.length) acc [] [])
      (cfg .copyCount input (true::refs) (unaryReference (h.length+1)) acc [] []) :=
    one (by simp only [unaryReference,List.replicate_succ]; stack_step)
  have b := copyCounter (h.length+1) input (true::refs) acc []
  have z := restoreCounter (h.length+1) input (true::refs) [] acc
  simp only [List.append_nil] at b z
  have all := add a (add b z)
  have charge : 1+((h.length+1+1)+(h.length+1+1))=2*h.length+5 := by omega
  rw [charge] at all
  simpa [ready,refWord,acc,List.append_assoc] using all

private theorem takeRight (b : Nat) (input refs counter acc scratch : List Bool) :
    Steps (b+1)
      (cfg .takeRight input (refWord b++refs) counter acc scratch [])
      (cfg .takeLeft input refs counter (true::true::acc) (unaryReference b++scratch) []) := by
  induction b generalizing scratch with
  | zero =>
    change Steps 1 (cfg .takeRight input (true::refs) counter acc scratch [])
      (cfg .takeLeft input refs counter (true::true::acc) scratch [])
    exact one (by stack_step)
  | succ b ih =>
    have first : Steps 1 (cfg .takeRight input (false::(refWord b++refs)) counter acc scratch [])
        (cfg .takeRight input (refWord b++refs) counter acc (false::scratch) []) :=
      one (by stack_step)
    have all := add first (ih (false::scratch))
    rw [unary_shift] at all
    convert all using 1 <;> omega

private theorem takeLeft (a : Nat) (input refs counter acc scratch : List Bool) :
    Steps (a+1)
      (cfg .takeLeft input (refWord a++refs) counter acc scratch [])
      (cfg .putRight input refs counter
        ((stuff (frame (unaryReference a)++[true])).reverse++acc) scratch []) := by
  induction a generalizing acc with
  | zero =>
    change Steps 1 (cfg .takeLeft input (true::refs) counter acc scratch [])
      (cfg .putRight input refs counter (true::true::false::true::acc) scratch [])
    exact one (by stack_step)
  | succ a ih =>
    have first : Steps 1 (cfg .takeLeft input (false::(refWord a++refs)) counter acc scratch [])
        (cfg .takeLeft input (refWord a++refs) counter (false::true::true::true::acc) scratch []) :=
      one (by stack_step)
    have all := add first (ih (false::true::true::true::acc))
    have cost : 1+(a+1)=a+1+1 := by omega
    rw [cost] at all
    simpa [refWord,unaryReference,List.replicate_succ,frame,stuff,List.append_assoc] using all

private theorem emitRight (b : Nat) (input refs counter acc : List Bool) :
    Steps (b+1) (cfg .putRight input refs counter acc (unaryReference b) [])
      (cfg .inc input refs counter
        (false::(stuff (frame (unaryReference b)++[false])).reverse++acc) [] []) := by
  induction b generalizing acc with
  | zero =>
    change Steps 1 (cfg .putRight input refs counter acc [] [])
      (cfg .inc input refs counter (false::false::true::false::true::acc) [] [])
    exact one (by stack_step)
  | succ b ih =>
    have first : Steps 1 (cfg .putRight input refs counter acc (false::unaryReference b) [])
        (cfg .putRight input refs counter (false::true::true::true::acc) (unaryReference b) []) :=
      one (by stack_step)
    have all := add first (ih (false::true::true::true::acc))
    have cost : 1+(b+1)=b+1+1 := by omega
    rw [cost] at all
    simpa [unaryReference,List.replicate_succ,frame,stuff,List.append_assoc] using all

private theorem frame_eq_stuff (bs : List Bool) : frame bs = stuff bs++[false] := by
  induction bs with
  | nil => rfl
  | cons b bs ih => simp only [frame,stuff,List.flatMap_cons,List.cons_append,List.nil_append] at ih ⊢; rw [ih]

private theorem cells_singleton (h : Heap) (c : Cell) :
    (cells (h++[c])).reverse = (frame (cellCode c)).reverse++true::(cells h).reverse := by
  rw [cells_append]
  simp [cells,List.append_assoc]

private theorem atomToken (h : Heap) (n : Nat) (tail refs : List Bool) :
    Steps ((frame n.bits).length+2*h.length+7)
      (ready h (wire (.nat n)++tail) refs)
      (ready (h++[.atom n]) tail (refWord (h.length+1)++refs)) := by
  let r := (cells h).reverse
  let k := unaryReference h.length
  have a : Steps 1 (ready h (wire (.nat n)++tail) refs)
      (cfg .tag (true::(frame n.bits++tail)) refs k r [] []) := one (by
      simp only [ready,wire,List.cons_append,k,r]; stack_step)
  have b : Steps 1 (cfg .tag (true::(frame n.bits++tail)) refs k r [] [])
      (cfg .atomTag (frame n.bits++tail) refs k (false::true::true::r) [] []) :=
    one (by stack_step)
  have op := atomLoop n.bits tail refs k (false::true::true::r)
  have endpoint : (cells (h++[.atom n])).reverse =
      false::(stuff (frame n.bits)).reverse++false::true::true::r := by
    rw [cells_singleton, frame_eq_stuff]
    simp [cellCode,stuff,List.append_assoc,r]
  rw [← endpoint] at op
  have all := add (add a b) (add op (increment h (.atom n) tail refs))
  convert all using 1 <;> omega

private theorem pairToken (h : Heap) (a b : Nat) (tail refs : List Bool) :
    Steps (a+2*b+2*h.length+9)
      (ready h (true::tail) (refWord b++refWord a++refs))
      (ready (h++[.pair a b]) tail (refWord (h.length+1)++refs)) := by
  let r := (cells h).reverse
  let k := unaryReference h.length
  have start : Steps 1 (ready h (true::tail) (refWord b++refWord a++refs))
      (cfg .takeRight tail (refWord b++(refWord a++refs)) k (true::true::true::r) [] []) := one (by
      simp only [ready,List.append_assoc,k,r]; stack_step)
  have aRun := takeRight b tail (refWord a++refs) k (true::true::true::r) []
  simp only [List.append_nil] at aRun
  let leftBase := true::true::true::true::true::r
  let rightBase := (stuff (frame (unaryReference a)++[true])).reverse++leftBase
  have bRun := takeLeft a tail refs k leftBase (unaryReference b)
  have result := emitRight b tail refs k rightBase
  have endpoint : (cells (h++[.pair a b])).reverse =
      false::(stuff (frame (unaryReference b)++[false])).reverse++rightBase := by
    rw [cells_singleton, frame_eq_stuff]
    simp [cellCode,words,stuff_append,stuff,List.append_assoc,rightBase,leftBase,r]
  rw [← endpoint] at result
  have all := add start (add aRun (add bRun (add result (increment h (.pair a b) tail refs))))
  convert all using 1 <;> omega

def nodes : Value → Nat
  | .nil => 0
  | .nat _ => 1
  | .pair a b => nodes a+nodes b+1

theorem initialized_length (h : Heap) (v : Value) :
    (initialize15 h v).memory.length = h.length+nodes v := by
  induction v generalizing h with
  | nil => simp [initialize15,nodes]
  | nat n => simp [initialize15,nodes,allocate_memory]
  | pair a b ia ib => simp [initialize15,nodes,allocate_memory,ia,ib,Nat.add_assoc]

theorem input_weight_wire (v : Value) : inputWeight15 v ≤ (wire v).length := by
  induction v with
  | nil => decide
  | nat n => simp [inputWeight15,wire,BinaryEquality10.frame_length,Nat.size_eq_bits_len]; omega
  | pair a b ha hb => simp [wire,inputWeight15]; omega

theorem nodes_weight (v : Value) : nodes v ≤ inputWeight15 v := by
  induction v <;> simp [nodes,inputWeight15] <;> omega

theorem process (v : Value) (h : Heap) (tail refs : List Bool) (B : Nat)
    (size : h.length+nodes v ≤ B) :
    ∃ t, Steps t (ready h (wire v++tail) refs)
      (ready (initialize15 h v).memory tail (refWord (initialize15 h v).root++refs)) ∧
      t ≤ 12*(B+1)*(wire v).length := by
  induction v generalizing h tail refs with
  | nil =>
    have a : Steps 1 (ready h (wire .nil++tail) refs)
        (cfg .tag (false::tail) refs (unaryReference h.length) (cells h).reverse [] []) :=
      one (by simp only [ready,wire,List.cons_append,List.nil_append]; stack_step)
    have b : Steps 1 (cfg .tag (false::tail) refs (unaryReference h.length) (cells h).reverse [] [])
        (ready h tail (true::refs)) := one (by simp only [ready]; stack_step)
    exact ⟨2,add a b,by simp [wire]; omega⟩
  | nat n =>
    refine ⟨_,by simpa [initialize15,allocate_memory,allocate_address] using atomToken h n tail refs,?_⟩
    simp only [wire,List.length_cons,nodes] at size ⊢
    nlinarith [Nat.zero_le B,Nat.zero_le (frame n.bits).length]
  | pair a b ia ib =>
    let left := initialize15 h a
    let right := initialize15 left.memory b
    have la : left.memory.length = h.length+nodes a := initialized_length h a
    have lb : right.memory.length = left.memory.length+nodes b := initialized_length left.memory b
    have ha : h.length+nodes a ≤ B := by simp only [nodes] at size; omega
    have hb : left.memory.length+nodes b ≤ B := by simp only [nodes] at size; omega
    obtain ⟨x, ax, px⟩ := ia h (wire b++true::tail) refs ha
    obtain ⟨y, byRun, py⟩ := ib left.memory (true::tail) (refWord left.root++refs) hb
    have update := pairToken right.memory left.root right.root tail refs
    rw [List.append_assoc] at update
    have leftRef : left.root ≤ left.memory.length := (initialize_representation15 h a).1.address_bound
    have rightRef : right.root ≤ right.memory.length :=
      (initialize_representation15 left.memory b).1.address_bound
    have headCost : left.root+2*right.root+2*right.memory.length+9 ≤ 12*(B+1) := by omega
    have endpoint :
        Steps (x+(y+(left.root+2*right.root+2*right.memory.length+9)))
          (ready h (wire (.pair a b)++tail) refs)
          (ready (initialize15 h (.pair a b)).memory tail
            (refWord (initialize15 h (.pair a b)).root++refs)) := by
      simpa only [wire, initialize15, allocate_memory, allocate_address,List.append_assoc,
        List.cons_append,List.nil_append,left,right] using add ax (add byRun update)
    refine ⟨_,endpoint,?_⟩
    simp only [wire,List.length_append,List.length_singleton]
    exact (Nat.add_le_add px (Nat.add_le_add py headCost)).trans (by ring_nf <;> exact le_rfl)

private theorem finishHeap (rev refs counter out : List Bool) :
    Steps (rev.length+1) (cfg .finish [] refs counter rev [] out)
      (cfg .done [] refs counter [] [] (rev.reverse++out)) := by
  induction rev generalizing out with
  | nil => exact one (by stack_step)
  | cons b bs ih =>
    have first : Steps 1 (cfg .finish [] refs counter (b::bs) [] out)
        (cfg .finish [] refs counter bs [] (b::out)) := one (by cases b <;> stack_step)
    simpa [Nat.add_comm,Nat.add_left_comm,Nat.add_assoc,List.append_assoc] using
      add first (ih (b::out))

def stopped (h : Heap) (root : Nat) : Cfg :=
  ⟨none, none, banks [] (refWord root) (unaryReference h.length) [] [] (heapCode h)⟩

private theorem finishInitial (h : Heap) (root : Nat) :
    Steps ((cells h).length+3) (ready h [] (refWord root)) (stopped h root) := by
  have first : Steps 1 (ready h [] (refWord root))
      (cfg .finish [] (refWord root) (unaryReference h.length) (cells h).reverse [] [false]) :=
    one (by simp only [ready]; stack_step)
  have middle := finishHeap (cells h).reverse (refWord root) (unaryReference h.length) [false]
  rw [List.length_reverse, List.reverse_reverse, ←public_heap] at middle
  have last : Steps 1 (cfg .done [] (refWord root) (unaryReference h.length) [] [] (heapCode h))
      (stopped h root) := one (by simp [step,cfg,program,stopped,Turing.TM2.step,Turing.TM2.stepAux])
  have all := add first (add middle last)
  convert all using 1 <;> omega

private theorem initial_cfg (input : List Bool) : Turing.initList machine input = ready [] input [] := by
  have same : (Turing.initList machine input).stk = banks input [] [] [] [] [] := by
    funext j
    change Fin 6 at j
    fin_cases j <;> rfl
  exact congrArg (fun stk => (⟨some .scan,none,stk⟩ : Cfg)) same

theorem heap_bound (v : Value) :
    (heapCode (initialize15 [] v).memory).length ≤ 200*((wire v).length+1)^2 := by
  let h := (initialize15 [] v).memory
  let L := (wire v).length
  have weight : inputWeight15 v ≤ L := input_weight_wire v
  have size : h.length ≤ L := by
    have len := initialized_length [] v
    have nodes := nodes_weight v
    change h.length = (0:Nat)+_ at len
    omega
  obtain ⟨_,growth⟩ := initialize_representation15 [] v
  have width : WidthFits L h := growth.widthFits (by simp [WidthFits]) (by simpa using weight)
  have pointer : SIM16.UnaryAddress.heapBound h :=
    (SIM16.UnaryAddress.initialize_address_bound v .nil).1
  have code := Round23.Memory.heapCode_length_bound h (2*L+3)
    (fun c hc => width.cell_bound c hc) pointer (by omega)
  exact code.trans (by nlinarith)

/-- Actual run from a single serialized tape. The heap and the root address
are on separate stacks at the endpoint, both in the shared mixed format. -/
theorem load_value (v : Value) :
    let init := initialize15 [] v
    let L := (wire v).length
    ∃ final : Cfg,
      Nonempty (Turing.EvalsToInTime step (Turing.initList machine (wire v))
        (some final) (220*(L+1)^2)) ∧
      step final = none ∧ final.stk 5 = heapCode init.memory ∧
      final.stk 1 = refWord init.root ∧ final.stk 0 = [] ∧ final.stk 3 = [] ∧ final.stk 4 = [] ∧
      InputBuild15 [] v init.memory init.root init.cost := by
  let init := initialize15 [] v
  let L := (wire v).length
  have count : ([] : Heap).length+nodes v ≤ L := by
    simpa using (nodes_weight v).trans (input_weight_wire v)
  obtain ⟨t, run, bound⟩ := process v [] [] [] L count
  simp only [List.append_nil] at run
  have finish := finishInitial init.memory init.root
  have sized := heap_bound v
  rw [public_heap] at sized
  simp only [List.length_append,List.length_singleton] at sized
  have sumCost : t+((cells init.memory).length+3) ≤ 220*(L+1)^2 := by
    change t ≤ 12*(L+1)*L at bound
    change (cells init.memory).length+1 ≤ 200*(L+1)^2 at sized
    nlinarith
  obtain ⟨exec⟩ := runTicks (add run finish)
  have paid : Turing.EvalsToInTime step (ready [] (wire v) []) (some (stopped init.memory init.root))
      (220*(L+1)^2) := ⟨exec.toEvalsTo,exec.steps_le_m.trans sumCost⟩
  rw [← initial_cfg] at paid
  exact ⟨stopped init.memory init.root,⟨paid⟩,
    rfl, by simp [stopped,banks,init], by simp [stopped,banks,init],
    by simp [stopped,banks], by simp [stopped,banks], by simp [stopped,banks],
    initialize_trace15 [] v⟩

#print axioms wire_length
#print axioms statement_bound
#print axioms load_value

end SmallDiameterColoring.SIM24.Loader
