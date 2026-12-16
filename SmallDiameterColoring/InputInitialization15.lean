import SmallDiameterColoring.HeapCost14
import SmallDiameterColoring.PropagationValues14

namespace SmallDiameterColoring.CommonMemory14
open SIM14

-- A paid serialization recipe into the EXISTING heap. This is not a parser
-- from an arbitrary binary stream and is not a new CPU or Eval instruction.
def inputWeight15 : Value → Nat
  | .nil => 1
  | .nat n => n.size+1
  | .pair a b => inputWeight15 a+inputWeight15 b+1

structure Initialized15 where
  memory : Heap
  root : Nat
  cost : Nat

def initialize15 (h : Heap) : Value → Initialized15
  | .nil => ⟨h,0,1⟩
  | .nat n => let a := allocate h (.atom n); ⟨a.memory,a.address,a.cost+n.size+1⟩
  | .pair x y =>
    let a := initialize15 h x
    let b := initialize15 a.memory y
    let c := allocate b.memory (.pair a.root b.root)
    ⟨c.memory,c.address,a.cost+b.cost+c.cost+1⟩

inductive InputBuild15 : Heap → Value → Heap → Nat → Nat → Prop where
  | nil (h) : InputBuild15 h .nil h 0 1
  | atom {h n allocResult} (alloc : Allocates (.atom n) h allocResult) :
      InputBuild15 h (.nat n) allocResult.memory allocResult.address (allocResult.cost+n.size+1)
  | pair {h h1 h2 a b pa pb ca cb allocResult}
      (left : InputBuild15 h a h1 pa ca) (right : InputBuild15 h1 b h2 pb cb)
      (alloc : Allocates (.pair pa pb) h2 allocResult) :
      InputBuild15 h (.pair a b) allocResult.memory allocResult.address (ca+cb+allocResult.cost+1)

theorem initialize_trace15 (h : Heap) (v : Value) :
    InputBuild15 h v (initialize15 h v).memory (initialize15 h v).root (initialize15 h v).cost := by
  induction v generalizing h with
  | nil => exact .nil h
  | nat n => exact .atom (allocate_trace h (.atom n))
  | pair a b ia ib => exact .pair (ia h) (ib _) (allocate_trace _ _)

theorem initialize_representation15 (h : Heap) (v : Value) :
    Represents (initialize15 h v).memory (initialize15 h v).root v ∧
      Growth h (initialize15 h v).memory (inputWeight15 v) := by
  induction v generalizing h with
  | nil => exact ⟨.nil,(growth_refl h).mono (by simp [inputWeight15])⟩
  | nat n => exact ⟨allocate_represents_atom h n,
      allocate_growth_atom h n (n.size+1) (by omega) (by omega)⟩
  | pair a b ia ib =>
    obtain ⟨ra,ga⟩ := ia h
    obtain ⟨rb,gb⟩ := ib (initialize15 h a).memory
    have liveA := ra.extend gb.extends
    have gp := allocate_growth_pair (initialize15 (initialize15 h a).memory b).memory
      (initialize15 h a).root (initialize15 (initialize15 h a).memory b).root
      liveA.address_bound rb.address_bound
    refine ⟨allocate_represents_pair liveA rb,?_⟩
    convert ga.trans (gb.trans gp) using 1 <;> simp only [inputWeight15] <;> omega

theorem initialize_cost15 (h : Heap) (v : Value) (B : Nat)
    (hw : WidthFits B h) (room : h.length+inputWeight15 v ≤ B) :
    (initialize15 h v).cost ≤ inputWeight15 v*(accessBudget B+B+10) := by
  induction v generalizing h with
  | nil => dsimp only [initialize15,inputWeight15]; omega
  | nat n =>
    have hc : (Cell.atom n).bits ≤ 2*B+3 := by
      change n.size+3 ≤ 2*B+3
      change h.length+(n.size+1) ≤ B at room
      omega
    have ac := allocate_cost_uniform B h (.atom n) hw (by change h.length+(n.size+1) ≤ B at room; omega) hc
    change (allocate h (.atom n)).cost+n.size+1 ≤ (n.size+1)*(accessBudget B+B+10)
    change h.length+(n.size+1) ≤ B at room
    nlinarith
  | pair a b ia ib =>
    obtain ⟨ra,ga⟩ := initialize_representation15 h a
    obtain ⟨rb,gb⟩ := initialize_representation15 (initialize15 h a).memory b
    change h.length+(inputWeight15 a+inputWeight15 b+1) ≤ B at room
    have ha : h.length+inputWeight15 a ≤ B := by omega
    have wa := ga.widthFits hw ha
    have la := ga.length_bound
    have hb : (initialize15 h a).memory.length+inputWeight15 b ≤ B := by omega
    have wb := gb.widthFits wa hb
    have lb := gb.length_bound
    have leftLive := ra.extend gb.extends
    have pa := leftLive.address_bound
    have pb := rb.address_bound
    have spa := pointer_size_le_self (initialize15 h a).root
    have spb := pointer_size_le_self (initialize15 (initialize15 h a).memory b).root
    have cell : (Cell.pair (initialize15 h a).root (initialize15 (initialize15 h a).memory b).root).bits ≤ 2*B+3 := by
      change (initialize15 h a).root.size+(initialize15 (initialize15 h a).memory b).root.size+3 ≤ 2*B+3
      omega
    have ac := allocate_cost_uniform B (initialize15 (initialize15 h a).memory b).memory
      (.pair (initialize15 h a).root (initialize15 (initialize15 h a).memory b).root)
      wb (by omega) cell
    have ca := ia h hw ha
    have cb := ib (initialize15 h a).memory wa hb
    change (initialize15 h a).cost+(initialize15 (initialize15 h a).memory b).cost+
      (allocate (initialize15 (initialize15 h a).memory b).memory
        (.pair (initialize15 h a).root (initialize15 (initialize15 h a).memory b).root)).cost+1 ≤ 
      (inputWeight15 a+inputWeight15 b+1)*(accessBudget B+B+10)
    nlinarith

theorem inputWeight_list15 (xs : List Value) (W : Nat) (hw : ∀v∈xs,inputWeight15 v ≤ W) :
    inputWeight15 (listVal xs) ≤ 1+xs.length*(W+1) := by
  induction xs with
  | nil => simp [listVal,inputWeight15]
  | cons x xs ih =>
    have hh := hw x (by simp)
    have ht := ih (fun v hv => hw v (by simp [hv]))
    change inputWeight15 x+inputWeight15 (listVal xs)+1 ≤ 1+(xs.length+1)*(W+1)
    nlinarith

def graphInputValue15 {n : Nat} (g : Exec.EGraph n) (s : Exec.State n) : Value :=
  listVal [Propagation.edgesVal g,Propagation.stateVal s,.nat n]

def inputBudget15 (n : Nat) : Nat := 20*(n+5)^3

theorem graph_input_weight15 {n : Nat} (g : Exec.EGraph n) (s : Exec.State n)
    (hs : s.length ≤ 3*n) (he : g.edges.length ≤ n*n) :
    inputWeight15 (graphInputValue15 g s) ≤ inputBudget15 n := by
  have hedges : inputWeight15 (Propagation.edgesVal g) ≤ 1+g.edges.length*(2*n+4) := by
    have hw : ∀ v∈g.edges.map (fun e => Propagation.pairVal (Propagation.indexPair e)), inputWeight15 v ≤ 2*n+3 := by
      intro v hv
      obtain ⟨e,he,rfl⟩ := List.mem_map.mp hv
      have a := e.1.isLt
      have b := e.2.isLt
      have sa := pointer_size_le_self e.1.val
      have sb := pointer_size_le_self e.2.val
      dsimp only [Propagation.indexPair,Propagation.pairVal,inputWeight15]
      omega
    have hh := inputWeight_list15 _ _ hw
    simpa only [Propagation.edgesVal,Propagation.pairsVal,List.map_map,List.length_map,Nat.add_assoc,Nat.reduceAdd] using hh
  have hstate : inputWeight15 (Propagation.stateVal s) ≤ 1+s.length*(n+6) := by
    have hw : ∀ v∈s.map (fun e => Propagation.pairVal (Propagation.indexPair e)), inputWeight15 v ≤ n+5 := by
      intro v hv
      obtain ⟨e,he,rfl⟩ := List.mem_map.mp hv
      have a := e.1.isLt
      have b := e.2.isLt
      have sa := pointer_size_le_self e.1.val
      have sb := pointer_size_le_self e.2.val
      dsimp only [Propagation.indexPair,Propagation.pairVal,inputWeight15]
      omega
    have hh := inputWeight_list15 _ _ hw
    simpa only [Propagation.stateVal,Propagation.pairsVal,List.map_map,List.length_map,Nat.add_assoc,Nat.reduceAdd] using hh
  have hn := pointer_size_le_self n
  have le := Nat.mul_le_mul_right (2*n+4) he
  have ls := Nat.mul_le_mul_right (n+6) hs
  dsimp only [graphInputValue15,listVal,List.foldr,inputWeight15]
  unfold inputBudget15
  nlinarith

theorem graph_input_initialization15 {n : Nat} (g : Exec.EGraph n) (s : Exec.State n)
    (hs : s.length ≤ 3*n) (he : g.edges.length ≤ n*n) :
    let init := initialize15 [] (graphInputValue15 g s)
    InputBuild15 [] (graphInputValue15 g s) init.memory init.root init.cost ∧
      EnvRoot init.memory [Propagation.edgesVal g,Propagation.stateVal s,.nat n] init.root ∧
      init.cost ≤ inputBudget15 n*(1024*(inputBudget15 n+4)^5+inputBudget15 n+11) ∧
      bits init.memory ≤ inputBudget15 n*(2*inputBudget15 n+5)+1 := by
  let v := graphInputValue15 g s
  let W := inputWeight15 v
  let B := 1+W
  obtain ⟨rep,growth⟩ := initialize_representation15 [] v
  have hw : WidthFits B ([] : Heap) := by intro c hc; contradiction
  have room : ([] : Heap).length+W ≤ B := by simp [B]
  have cc := initialize_cost15 [] v B hw room
  have wb := growth.widthFits hw room
  have hb := bits_le_of_width (initialize15 [] v).memory (2*B+3) (fun c hc => wb.cell_bound c hc)
  have hl := growth.length_bound
  have wa := graph_input_weight15 g s hs he
  have ab : accessBudget B ≤ overhead B := by unfold overhead; omega
  have ob := overhead_polynomial B
  have ob' : overhead B ≤ 1024*(inputBudget15 n+4)^5 := by
    have hh : B+3 ≤ inputBudget15 n+4 := by dsimp [B,W,v]; omega
    exact ob.trans (Nat.mul_le_mul_left 1024 (Nat.pow_le_pow_left hh 5))
  have cap : accessBudget B+B+10 ≤ 1024*(inputBudget15 n+4)^5+inputBudget15 n+11 := by
    dsimp [B,W,v] at *
    omega
  have cost := cc.trans (Nat.mul_le_mul (show W ≤ inputBudget15 n from wa) cap)
  refine ⟨initialize_trace15 [] v,rep,cost,?_⟩
  have lm : (initialize15 [] v).memory.length ≤ inputBudget15 n := by
    have hh : (initialize15 [] v).memory.length ≤ inputWeight15 (graphInputValue15 g s) := by simpa [v] using hl
    exact hh.trans wa
  have bm : 2*B+3 ≤ 2*inputBudget15 n+5 := by dsimp [B,W,v]; omega
  have hm := Nat.mul_le_mul lm bm
  exact hb.trans (by omega)

end SmallDiameterColoring.CommonMemory14
