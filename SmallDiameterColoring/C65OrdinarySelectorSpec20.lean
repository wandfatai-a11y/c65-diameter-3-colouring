import SmallDiameterColoring.C65OrdinaryB3Scan20
import SmallDiameterColoring.C65Preliminary18

namespace SmallDiameterColoring.D3C65.Ordinary20
open Exec D3 Preliminary18 Parameters18 SIM14 SIM14.Propagation
set_option maxRecDepth 10000
set_option maxHeartbeats 3000000

def b4PairsSpec20 (n : Nat) : List (Fin n×Fin n) :=
  (List.finRange n).flatMap (fun v => (List.finRange n).map (fun z => (v,z)))

def b4FindSpec20 {n : Nat} (G : EGraph n) (s : State n) (D E : Nat) : Option (Fin n×Fin n) :=
  (b4PairsSpec20 n).find? (fun pair => decide (Ternary s pair.1 ∧ Ternary s pair.2 ∧ pair.1≠pair.2 ∧
    (if G.graph.Adj pair.1 pair.2 then D else E)≤b4Count G s pair.1 pair.2))

def selectParts20 {n : Nat} (G : EGraph n) (s : State n) (D E : Nat) : Option (Choice18 n) :=
  ((Sampling.findB1 G s D).map Choice18.b1).or
    (((Exec.findB2 G s E).map Choice18.b2).or
      (((b3Find20 G s E).map Choice18.b3).or
        ((b4FindSpec20 G s D E).map (fun pair => Choice18.b4 pair.1 pair.2))))

def choiceVal20 {n : Nat} : Choice18 n → Value
  | .b1 v => .pair (.nat 1) (.nat v.val)
  | .b2 v => .pair (.nat 2) (.nat v.val)
  | .b3 v => .pair (.nat 3) (.nat v.val)
  | .b4 v z => .pair (.nat 4) (pairVal (indexPair (v,z)))

def choiceOptionVal20 {n : Nat} : Option (Choice18 n) → Value
  | none => .nil
  | some c => .pair (choiceVal20 c) .nil

theorem choices_pairs20 (n : Nat) : choices18 n=
    (List.finRange n).map Choice18.b1++(List.finRange n).map Choice18.b2++
      (List.finRange n).map Choice18.b3++(b4PairsSpec20 n).map (fun pair => Choice18.b4 pair.1 pair.2) := by
  simp only [choices18,b4PairsSpec20,List.map_flatMap,List.map_map,Function.comp_def]

theorem select_parts_exact20 {n : Nat} (G : EGraph n) (s : State n) :
    select18 G s=selectParts20 G s (delta18 (mu s)) (longThreshold18 (mu s)) := by
  unfold select18
  rw [choices_pairs20]
  simp only [List.find?_append,List.find?_map,Function.comp_def]
  unfold selectParts20 Sampling.findB1 Exec.findB2 b3Find20 b4FindSpec20
  simp only [Eligible18,Option.or_assoc]

end SmallDiameterColoring.D3C65.Ordinary20
