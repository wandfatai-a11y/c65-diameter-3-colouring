import SmallDiameterColoring.C65GainLeafTrial21
import SmallDiameterColoring.C65GainTargetSource21
import SmallDiameterColoring.C65OrdinaryControlSource20

namespace SmallDiameterColoring.D3C65.Gain.Control21
open Exec SIM14 SIM14.Family15 Physical19 Physical20 Phase18
set_option maxRecDepth 12000
set_option maxHeartbeats 2000000

theorem terminal_colors_query21 {n : Nat} (w : TerminalWitness n) :
    (List.finRange n).map w.query=w.colors := by
  apply List.ext_getElem
  · simp only [List.length_map,List.length_finRange,w.length_eq]
  · intro i h1 h2
    simp [TerminalWitness.query]

theorem flat_ternary_vertices_source21 {n : Nat} (s : Flat19 n) :
    Sampling.ternaryVertices s.domains=Sampling.ternaryVertices (encodedState (decode19 s)) := by
  unfold Sampling.ternaryVertices
  apply List.filter_congr
  intro u member
  exact Bool.eq_iff_iff.mpr (by simpa only [decide_eq_true_eq] using gain_ternary_source20 s u)

theorem gain_leaf_trial_source21 {n : Nat} (s : Flat19 n) (seeds : List (Fin n))
    (a : Sampling.ColoringData n) :
    gainLeafTrial21 s seeds a=
      ((terminal (sampleChild (decode19 s) seeds (TwoSAT.eraseColoring a.query))).map TerminalWitness.query).map
        (fun f => (List.finRange n).map f) := by
  rw [gainLeafTrial21,guarded_output_source20,sample_child_source21,Option.map_map]
  congr 1
  funext w
  exact (terminal_colors_query21 w).symm

def gainLeafData21 {n : Nat} (s : Flat19 n) : Option (List Color) :=
  let seeds:=Sampling.ternaryVertices s.domains
  ((Sampling.coloringsDataC seeds).1).findSome? (gainLeafTrial21 s seeds)

theorem gain_leaf_data_source21 {n : Nat} (s : Flat19 n) :
    gainLeafData21 s=(Solver18.leaf18 (decode19 s)).map (fun f => (List.finRange n).map f) := by
  let seeds:=Sampling.ternaryVertices s.domains
  let guesses:=(Sampling.coloringsDataC seeds).1
  have natural:∀(gs:List (Sampling.ColoringData n)),
      gs.findSome? (gainLeafTrial21 s seeds)=
      (gs.findSome? (fun a => (terminal (sampleChild (decode19 s) seeds
        (TwoSAT.eraseColoring a.query))).map TerminalWitness.query)).map
          (fun f => (List.finRange n).map f) := by
    intro gs
    induction gs with
    | nil => rfl
    | cons a gs ih =>
        cases found:terminal (sampleChild (decode19 s) seeds (TwoSAT.eraseColoring a.query)) <;>
          simp [List.findSome?_cons,gain_leaf_trial_source21,found,ih]
  have data:=natural guesses
  have mapped:=Sampling.coloringsDataC_value seeds
  have bridge:guesses.findSome? (fun a => (terminal (sampleChild (decode19 s) seeds
      (TwoSAT.eraseColoring a.query))).map TerminalWitness.query)=
      (Sampling.colorings seeds).findSome? (fun guess => (terminal (sampleChild (decode19 s) seeds guess)).map TerminalWitness.query) := by
    rw [←mapped,OrdinaryControl20.find_some_map20]
  rw [bridge] at data
  simpa only [gainLeafData21,Solver18.leaf18,←flat_ternary_vertices_source21 s,seeds,guesses] using data

end SmallDiameterColoring.D3C65.Gain.Control21
