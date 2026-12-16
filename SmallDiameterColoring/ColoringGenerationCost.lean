import SmallDiameterColoring.SATTerminalCost
import SmallDiameterColoring.FullFamilyEnumeration

namespace SmallDiameterColoring
namespace Sampling

def setColorC {n : Nat} (guess : TwoSAT.ColoringC n) (v : Fin n) (c : Color) : TwoSAT.ColoringC n :=
  fun u => if u=v then (c,1) else let q := guess u; (q.1,q.2+1)

theorem setColorC_value {n : Nat} (guess : TwoSAT.ColoringC n) (v : Fin n) (c : Color) :
    TwoSAT.eraseColoring (setColorC guess v c) = setColor (TwoSAT.eraseColoring guess) v c := by
  funext u
  by_cases h : u=v <;> simp [setColorC,setColor,TwoSAT.eraseColoring,h]

theorem setColorC_bound {n : Nat} (guess : TwoSAT.ColoringC n) (v : Fin n) (c : Color) (Q : Nat)
    (hq : ∀ u, (guess u).2 ≤ Q) (u : Fin n) : (setColorC guess v c u).2 ≤ Q+1 := by
  by_cases h : u=v <;> simp only [setColorC,h,ite_true,ite_false]
  · omega
  · exact Nat.add_le_add_right (hq u) 1

def coloringsC {n : Nat} : List (Fin n) → Costed.Run (List (TwoSAT.ColoringC n))
  | [] => ([fun _ => (0,1)],2)
  | v::vs =>
    let tail := coloringsC vs
    let colors := Exec.ofFnC (fun c : Color => c)
    let result := Costed.flatMapM (fun guess => Costed.mapM (fun c => Costed.ret (setColorC guess v c)) colors.1) tail.1
    (result.1,tail.2+colors.2+result.2+3)

theorem coloringsC_value {n : Nat} (vertices : List (Fin n)) :
    ((coloringsC vertices).1.map TwoSAT.eraseColoring) = colorings vertices := by
  induction vertices with
  | nil => rfl
  | cons v vs ih =>
    simp only [coloringsC,Costed.flatMapM_value,Costed.mapM_value,Costed.ret,
      (Exec.ofFnC_spec _).1,List.map_flatMap,List.map_map,setColorC_value]
    rw [colorings,← ih,List.flatMap_map]
    simp only [Function.comp_def,List.finRange,setColorC_value]

theorem coloringsC_query {n : Nat} (vertices : List (Fin n)) (guess : TwoSAT.ColoringC n)
    (h : guess ∈ (coloringsC vertices).1) : ∀ v, (guess v).2 ≤ vertices.length+1 := by
  induction vertices generalizing guess with
  | nil =>
    have he : guess = fun _ => (0,1) := by simpa only [coloringsC,List.mem_singleton] using h
    subst guess
    intro v
    rfl
  | cons v vs ih =>
    simp only [coloringsC,Costed.flatMapM_value,Costed.mapM_value,Costed.ret] at h
    obtain ⟨tail,htail,h⟩ := List.mem_flatMap.mp h
    obtain ⟨c,hc,rfl⟩ := List.mem_map.mp h
    exact setColorC_bound tail v c (vs.length+1) (ih tail htail)

theorem coloringsC_generation_bound {n : Nat} (vertices : List (Fin n)) :
    (coloringsC vertices).2 ≤ 100*(vertices.length+1)*3^vertices.length := by
  induction vertices with
  | nil => simp [coloringsC]
  | cons v vs ih =>
    have hlen : (coloringsC vs).1.length = 3^vs.length := by
      have hh := congrArg List.length (coloringsC_value vs)
      simpa only [List.length_map,colorings_length] using hh
    have hflat := Costed.flatMapM_bound
      (fun guess => Costed.mapM (fun c => Costed.ret (setColorC guess v c)) (Exec.ofFnC (fun c : Color => c)).1)
      (coloringsC vs).1 13 3 (by
        intro guess hg
        have hm := Costed.mapM_bound (fun c => Costed.ret (setColorC guess v c))
          (Exec.ofFnC (fun c : Color => c)).1 1 (by intro c hc; rfl)
        simp only [(Exec.ofFnC_spec _).1,List.length_ofFn] at hm
        exact ⟨hm,by simp [Costed.mapM_value,(Exec.ofFnC_spec _).1]⟩)
    rw [hlen] at hflat
    simp only [coloringsC,(Exec.ofFnC_spec _).2,List.length_cons,Nat.pow_succ]
    have hpos : 0 < 3^vs.length := Nat.pow_pos (by decide)
    nlinarith

def pinC {n : Nat} (s : Exec.State n) (vertices : List (Fin n)) (guess : TwoSAT.ColoringC n) : Costed.Run (Exec.State n) :=
  Costed.filterM (fun pair =>
    let member := Exec.memC pair.1 vertices
    let color := guess pair.1
    (!member.1 || decide (pair.2=color.1),member.2+color.2+3)) s

theorem pinC_value {n : Nat} (s : Exec.State n) (vertices : List (Fin n)) (guess : TwoSAT.ColoringC n) :
    (pinC s vertices guess).1 = Exec.pin s vertices (TwoSAT.eraseColoring guess) := by
  rw [pinC,Costed.filterM_value]
  apply List.filter_congr
  intro pair hp
  by_cases hm : pair.1 ∈ vertices <;> simp [Exec.memC_result,hm,Exec.pin,TwoSAT.eraseColoring]

theorem pinC_bound {n : Nat} (s : Exec.State n) (vertices : List (Fin n)) (guess : TwoSAT.ColoringC n)
    (Q : Nat) (hq : ∀ v, (guess v).2 ≤ Q) :
    (pinC s vertices guess).2 ≤ s.length*(vertices.length+Q+8)+1 := by
  unfold pinC
  apply Costed.filterM_bound _ s (vertices.length+Q+4)
  intro pair hp
  have hm := Exec.memC_bound pair.1 vertices
  have hg := hq pair.1
  dsimp only
  omega

def pinChildC {n : Nat} (g : Exec.EGraph n) (s : Exec.State n) (vertices : List (Fin n))
    (guess : TwoSAT.ColoringC n) : Costed.Run (Exec.State n) :=
  let pinned := pinC s vertices guess
  let saturated := Exec.saturateC g pinned.1
  (saturated.1,pinned.2+saturated.2+2)

theorem pinChildC_value {n : Nat} (g : Exec.EGraph n) (s : Exec.State n) (vertices : List (Fin n))
    (guess : TwoSAT.ColoringC n) :
    (pinChildC g s vertices guess).1 = Exec.pinChild g s vertices (TwoSAT.eraseColoring guess) := by
  simp only [pinChildC,Exec.saturateC_result,pinC_value,Exec.pinChild]

theorem pinChildC_bound {n : Nat} (g : Exec.EGraph n) (s : Exec.State n) (vertices : List (Fin n))
    (guess : TwoSAT.ColoringC n) (Q : Nat) (hq : ∀ v, (guess v).2 ≤ Q)
    (hs : s.length ≤ 3*n) (he : g.edges.length ≤ n*n) :
    (pinChildC g s vertices guess).2 ≤ s.length*(vertices.length+Q+8)+Exec.polynomial n+3 := by
  have hp := pinC_bound s vertices guess Q hq
  have hl : (pinC s vertices guess).1.length ≤ 3*n := by
    rw [pinC_value]
    exact Nat.le_trans (List.length_filter_le _ _) hs
  have hb := Exec.polynomial_bound g (pinC s vertices guess).1 hl he
  simp only [pinChildC]
  omega

end Sampling
end SmallDiameterColoring
