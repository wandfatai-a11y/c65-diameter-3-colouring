import SmallDiameterColoring.C65GainPathBranches21

namespace SmallDiameterColoring.D3C65.Gain.Physical21
open Exec D3 Physical19 Physical20 Phase18 SIM14 SIM14.Propagation SIM14.Catalog20 SIM14.Family15
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000

theorem b1_preliminary_polynomial21 {n : Nat} (s : Flat19 n) (hl:s.domains.length≤3*n) :
    b1PreliminaryFee21 s≤10^40*(n+10)^16 := by
  have child:=gain_b1_children_polynomial20 s hl
  have plen:preliminaryProgram21.length=215:=rfl
  have fixed:b1PreliminaryFee21 s=216*gainB1ChildrenFee20 s+13192 := by
    unfold b1PreliminaryFee21 mapSameBranchesFee21 loopFactor
    rw [plen]
  rw [fixed]
  calc
    _≤216*(10^30*(n+10)^14)+13192 := by gcongr
    _≤10^40*(n+10)^16 := by ring_nf;omega

theorem path_preliminary_polynomial21 {n : Nat} (s : Flat19 n) (v : Fin n) (hl:s.domains.length≤3*n) :
    pathPreliminaryFee21 s v≤10^50*(n+10)^22 := by
  have target:=gain_path_targets_polynomial21 s hl
  have plen:pathTargetsProgram21.length=211:=rfl
  rw [plen] at target
  have choose:=gain_choose_color_polynomial20 s (pathTargetsList21 s v) (path_targets_nodup21 s v) hl
  have short:=gain_short_child_polynomial20 s hl
  have long:=gain_child_polynomial20 s hl
  have plen2:preliminaryProgram21.length=215:=rfl
  have fixed:pathPreliminaryFee21 s v=216*(gainPathTargetsFee21 s+
      gainChooseColorFee20 s (pathTargetsList21 s v).length+gainShortChildFee20 s+gainChildFee20 s)+10141 := by
    unfold pathPreliminaryFee21 mapSameBranchesFee21 loopFactor
    rw [plen2]
  rw [fixed]
  calc
    _≤216*(10^30*(211+1)*(n+10)^14+10^45*(n+10)^20+10^25*(n+10)^12+10^20*(n+10)^12)+10141 := by gcongr
    _≤10^50*(n+10)^22 := by ring_nf;omega

end SmallDiameterColoring.D3C65.Gain.Physical21
