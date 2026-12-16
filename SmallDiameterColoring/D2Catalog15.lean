import SmallDiameterColoring.D2Node15
import SmallDiameterColoring.FamilyEntries15
import SmallDiameterColoring.CapacityCatalog15
import SmallDiameterColoring.OutputSerialization15
import SmallDiameterColoring.InputPairing15
import SmallDiameterColoring.D2InputBoot15

namespace SmallDiameterColoring.SIM14.D2Program15
open Arithmetic Parameters Propagation Family15 SAT Capacity15 Output15 Input15

set_option maxHeartbeats 10000000
set_option maxRecDepth 8192

-- Each explicit label occurs once. The preserved 32-entry table is reused;
-- copied partial catalogues are deliberately not concatenated again.
def parameterEntries15 : Program := [
  (102,cubeScanBody),(103,cubeCeilBody),(106,rBody),(107,dBody),(108,eBody),
  (109,cutoffBody),(110,trialsBody),(111,trialPrimeBody),(112,findPrimeBody),
  (113,certifiedModuliBody),(114,serializeBody15),(115,rowsBody15),(118,pairInputBody15)]

def solverEntries15 : Program := [
  (160,basesBody15),(161,negativesBody15),(162,crossRowBody15),(163,crossBody15),
  (164,eliminateBody15),(165,literalsBody15),(166,atomUniverseBody15),(167,atomEqBody15),
  (168,clauseEqBody15),(169,clauseMemBody15),(170,filterMemBody15),
  (171,canonicalBody15),(172,solveBody15)]

def reductionEntries15 : Program := [
  (174,viewBody15),(175,avoidBody15),(176,vertexClauseBody15),(177,edgeColorBody15),
  (178,edgeClausesBody15),(179,vertexLoopBody15),(180,edgeLoopBody15),(181,reduceBody15),
  (182,terminalBody15),(183,decodeBody15),(184,lookupBody15),(185,materializeBody15),
  (186,materializeScanBody15),(187,lookupMapBody15)]

def leafEntries15 : Program := [
  (188,leafTrialBody15),(189,leafFindBody15),(190,leafBody15),
  (191,ternaryAdapterBody15),(192,ternaryFilterBody15),(193,ternaryVerticesBody15)]

-- A closed first-order program, containing only the common language's syntax.
def d2Program15 : Program := Catalog.extendedProgram++ruleEntries15++parameterEntries15++
  solverEntries15++reductionEntries15++leafEntries15++familyEntries15++capacityEntries15++
  [(299,fullFamilyBody15)]++orchestrationEntries15++[(357,inputBootBody15)]

theorem d2_program_length15 : d2Program15.length=167 := by rfl

theorem d2_program_labels_unique15 : (d2Program15.map Prod.fst).Nodup := by decide

-- Every code-availability field is discharged by finite lookup. No execution,
-- source answer or operational budget is assumed in this record.
theorem d2_catalog_code15 : NodeCode15 d2Program15 := by
  iterate 20 (all_goals (try constructor))
  all_goals rfl

theorem closed_complete_materialized_execution15 {n : Nat}
    (g : Exec.EGraph n) (s : Exec.State n) (hs : s.length≤3*n) (he : g.edges.length≤n*n) :
    BoundedRun d2Program15 [edgesVal g,stateVal s,.nat n] articleMaterializedBody15
      (outputValue15 (Sampling.articleMaterializedDataC g s).1)
      (materializedFactor15 d2Program15 n (nodeFactor15 d2Program15 n)*
        ((Sampling.articleMaterializedDataC g s).2+1)^2) :=
  complete_materialized_execution15 d2Program15 d2_catalog_code15 rfl rfl rfl rfl rfl g s hs he

theorem closed_input_boot_execution15 {n : Nat}
    (g : Exec.EGraph n) (s : Exec.State n) (hs : s.length≤3*n) (he : g.edges.length≤n*n) :
    BoundedRun d2Program15 [wireValue15 g s] inputBootBody15
      (outputValue15 (Sampling.articleMaterializedDataC g s).1)
      ((materializedFactor15 d2Program15 n (nodeFactor15 d2Program15 n)+
        100*(d2Program15.length+1)*(n+5)^2)*((Sampling.articleMaterializedDataC g s).2+1)^2) :=
  input_boot_execution15 d2Program15 d2_catalog_code15 rfl rfl rfl rfl rfl rfl rfl rfl g s hs he

end SmallDiameterColoring.SIM14.D2Program15
