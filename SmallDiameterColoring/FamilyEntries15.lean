import SmallDiameterColoring.FamilyBaseEntries15
import SmallDiameterColoring.PreparedFamilyProgram15

namespace SmallDiameterColoring.SIM14.Family15

def familyConstructionEntries15 : Program := [
  (287,lengthBody),(288,sampleUnionBody),(289,acceptedAdapterBody),(290,acceptedLoopBody),
  (291,acceptedBody),(292,inversionRowBody),(293,inversionRootBody),(294,inversionFlatBody),
  (295,samplingRootBody),(296,samplingFlatBody),(297,preparedFamilyBody15),(298,reversalAdapterBody)]

-- The 44 concrete entries of unit C. Common code, rules/capacity, terminal SAT
-- and the article wrapper 299 are composed by the global catalogue exactly once.
def familyEntries15 : Program := familyBaseEntries15++familyConstructionEntries15

end SmallDiameterColoring.SIM14.Family15
