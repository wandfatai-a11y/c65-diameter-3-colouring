import SmallDiameterColoring.C65GainMacroPost21
import SmallDiameterColoring.C65GainCanonicalDomains21
import SmallDiameterColoring.C65GainCatalogBridge21
import SmallDiameterColoring.C65OrdinaryParameterCatalog20
import SmallDiameterColoring.C65GainSamplingWholeSource21

namespace SmallDiameterColoring.D3C65.Gain.Control21
open Exec SIM14 SIM14.Propagation SIM14.Family15 SIM14.Arithmetic SIM14.Parameters SIM14.Catalog20
open Physical19 Physical20 SamplingRAM21 SamplingRAM20 SamplingCost19 Ordinary20

/-- [n,raw domains,ALL tables]. The canonical-domain conversion is executed and
paid before invoking the shared geometric sampler. All callbacks have fixed
labels; source states, source forests and counters are absent from the input. -/
def macroEntryBody21 : Expr := .letE (.call 13012 [.var 0,.var 1])
  (.letE (.call 9606 [.var 1,.var 3])
    (.letE (.call 15 [.var 1,.var 2])
      (.letE (.call 9335 [.var 0])
        (.letE (.call 9340 [.var 1])
          (.letE (.call 12005 [.var 3,.var 4,.var 5,.var 1,.var 0,.var 7])
            (.call 13112 [.var 0,.var 6,.var 8]))))))

def macroEntryEntries21 : Program := [(13113,macroEntryBody21)]
def macroEntryProgram21 : Program := macroPostProgram21++canonicalDomainsEntries21++parameterProgram20++macroEntryEntries21

/-- Syntactic linking obligations only. Each component already supplies its
actual execution derivation; the concrete catalog discharges these fields. -/
structure MacroEntryCode21 (P : Program) : Prop where
  canonical : PreservesLookup20 canonicalDomainsProgram21 P
  shadow : PreservesLookup20 shadowProgram20 P
  whole : PreservesLookup20 sampleForestGainProgram21 P
  post : PreservesLookup20 macroPostProgram21 P
  h0 : lookup P 0=some memPairBody
  h14 : lookup P 14=some muScanBody
  h15 : lookup P 15=some muBody
  h100 : lookup P 100=some appendBody
  h101 : lookup P 101=some rangeBody
  h104 : lookup P 104=some logBody
  h110 : lookup P 110=some trialsBody
  h111 : lookup P 111=some trialPrimeBody
  h112 : lookup P 112=some findPrimeBody
  h9333 : lookup P 9333=some sqrtLoopBody20
  h9334 : lookup P 9334=some sqrtBody20
  h9335 : lookup P 9335=some primeValueBody19
  h9340 : lookup P 9340=some cutoffExpr20
  h9606 : lookup P 9606=some shadowBody20
  h12005 : lookup P 12005=some sampleForestGainBody21
  h13012 : lookup P 13012=some canonicalDomainsBody21
  h13112 : lookup P 13112=some macroPostBody21

end SmallDiameterColoring.D3C65.Gain.Control21
