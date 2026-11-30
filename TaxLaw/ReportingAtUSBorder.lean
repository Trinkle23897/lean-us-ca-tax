import TaxLaw.DurationOfCombinedStatus

namespace TaxLaw.CorporateEarningsLaw
open Lean (ToJson FromJson)
open CodeConstructionLaw (Plan Judgments readPlan)
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)

inductive WaterBoundary where
  | tax25110 (x : EdgeFactsForItem)
  | tax25111 (x : TaxLaw.CompanyGroupLaw.OldContract)
  | tax25111z1 (x : TaxLaw.Multistate.LegacyTransition)
  | tax25112 (x : DiscoveryOfGroup)
  | tax25113 (x : CombinedStatusEvent)
  | tax25114 (x : TaxLaw.CompanyGroupLaw.BoardAudit)
  deriving Repr, FromJson, ToJson

def foreignCombinedReportPlan : WaterBoundary → Plan Effect
  | .tax25110 x => ⟨"25110",edgeScopeRows x⟩
  | .tax25111 x => ⟨"25111",originalEdgeTerm x⟩
  | .tax25111z1 x => ⟨"25111.1",transitionAt1994 x⟩
  | .tax25112 x => ⟨"25112",foreignDiscoveryRows x⟩
  | .tax25113 x => ⟨"25113",combinedStatusRows x⟩
  | .tax25114 x => ⟨"25114",federalAuditTreatment x⟩

abbrev foreignCombinedReportRule := readPlan foreignCombinedReportPlan
theorem foreignCombinedReport_cases (k : String) (q : WaterBoundary) (v : Judgments Effect) :
    resolve (foreignCombinedReportRule k) q = some v ↔ permits (foreignCombinedReportRule k) q v :=
  prescribed_effect _ _ _
end TaxLaw.CorporateEarningsLaw
