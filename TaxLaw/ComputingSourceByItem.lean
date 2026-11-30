import TaxLaw.ResearchApportionment

namespace TaxLaw.CorporateEarningsLaw
open Lean (ToJson FromJson)
open CodeConstructionLaw (Plan Judgments readPlan)
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)

inductive SourceIssue where
  | inside861 (x : ReceiptAllocation)
  | outside862 (x : ReceiptAllocation)
  | mixed863 (x : SourceActivity)
  | presence864 (x : SourceWorkpapers)
  | disposed865 (x : PropertySaleSource)
  deriving Repr, FromJson, ToJson

def internationalSourcesPlan : SourceIssue → Plan Effect
  | .inside861 x => ⟨"US:861",domesticReceiptRows x⟩
  | .outside862 x => ⟨"US:862",foreignReceiptRows x⟩
  | .mixed863 x => ⟨"US:863",activitySourceRows x⟩
  | .presence864 x => ⟨"US:864",sourceWorkpaperRows x⟩
  | .disposed865 x => ⟨"US:865",propertySaleRows x⟩

abbrev internationalSourcesRule := readPlan internationalSourcesPlan
theorem internationalSources_cases (k : String) (q : SourceIssue) (v : Judgments Effect) :
    resolve (internationalSourcesRule k) q = some v ↔ permits (internationalSourcesRule k) q v :=
  prescribed_effect _ _ _
end TaxLaw.CorporateEarningsLaw
