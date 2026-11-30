import TaxLaw.ExcludingRetrofitFromTaxBase

namespace TaxLaw.CorporateEarningsLaw
open Lean (ToJson FromJson)
open CodeConstructionLaw (Plan Judgments readPlan)
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)

inductive InstallationAndRetrofitQuery where
  | tax70 (x : RealEstateLaw.ImprovementEvent)
  | tax72 (x : Build.Filing × California.Date)
  | tax73 (x : SiteSystemDates)
  | tax74 (x : RealEstateLaw.ImprovementEvent)
  | tax74z3 (x : RealEstateLaw.ImprovementEvent)
  | tax74z5 (x : RealEstateLaw.ImprovementEvent)
  | tax74z6 (x : RealEstateLaw.ImprovementEvent)
  | tax74z7 (x : ReplacementLaw.Repair)
  | tax74z8 (x : SiteSystemDates)
  deriving Repr, FromJson, ToJson

def excludeNewConstructionPlan : InstallationAndRetrofitQuery → Plan Effect
  | .tax70 x => ⟨"70",constructionEvent x⟩
  | .tax72 x => ⟨"72",fileConstructionRecords x⟩
  | .tax73 x => ⟨"73",solarInstalled x⟩
  | .tax74 x => ⟨"74",fireSystemRows x⟩
  | .tax74z3 x => ⟨"74.3",residentDisabilityWork x⟩
  | .tax74z5 x => ⟨"74.5",retrofitSeismicRows x⟩
  | .tax74z6 x => ⟨"74.6",generalDisabilityWork x⟩
  | .tax74z7 x => ⟨"74.7",hazardRemediation x⟩
  | .tax74z8 x => ⟨"74.8",rainWaterInstalled x⟩

abbrev excludeNewConstructionRule := readPlan excludeNewConstructionPlan
theorem excludeNewConstruction_cases (k : String) (q : InstallationAndRetrofitQuery) (v : Judgments Effect) :
    resolve (excludeNewConstructionRule k) q = some v ↔ permits (excludeNewConstructionRule k) q v :=
  prescribed_effect _ _ _
end TaxLaw.CorporateEarningsLaw
