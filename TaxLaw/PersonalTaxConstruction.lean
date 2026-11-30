import TaxLaw.CaliforniaReferenceDates

namespace TaxLaw.IncomeDeductionsLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)

inductive PersonalFrame where
  | ventureFrame (facts : Conform.Venture)
  | pubFrame (facts : PublicPartnershipYear)
  | personalPeriod (facts : Bool × Bool)
  | residentLeg (facts : Assess.Leg)
  | partYearStatus (facts : Assess.YearHere)
  | labor (facts : DefinitionLaw.Work)
  | convention (facts : ChurchBody)
  | insuredParty (facts : Conform.Insurance)
  | rdpTreatment (facts : Conform.PartnershipStatus)
  | stateIncorporation (facts : StateIRCUse)
  | preReform (facts : PreReformBasis)
  | timingAct (facts : Conform.Dates)
  | relatedSources (facts : Bool)
  | priceSeries (facts : Nat × Bool)
  deriving Repr, ToJson, FromJson

def personalFrameRows : PersonalFrame → Plan Effect
  | .ventureFrame x => ⟨"17008",ventureRoles x⟩
  | .pubFrame x => ⟨"17008.5",publicPartnershipRows x⟩
  | .personalPeriod x => ⟨"17010",computationYear x⟩
  | .residentLeg x => ⟨"17014",residentLegRows x⟩
  | .partYearStatus x => ⟨"17015.5",changedYearRows x⟩
  | .labor x => ⟨"17020.12",employeeRows x⟩
  | .convention x => ⟨"17020.15",churchConvention x⟩
  | .insuredParty x => ⟨"17020.6",policyCoverageRows x⟩
  | .rdpTreatment x => ⟨"17021.7",registeredPartnerRows x⟩
  | .stateIncorporation x => ⟨"17024.5",personalIncorporation x⟩
  | .preReform x => ⟨"17029.5",priorLawRows x⟩
  | .timingAct x => ⟨"17034",defaultActRows x⟩
  | .relatedSources x => ⟨"17037",relatedToPIT x⟩
  | .priceSeries x => ⟨"17038",cpiSeriesRows x⟩

def stateTaxFrameRule := readPlan personalFrameRows
theorem stateTaxFrame_cases (k : String) (x : PersonalFrame) (v : Judgments Effect) :
    resolve (stateTaxFrameRule k) x = some v ↔ permits (stateTaxFrameRule k) x v :=
  prescribed_effect _ _ _

end TaxLaw.IncomeDeductionsLaw
