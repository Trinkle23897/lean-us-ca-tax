import TaxLaw.TransferAssessments

namespace TaxLaw.IncomeDeductionsLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)

inductive EstateMeasure where
  | decedent2001 (facts : TransferBase)
  | unused2010 (facts : TransferBase)
  | value2051 (facts : TransferBase)
  | file6018 (facts : EstateFiling)
  | due6075 (facts : EstateFiling)
  | gifts13301 (facts : Legacy.CreditComparison)
  | pickup13302 (facts : Legacy.CreditComparison)
  | mandate13303 (facts : Bool)
  | multi13303 (facts : Legacy.CreditComparison)
  | credit13304 (facts : Legacy.CreditComparison)
  deriving Repr, ToJson, FromJson

def estatePayable : EstateMeasure → Plan Effect
  | .decedent2001 x => ⟨"US:2001",estateRateRows x⟩
  | .unused2010 x => ⟨"US:2010",deathCreditRows x⟩
  | .value2051 x => ⟨"US:2051",taxableEstateRow x⟩
  | .file6018 x => ⟨"US:6018",estateFilingRows x⟩
  | .due6075 x => ⟨"US:6075",estateDueRows x⟩
  | .gifts13301 x => ⟨"13301",prohibitsTransferTax x⟩
  | .pickup13302 x => ⟨"13302",pickupRows x⟩
  | .mandate13303 x => ⟨"CA:13303@RTC13303.1982",administerStateEstate x⟩
  | .multi13303 x => ⟨"CA:13303@RTC13303.1982153515",allocatedHere x⟩
  | .credit13304 x => ⟨"13304",allocatedHere x⟩

def unifiedEstateRule := readPlan estatePayable
theorem unifiedEstate_cases (k : String) (x : EstateMeasure) (v : Judgments Effect) :
    resolve (unifiedEstateRule k) x = some v ↔ permits (unifiedEstateRule k) x v :=
  prescribed_effect _ _ _

end TaxLaw.IncomeDeductionsLaw
