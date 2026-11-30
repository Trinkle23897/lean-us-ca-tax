import TaxLaw.DischargedLiability

namespace TaxLaw.IncomeDeductionsLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)

inductive NonwageClaims where
  | secUS_123 (facts : ProtectedLaw.LossOfUse)
  | secUS_139 (facts : AssistanceEvent)
  | secUS_139M (facts : Disaster.FirePayment)
  | sec17138_8 (facts : FireStructure)
  | sec17139_2 (facts : Disaster.Claim × SettlementOffice)
  | sec17139_3 (facts : Disaster.Claim × SettlementOffice)
  | sec17140_5 (facts : Redress.SCRA × Bool × Bool)
  | sec17142_5 (facts : Uniform.Hazard)
  | secUS_112 (facts : MonthlyService)
  | secUS_134 (facts : Benefit134)
  | sec17144 (facts : StateAttributes)
  | sec17144_5 (facts : ExclusionLaw.Discharge)
  | sec17144_8 (facts : CanceledEducation)
  | sec17145 (facts : ProtectedLaw.Declaration × Option ProtectedLaw.OneAsset)
  deriving Repr, ToJson, FromJson

def claimsByYear : NonwageClaims → Plan Effect
  | .secUS_123 x => ⟨"US:123",lossOfUseLines x⟩
  | .secUS_139 x => ⟨"US:139",disasterAidRows x⟩
  | .secUS_139M x => ⟨"US:139M",relief139M x⟩
  | .sec17138_8 x => ⟨"17138.8",protectedFireLines x⟩
  | .sec17139_2 x => ⟨"17139.2",localFireRows false x⟩
  | .sec17139_3 x => ⟨"17139.3",localFireRows true x⟩
  | .sec17140_5 x => ⟨"17140.5",scraRows x⟩
  | .sec17142_5 x => ⟨"17142.5",designatedRows x⟩
  | .secUS_112 x => ⟨"US:112",servicePayRows x⟩
  | .secUS_134 x => ⟨"US:134",allowanceRows x⟩
  | .sec17144 x => ⟨"17144",liabilityRows x⟩
  | .sec17144_5 x => ⟨"17144.5",mortgageRows x⟩
  | .sec17144_8 x => ⟨"17144.8",loanTermsRows x⟩
  | .sec17145 x => ⟨"17145",portfolioInterest x⟩

def incidentRowsRule := readPlan claimsByYear
theorem incidentRows_cases (k : String) (x : NonwageClaims) (v : Judgments Effect) :
    resolve (incidentRowsRule k) x = some v ↔ permits (incidentRowsRule k) x v :=
  prescribed_effect _ _ _

end TaxLaw.IncomeDeductionsLaw
