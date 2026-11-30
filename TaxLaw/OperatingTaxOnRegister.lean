import TaxLaw.StateEntityFeeAndClosing

namespace TaxLaw.IncomeDeductionsLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)

inductive OperatingTaxFacts where
  | sec17935 (facts : PrivilegeYear)
  | sec17937 (facts : MembersLaw.FinalRecord)
  | sec17941 (facts : PrivilegeYear)
  | sec17942 (facts : LLCIncomeFee)
  | sec17944 (facts : MembersLaw.Mail)
  | sec17947 (facts : MembersLaw.FinalRecord)
  | sec17948 (facts : PrivilegeYear)
  | sec17948_3 (facts : MembersLaw.FinalRecord)
  deriving Repr, ToJson, FromJson

def operatingTaxesOnRegister : OperatingTaxFacts → Plan Effect
  | .sec17935 x => ⟨"17935",lpPrivilegeRows x⟩
  | .sec17937 x => ⟨"17937",closedAnnualRows .lp x⟩
  | .sec17941 x => ⟨"17941",llcPrivilegeRows x⟩
  | .sec17942 x => ⟨"17942",annualFeeRows x⟩
  | .sec17944 x => ⟨"17944",mailAfterClosingRows x⟩
  | .sec17947 x => ⟨"17947",closedAnnualRows .llc x⟩
  | .sec17948 x => ⟨"17948",llpPrivilegeRows x⟩
  | .sec17948_3 x => ⟨"17948.3",closedAnnualRows .llp x⟩

def localEntitiesRule := readPlan operatingTaxesOnRegister
theorem localEntities_cases (k : String) (x : OperatingTaxFacts) (v : Judgments Effect) :
    resolve (localEntitiesRule k) x = some v ↔ permits (localEntitiesRule k) x v :=
  prescribed_effect _ _ _

end TaxLaw.IncomeDeductionsLaw
