import TaxLaw.BusinessCreditsInsurancePremiumBillExamples
namespace TaxLaw.BusinessCreditsInsurancePremiumBillLawCases
open Lean

inductive Task where
  | textBusinessCreditsInsurancePremiumBill (facts : BusinessCreditsInsurancePremiumBillLaw.Given)
  deriving Repr, ToJson, FromJson

inductive Answer where
  | textBusinessCreditsInsurancePremiumBill (r : BusinessCreditsInsurancePremiumBillLaw.Disposition)
  deriving Repr

instance : ToJson Answer where
  toJson
    | .textBusinessCreditsInsurancePremiumBill q => toJson q

def run (ask : Task) : Except String Answer := do
  match ask with
  | .textBusinessCreditsInsurancePremiumBill x => return .textBusinessCreditsInsurancePremiumBill (BusinessCreditsInsurancePremiumBillLaw.consequence x)
end TaxLaw.BusinessCreditsInsurancePremiumBillLawCases
