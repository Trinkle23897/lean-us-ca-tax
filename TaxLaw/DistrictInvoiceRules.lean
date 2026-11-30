import TaxLaw.RetailDistrictAmounts
namespace TaxLaw.StateProcedureLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)

inductive LocalSalesAndUseQuestion where
  | ca7205 (facts : RetailSiteOrder)
  | ca7263 (facts : RetailSiteOrder)
  | ca7261 (facts : DistrictInvoice)
  | ca7262 (facts : DistrictInvoice)
  deriving Repr, ToJson, FromJson

def localSalesAndUsePlan : LocalSalesAndUseQuestion → Plan DistrictTaxEffect
  | .ca7205 x => regionalPlaceRows "7205" true x
  | .ca7263 x => regionalPlaceRows "7263" false x
  | .ca7261 x => districtSaleRows "7261" x
  | .ca7262 x => districtUseRows "7262" x

abbrev localSalesAndUseRule := readPlan localSalesAndUsePlan
theorem localSalesAndUse_cases (key : String) (x : LocalSalesAndUseQuestion) (v : Judgments DistrictTaxEffect) :
    resolve (localSalesAndUseRule key) x = some v ↔ permits (localSalesAndUseRule key) x v :=
  prescribed_effect _ _ _

end TaxLaw.StateProcedureLaw
