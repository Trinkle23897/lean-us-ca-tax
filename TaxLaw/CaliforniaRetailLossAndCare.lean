import TaxLaw.InHomeSupportLevy
namespace TaxLaw.StateProcedureLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)

inductive ChargedOffRetailTaxQuestion where
  | ca6055v2024349 (facts : RetailChargeOff)
  | ca6055v20243410 (facts : RetailChargeOff)
  | ca6203x5v20243411 (facts : RetailChargeOff)
  | ca6203x5v20243412 (facts : RetailChargeOff)
  deriving Repr, ToJson, FromJson

def chargedOffRetailTaxPlan : ChargedOffRetailTaxQuestion → Plan RegionalEffect
  | .ca6055v2024349 x => retailChargeOffRows "CA:6055@RTC6055.2024349" false false x
  | .ca6055v20243410 x => retailChargeOffRows "CA:6055@RTC6055.20243410" false true x
  | .ca6203x5v20243411 x => retailChargeOffRows "CA:6203.5@RTC6203.5.20243411" true false x
  | .ca6203x5v20243412 x => retailChargeOffRows "CA:6203.5@RTC6203.5.20243412" true true x

abbrev chargedOffRetailTaxRule := readPlan chargedOffRetailTaxPlan
theorem chargedOffRetailTax_cases (key : String) (x : ChargedOffRetailTaxQuestion) (v : Judgments RegionalEffect) :
    resolve (chargedOffRetailTaxRule key) x = some v ↔ permits (chargedOffRetailTaxRule key) x v :=
  prescribed_effect _ _ _

inductive HomeSupportSalesApprovalQuestion where
  | ca6150 (facts : CareArrangement)
  | ca6151 (facts : CareArrangement)
  | ca6170 (facts : CareArrangement)
  deriving Repr, ToJson, FromJson

def homeSupportSalesApprovalPlan : HomeSupportSalesApprovalQuestion → Plan RegionalEffect
  | .ca6150 x => careRows "6150" x
  | .ca6151 x => careRows "6151" x
  | .ca6170 x => careRows "6170" x

abbrev homeSupportSalesApprovalRule := readPlan homeSupportSalesApprovalPlan
theorem homeSupportSalesApproval_cases (key : String) (x : HomeSupportSalesApprovalQuestion) (v : Judgments RegionalEffect) :
    resolve (homeSupportSalesApprovalRule key) x = some v ↔ permits (homeSupportSalesApprovalRule key) x v :=
  prescribed_effect _ _ _

end TaxLaw.StateProcedureLaw
