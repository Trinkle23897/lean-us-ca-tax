import TaxLaw.DistrictRefundJudgments
namespace TaxLaw.StateProcedureLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)

inductive DistrictTaxInvalidityQuestion where
  | ca7267 (facts : InvalidDistrictFunds)
  | ca7275 (facts : DistrictImpound)
  | ca7276 (facts : CountyRollback)
  | ca7277 (facts : ImpoundClaim)
  | ca7279 (facts : DistrictImpound)
  | ca7279x5 (facts : ImpoundReview)
  | ca7279x6 (facts : ImpoundReview)
  deriving Repr, ToJson, FromJson

def districtTaxInvalidityPlan : DistrictTaxInvalidityQuestion → Plan RegionalEffect
  | .ca7267 x => districtInvalidityRows "7267" x
  | .ca7275 x => impoundAdministrationRows "7275" x
  | .ca7276 x => rollbackRows "7276" x
  | .ca7277 x => invalidPurchaseRows "7277" x
  | .ca7279 x => refundPoolRows "7279" x
  | .ca7279x5 x => impoundWritRows "7279.5" x
  | .ca7279x6 x => impoundWritRows "7279.6" x

abbrev districtTaxInvalidityRule := readPlan districtTaxInvalidityPlan
theorem districtTaxInvalidity_cases (key : String) (x : DistrictTaxInvalidityQuestion) (v : Judgments RegionalEffect) :
    resolve (districtTaxInvalidityRule key) x = some v ↔ permits (districtTaxInvalidityRule key) x v :=
  prescribed_effect _ _ _

end TaxLaw.StateProcedureLaw
