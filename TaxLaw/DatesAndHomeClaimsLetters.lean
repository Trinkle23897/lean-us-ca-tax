import TaxLaw.FamilyTransferOnLaterLiens

namespace TaxLaw.CorporateEarningsLaw
open Lean (ToJson FromJson)
open CodeConstructionLaw (Plan Judgments readPlan)
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)

inductive DatesAndHomeClaimsQuery where
  | tax63z1 (x : FormerHomeTransfer)
  | tax63z2 (x : NewFamilyParcel)
  | tax63z2y2021 (x : NewFamilyParcel)
  deriving Repr, FromJson, ToJson

def familyPropertyTransferDatePlan : DatesAndHomeClaimsQuery → Plan Effect
  | .tax63z1 x => ⟨"63.1",inheritedEarlier x⟩
  | .tax63z2 x => ⟨"63.2",propertyClaimRules true x⟩
  | .tax63z2y2021 x => ⟨"63.2@RTC63.2.20214272",propertyClaimRules false x⟩

abbrev familyPropertyTransferDateRule := readPlan familyPropertyTransferDatePlan
theorem familyPropertyTransferDate_cases (k : String) (q : DatesAndHomeClaimsQuery) (v : Judgments Effect) :
    resolve (familyPropertyTransferDateRule k) q = some v ↔ permits (familyPropertyTransferDateRule k) q v :=
  prescribed_effect _ _ _
end TaxLaw.CorporateEarningsLaw
