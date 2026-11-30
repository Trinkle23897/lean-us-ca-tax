import TaxLaw.AdministeringDistrictTax
namespace TaxLaw.StateProcedureLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)

inductive DistrictTaxPowerQuestion where
  | ca7251 (facts : DistrictTerm)
  | ca7251x1 (facts : TaxOrdinance)
  | ca7252 (facts : DistrictTerm)
  | ca7253 (facts : DistrictTerm)
  | ca7262x3 (facts : DedicatedDistrict)
  | ca7285 (facts : TaxOrdinance)
  | ca7285x3 (facts : TaxOrdinance)
  | ca7285x5 (facts : TaxOrdinance)
  | ca7285x8 (facts : DedicatedDistrict)
  | ca7285x9 (facts : TaxOrdinance)
  | ca7285x91 (facts : TaxOrdinance)
  | ca7285x92 (facts : TaxOrdinance)
  deriving Repr, ToJson, FromJson

def districtTaxPowerPlan : DistrictTaxPowerQuestion → Plan Effect
  | .ca7251 x => districtTermRows "7251" x
  | .ca7251x1 x => ordinaryTaxRows "7251.1" x
  | .ca7252 x => districtTermRows "7252" x
  | .ca7253 x => districtTermRows "7253" x
  | .ca7262x3 x => dedicatedDistrictRows "7262.3" x
  | .ca7285 x => ordinaryTaxRows "7285" x
  | .ca7285x3 x => ordinaryTaxRows "7285.3" x
  | .ca7285x5 x => ordinaryTaxRows "7285.5" x
  | .ca7285x8 x => dedicatedDistrictRows "7285.8" x
  | .ca7285x9 x => ordinaryTaxRows "7285.9" x
  | .ca7285x91 x => ordinaryTaxRows "7285.91" x
  | .ca7285x92 x => ordinaryTaxRows "7285.92" x

abbrev districtTaxPowerRule := readPlan districtTaxPowerPlan
theorem districtTaxPower_cases (key : String) (x : DistrictTaxPowerQuestion) (v : Judgments Effect) :
    resolve (districtTaxPowerRule key) x = some v ↔ permits (districtTaxPowerRule key) x v :=
  prescribed_effect _ _ _

inductive DistrictOperationAndChallengeQuestion where
  | ca7262x2 (facts : DistrictAgreement)
  | ca7265 (facts : DistrictAgreement)
  | ca7270 (facts : DistrictAgreement)
  | ca7270x5 (facts : DistrictValidation)
  deriving Repr, ToJson, FromJson

def districtOperationAndChallengePlan : DistrictOperationAndChallengeQuestion → Plan Effect
  | .ca7262x2 x => districtContractRows "7262.2" x
  | .ca7265 x => districtContractRows "7265" x
  | .ca7270 x => districtContractRows "7270" x
  | .ca7270x5 x => districtValidationRows "7270.5" x

abbrev districtOperationAndChallengeRule := readPlan districtOperationAndChallengePlan
theorem districtOperationAndChallenge_cases (key : String) (x : DistrictOperationAndChallengeQuestion) (v : Judgments Effect) :
    resolve (districtOperationAndChallengeRule key) x = some v ↔ permits (districtOperationAndChallengeRule key) x v :=
  prescribed_effect _ _ _

end TaxLaw.StateProcedureLaw
