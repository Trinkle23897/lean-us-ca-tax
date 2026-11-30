import TaxLaw.DeductionsOfLifeInsurer

namespace TaxLaw.CorporateEarningsLaw
open Insurers
open ReturnsAndCollectionLaw (Resolution resolve permits prescribed_effect)

def reportedLifeYearRule (k : String) (x : DomesticLifeYear) : Option (Resolution DomesticLifeBill) :=
  if ["US:11","US:801","US:803","US:804","US:805","US:807","US:808","US:811","US:812",
      "US:816","US:817","US:818","US:843","US:848"].contains k then
    (lifeYearTax x).map (fun r => .onlyWhen true r r) else none
theorem reportedLifeYear_cases (k : String) (x : DomesticLifeYear) (v : DomesticLifeBill) :
    resolve (reportedLifeYearRule k) x = some v ↔ permits (reportedLifeYearRule k) x v :=
  prescribed_effect _ _ _

def documentedLife (pension variablePolicy : Bool) (closing : Nat) : DomesticLifeYear :=
  let q := lifeDemo pension closing variablePolicy
  let b := {q.lifeBook with otherwiseAllowedDRDSubjectToShare := 0}
  let stock : CarrierStock :=
    {payer := .otherCompany,earningsBeginYear := 2025,payerShareBP := 0,fullyQualifying243Or245b := 0,
     eligibleOrdinary50 := 40000,earningsAndNominalRatesVerified := true}
  ⟨{q with lifeBook := b},lifePremiums,annualHolder,stock,50000,0,0,true⟩
def life2025 := documentedLife true false 1450000
def grossLifeExample := (life2025.premiums,life2025.beforeSpecialDeductions.lifeBook)
def acceleratedLife (exchanged : Bool) := {life2025 with holder := changedHolder exchanged}
def carrierFederalCents (x : DomesticLifeYear) := (lifeYearTax x).map (·.statement.federalCents)
set_option maxRecDepth 60000 in
theorem disclosed_life_matches_summary :
    (lifeYearTax life2025).map (·.statement) = (lifeTax (lifeDemo true)).toOption ∧
    (lifeYearTax life2025).map (·.ordinaryDeductionCents) = some 1400000 := by
  constructor <;> decide +kernel
set_option maxRecDepth 60000 in
theorem exchange_preserves_policy_vintage :
    (lifeYearTax (acceleratedLife true)).map (·.policyholderDeduction) = some 20500 ∧
    carrierFederalCents (acceleratedLife true) = (carrierFederalCents (acceleratedLife false)).map (·+514500) := by
  constructor <;> decide +kernel
end TaxLaw.CorporateEarningsLaw
