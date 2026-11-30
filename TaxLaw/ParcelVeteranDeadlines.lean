import TaxLaw.VeteranHomeChanges

namespace TaxLaw.IncomeDeductionsLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)

inductive ParcelVeteranDeadlinesFacts where
  | secCA_252_RTC252_1969143 (facts : BenefitProof)
  | secCA_277_RTC277_20214301 (facts : BenefitProof)
  | secCA_273_5_RTC273_5_19979416 (facts : LateOwnerClaim)
  | secCA_276_RTC276_2010328211 (facts : DisabledInstallment)
  | secCA_276_1_RTC276_1_20101501 (facts : ParcelClaims.VeteranClaim)
  | secCA_276_2_RTC276_2_20113519 (facts : ParcelClaims.VeteranClaim)
  | secCA_276_3_RTC276_3_200277524 (facts : ContinuingVeteran)
  | secCA_279_RTC279_20112022 (facts : ContinuingVeteran)
  | secCA_279_5_RTC279_5_198041110 (facts : ErroneousAward)
  deriving Repr, ToJson, FromJson

def veteranFilingPlan : ParcelVeteranDeadlinesFacts → Plan Effect
  | .secCA_252_RTC252_1969143 x => ⟨"CA:252@RTC252.1969143",BenefitProof.rows x⟩
  | .secCA_277_RTC277_20214301 x => ⟨"CA:277@RTC277.20214301",BenefitProof.disabledRows x⟩
  | .secCA_273_5_RTC273_5_19979416 x => ⟨"CA:273.5@RTC273.5.19979416",LateOwnerClaim.ordinaryVeteranRows x⟩
  | .secCA_276_RTC276_2010328211 x => ⟨"CA:276@RTC276.2010328211",DisabledInstallment.rows x⟩
  | .secCA_276_1_RTC276_1_20101501 x => ⟨"CA:276.1@RTC276.1.20101501",delayedRatingRows x⟩
  | .secCA_276_2_RTC276_2_20113519 x => ⟨"CA:276.2@RTC276.2.20113519",newEligibilityRows x⟩
  | .secCA_276_3_RTC276_3_200277524 x => ⟨"CA:276.3@RTC276.3.200277524",ContinuingVeteran.ceaseRows x⟩
  | .secCA_279_RTC279_20112022 x => ⟨"CA:279@RTC279.20112022",ContinuingVeteran.rows x⟩
  | .secCA_279_5_RTC279_5_198041110 x => ⟨"CA:279.5@RTC279.5.198041110",ErroneousAward.rows x⟩

def veteranFilingRule := readPlan veteranFilingPlan
theorem veteranFiling_cases (k : String) (x : ParcelVeteranDeadlinesFacts) (v : Judgments Effect) :
    resolve (veteranFilingRule k) x = some v ↔ permits (veteranFilingRule k) x v :=
  prescribed_effect _ _ _

end TaxLaw.IncomeDeductionsLaw
