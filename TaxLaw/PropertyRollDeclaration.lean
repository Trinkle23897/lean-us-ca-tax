import TaxLaw.CountyRollExemptions

namespace TaxLaw.IncomeDeductionsLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)

inductive PropertyRollDeclarationFacts where
  | secCA_253_5_RTC253_5_19741107 (facts : HomeTitle)
  | secCA_255_RTC255_19979413 (facts : PositionOnRoll)
  | secCA_255_2_RTC255_2_19916464 (facts : PositionOnRoll)
  | secCA_255_1_RTC255_1_1971147 (facts : ParcelClaims.Defect)
  | secCA_275_RTC275_19979417 (facts : LateOwnerClaim)
  | secCA_256_RTC256_1976681 (facts : ContinuingClaim)
  | secCA_256_5_RTC256_5_1966147 (facts : ContinuingClaim)
  | secCA_256_6_RTC256_6_20036044 (facts : ContinuingClaim)
  | secCA_257_RTC257_20022143 (facts : ContinuingClaim)
  | secCA_257_1_RTC257_1_19833123 (facts : ContinuingClaim)
  | secCA_258_RTC258_1963244 (facts : ContinuingClaim)
  | secCA_259_10_RTC259_10_1974186 (facts : ContinuingClaim)
  | secCA_256_7_RTC256_7_20036045 (facts : AbandonedCemetery)
  | secCA_282_RTC282_1967148 (facts : ParcelClaims.AuditFacts)
  | secCA_285_RTC285_199549912 (facts : ParcelClaims.County)
  | secCA_287_RTC287_20255494 (facts : ParcelClaims.Restoration)
  | secCA_327_RTC327_2023131204 (facts : CountyTaxMap)
  deriving Repr, ToJson, FromJson

def claimLienPlan : PropertyRollDeclarationFacts → Plan Effect
  | .secCA_253_5_RTC253_5_19741107 x => ⟨"CA:253.5@RTC253.5.19741107",HomeTitle.rows x⟩
  | .secCA_255_RTC255_19979413 x => ⟨"CA:255@RTC255.19979413",PositionOnRoll.rows x⟩
  | .secCA_255_2_RTC255_2_19916464 x => ⟨"CA:255.2@RTC255.2.19916464",PositionOnRoll.vetRows x⟩
  | .secCA_255_1_RTC255_1_1971147 x => ⟨"CA:255.1@RTC255.1.1971147",defectiveClaimRows x⟩
  | .secCA_275_RTC275_19979417 x => ⟨"CA:275@RTC275.19979417",LateOwnerClaim.rows x⟩
  | .secCA_256_RTC256_1976681 x => ⟨"CA:256@RTC256.1976681",ContinuingClaim.churchRows x⟩
  | .secCA_256_5_RTC256_5_1966147 x => ⟨"CA:256.5@RTC256.5.1966147",ContinuingClaim.cemeteryRows x⟩
  | .secCA_256_6_RTC256_6_20036044 x => ⟨"CA:256.6@RTC256.6.20036044",ContinuingClaim.cemeteryNoticeRows x⟩
  | .secCA_257_RTC257_20022143 x => ⟨"CA:257@RTC257.20022143",ContinuingClaim.religiousRows x⟩
  | .secCA_257_1_RTC257_1_19833123 x => ⟨"CA:257.1@RTC257.1.19833123",ContinuingClaim.religionNotice x⟩
  | .secCA_258_RTC258_1963244 x => ⟨"CA:258@RTC258.1963244",ContinuingClaim.collegeRows x⟩
  | .secCA_259_10_RTC259_10_1974186 x => ⟨"CA:259.10@RTC259.10.1974186",ContinuingClaim.schoolRows x⟩
  | .secCA_256_7_RTC256_7_20036045 x => ⟨"CA:256.7@RTC256.7.20036045",AbandonedCemetery.rows x⟩
  | .secCA_282_RTC282_1967148 x => ⟨"CA:282@RTC282.1967148",countyDemandRows x⟩
  | .secCA_285_RTC285_199549912 x => ⟨"CA:285@RTC285.199549912",countyAdoptionRows x⟩
  | .secCA_287_RTC287_20255494 x => ⟨"CA:287@RTC287.20255494",exemptRecoveryRows x⟩
  | .secCA_327_RTC327_2023131204 x => ⟨"CA:327@RTC327.2023131204",CountyTaxMap.rows x⟩

def claimLienRule := readPlan claimLienPlan
theorem claimLien_cases (k : String) (x : PropertyRollDeclarationFacts) (v : Judgments Effect) :
    resolve (claimLienRule k) x = some v ↔ permits (claimLienRule k) x v :=
  prescribed_effect _ _ _

end TaxLaw.IncomeDeductionsLaw
