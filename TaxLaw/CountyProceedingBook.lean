import TaxLaw.NoticeAndRedemption

namespace TaxLaw.IncomeDeductionsLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)

inductive LocalProceeding where
  | escapeBalance (facts : EscapeAudit)
  | witnessCounty (facts : ReductionWitness)
  | alternates (facts : SittingBoard)
  | challengeMember (facts : MemberChallenge)
  | countiesAppeal (facts : JointCounties)
  | fileAfterNotice (facts : PublicationEvidence)
  | retainPosting (facts : PublicationEvidence)
  | collectJune (facts : JuneRoll)
  | publishDistrict (facts : SalePublicationCost)
  | costJudge (facts : SalePublicationCost)
  | retainCertificate (facts : RedemptionRecord)
  | licenseRenewal (facts : LocalVehicleFee)
  deriving Repr, ToJson, FromJson

def countyHearingPlan : LocalProceeding → Plan Effect
  | .escapeBalance x => ⟨"533",auditResult533 x⟩
  | .witnessCounty x => ⟨"1609.5",witnessLine x⟩
  | .alternates x => ⟨"1622.5",temporaryBoards x⟩
  | .challengeMember x => ⟨"1624.4",hearingRecusal x⟩
  | .countiesAppeal x => ⟨"1751",jointBoards x⟩
  | .fileAfterNotice x => ⟨"3364",publicationLines x⟩
  | .retainPosting x => ⟨"3374",publicationLines x⟩
  | .collectJune x => ⟨"3437",lastJuneLine x⟩
  | .publishDistrict x => ⟨"3703",publicationChoice true x⟩
  | .costJudge x => ⟨"3798.1",publicationChoice false x⟩
  | .retainCertificate x => ⟨"4107",retentionLine x⟩
  | .licenseRenewal x => ⟨"11153",firstSurcharge x⟩

def localProceedingRule := readPlan countyHearingPlan
theorem localProceeding_cases (k : String) (x : LocalProceeding) (v : Judgments Effect) :
    resolve (localProceedingRule k) x = some v ↔ permits (localProceedingRule k) x v :=
  prescribed_effect _ _ _

end TaxLaw.IncomeDeductionsLaw
