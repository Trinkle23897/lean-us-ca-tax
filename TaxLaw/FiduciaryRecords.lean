import TaxLaw.FranchiseRulemaking
namespace TaxLaw.StateProcedureLaw
open CodeConstructionLaw Lean
open California (Date)

inductive IncomeHolder where
  | lifetimeOfDecedent | estateDuringAdministration | trust | other
  deriving Repr, DecidableEq, ToJson, FromJson
structure FiduciaryNoticeRequest where
  incomeSource : IncomeHolder
  requesterEstateOrTrustFiduciary : Bool
  otherwiseLiableForTaxOrPortion : Bool
  returnMade : Date
  writtenRequestFiled : Option Date
  laterOnReturnDay : Bool
  fiduciaryWrittenWaiver : Option Date
  waiverAfterRequestIfSameDay : Bool
  assessmentNoticeMailed : Option Date
  unassessedCourtProceedingBegan : Option Date
  deriving Repr, ToJson, FromJson
def laterEvent (a b : Date) (laterSameDay : Bool) :=
  a.valid && b.valid && (b.stamp > a.stamp || (b.stamp == a.stamp && laterSameDay))
def usableFiduciaryRequest (p : FiduciaryNoticeRequest) :=
  p.writtenRequestFiled.filter (fun d => p.incomeSource != .other &&
    (p.requesterEstateOrTrustFiduciary || p.otherwiseLiableForTaxOrPortion) &&
    laterEvent p.returnMade d p.laterOnReturnDay)
def fiduciaryDeadline (p : FiduciaryNoticeRequest) :=
  (usableFiduciaryRequest p).map (fun d => Procedure.months d 18)
def requestedWaiver (p : FiduciaryNoticeRequest) :=
  (usableFiduciaryRequest p).any fun d =>
    p.fiduciaryWrittenWaiver.any (fun w => laterEvent d w p.waiverAfterRequestIfSameDay)
def fiduciaryNoticeRows (src : String) (p : FiduciaryNoticeRequest) : Plan Effect :=
  let d := fiduciaryDeadline p
  let endDay := d.getD p.returnMade
  let waiver := requestedWaiver p
  let after := fun (day : Option Date) => day.any (fun x => x.valid && endDay.stamp < x.stamp)
  let effective := d.isSome && !(waiver && p.requesterEstateOrTrustFiduciary && !after p.fiduciaryWrittenWaiver)
  ⟨src,[directRow effective "Mail proposed assessment notices and commence any unassessed court collection proceeding within 18 months." ++
      [clause effective False (.deadline endDay),
       clause (effective && after p.assessmentNoticeMailed) False (.review "Mailing exceeds the nominal period."),
       clause (effective && after p.unassessedCourtProceedingBegan) False (.review "Court commencement exceeds the nominal period.")],
    directRow d.isSome "Fiduciary may waive this limitation in writing after request." ++
      directRow (waiver && !effective) "Subsequent written waiver of this limitation." ++
      [clause (waiver && effective) False (.review "Check waiver authority, identity of requester and effect of any expired limitation.")]]⟩
def trustNoticeCase : FiduciaryNoticeRequest :=
  ⟨.trust,false,true,⟨2025,1,31⟩,some ⟨2025,1,31⟩,true,none,false,some ⟨2026,7,31⟩,none⟩
theorem same_day_successive_requests :
    fiduciaryDeadline trustNoticeCase = some ⟨2026,7,31⟩ ∧
    fiduciaryDeadline {trustNoticeCase with laterOnReturnDay := false} = none ∧
    requestedWaiver {trustNoticeCase with fiduciaryWrittenWaiver := some ⟨2025,2,1⟩} := by decide +kernel

inductive EmployeeOwnership where
  | entireUnincorporated | partner (capital profits totalUnits : Nat) | other
  deriving Repr, ToJson, FromJson
structure RetirementRecord where
  employee401c : Bool
  interest : EmployeeOwnership
  formerOwnerEmployeeUnderRegulation : Bool
  contributionForThisIndividual : Bool
  planTrust401a : Bool
  trustExempt17631 : Bool
  insuranceOrOtherContractUnder403a : Bool
  trusteeOfQualifyingTrust : Bool
  issuerOfContractPurchasedByPlanOrTrust : Bool
  deriving Repr, ToJson, FromJson
def substantialOwnership : EmployeeOwnership → Bool
  | .entireUnincorporated => true
  | .partner capital profits total => max capital profits ≤ total && 10*(max capital profits) > total
  | .other => false
def ownerContribution (p : RetirementRecord) :=
  p.contributionForThisIndividual && ((p.employee401c && substantialOwnership p.interest) ||
    p.formerOwnerEmployeeUnderRegulation)
def ownerPlanRows (src : String) (p : RetirementRecord) : Plan Effect :=
  let paid := ownerContribution p
  let trustPaid := paid && p.planTrust401a && p.trustExempt17631
  let annuity := paid && p.insuranceOrOtherContractUnder403a
  let who := trustPaid || annuity
  let recipient := (trustPaid && p.trusteeOfQualifyingTrust) || (who && p.issuerOfContractPurchasedByPlanOrTrust)
  ⟨src,[directRow recipient "Trustee or contract issuer must file, keep records, identify contracts, funds and accounts, and supply information as FTB prescribes.",
    directRow paid "Contributions paid for an IRC section 401(c)(3) owner-employee.",
    directRow trustPaid "Exempt section 401(a) trust.",directRow annuity "Insurer or other section 403(a) contract issuer.",
    directRow who "Owner-employee must supply prescribed information to the trustee, insurer or other person at the prescribed time."]⟩
theorem partner_ownership_strict :
    !substantialOwnership (.partner 100 100 1000) ∧ substantialOwnership (.partner 0 101 1000) := by decide +kernel

inductive LiabilityDocument where
  | proposedAssessment (finalized : Bool) | taxDue | noticeOfAction (finalized : Bool) | other
  deriving Repr, DecidableEq, ToJson, FromJson
structure TaxYearCase where
  underPart : Bool
  suitYear : Nat
  previouslyDeterminedYear : Option Nat
  action19382Filed : Option Date
  subjectSameTaxpayer : Bool
  defenseYear : Nat
  unpaidCents : Nat
  evidence : LiabilityDocument
  refundYear : Nat
  federalAuditAdjustmentCreatingClaim : Option Date
  adjustmentLaterSameDay : Bool
  deriving Repr, ToJson, FromJson
def documentedDefense (p : TaxYearCase) :=
  p.underPart && p.action19382Filed.any Date.valid && p.subjectSameTaxpayer && p.defenseYear == p.suitYear &&
    p.unpaidCents > 0 && [.proposedAssessment true,.taxDue,.noticeOfAction true].contains p.evidence
def laterAuditClaim (p : TaxYearCase) :=
  p.underPart && p.subjectSameTaxpayer && p.refundYear == p.suitYear &&
    p.action19382Filed.any (fun d => p.federalAuditAdjustmentCreatingClaim.any (fun f => laterEvent d f p.adjustmentLaterSameDay))
def priorDecisionRows (src : String) (p : TaxYearCase) : Plan Effect :=
  let ok := documentedDefense p
  ⟨src,[directRow (p.underPart && p.previouslyDeterminedYear != some p.suitYear) "Different year or absent prior determination excludes res judicata here." ++
      directRow (p.underPart && p.previouslyDeterminedYear == some p.suitYear) "Same-year requirement met. Check other res judicata requirements.",
    directRow ok "FTB shall assert this qualifying unpaid same-year liability in defense in addition to other defenses or relief." ++
      [clause ok False (.cents p.unpaidCents)],
    directRow (ok && p.evidence == .proposedAssessment true) "Final proposed assessment.",
    directRow (ok && p.evidence == .taxDue) "Notice of tax due.",
    directRow (ok && p.evidence == .noticeOfAction true) "Final notice of action.",
    directRow (laterAuditClaim p) "Taxpayer need not assert this subsequent same-year federal audit refund claim in the suit."]⟩
def priorYearCase : TaxYearCase :=
  ⟨true,2024,some 2023,some ⟨2025,4,1⟩,true,2024,70000,.taxDue,2024,some ⟨2025,4,2⟩,false⟩
theorem year_and_document_limits :
    documentedDefense priorYearCase ∧ laterAuditClaim priorYearCase ∧
    !documentedDefense {priorYearCase with evidence := .noticeOfAction false} ∧
    !documentedDefense {priorYearCase with defenseYear := 2023} ∧
    !laterAuditClaim {priorYearCase with refundYear := 2023} := by decide +kernel
end TaxLaw.StateProcedureLaw
