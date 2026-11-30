import TaxLaw.ReadingEveryParagraph
import TaxLaw.LastDayForPartnershipAction
import TaxLaw.TaxProcedureDecisions
namespace TaxLaw.HouseholdCreditsLaw
open TaxLaw.CodeConstructionLaw (Norm clause Judgment judge three_judgments Plan sentence Judgments decidePlan coveredRows readPlan right_section_only claimAt decision_at every_effect_iff every_paragraph_answered Interpretation interpretationOf CoversSource every_answer_on_record)
open Lean
open TaxLaw.ReturnsAndCollectionLaw (resolve permits Resolution casesFor resolve_by_cases prescribed_effect)
open California (Date)

inductive AuditForum where
 | taxCourt | district (principalDistrictOrDCIfForeign : Bool) | claims
 deriving Repr,ToJson,FromJson,DecidableEq

structure ReadjustmentSuit where
  mailed : Date
  rescinded : Bool
  petition : Date
  holidays : List Date
  title11SuspensionDays : Nat
  forum : AuditForum
  imputedPlusPenaltiesAndAdditionsCents : Nat
  depositedByFilingCents : Nat
  goodFaithAttempt : Bool
  shortfallTimelyCorrected : Bool
  courtOrderAllows : Bool
  determinationEntered : Option Date
  dismissed : Bool
  deriving Repr,ToJson,FromJson

def finalPetitionDay (s : ReadjustmentSuit) :=
   lastByDays s.mailed (90+s.title11SuspensionDays) s.holidays

def depositRequirement (s : ReadjustmentSuit) :=
  s.forum == .taxCourt || s.depositedByFilingCents≥s.imputedPlusPenaltiesAndAdditionsCents ||
    (s.goodFaithAttempt && s.shortfallTimelyCorrected && s.courtOrderAllows)

def eligibleSuit (s : ReadjustmentSuit) :=
  !s.rescinded && filedWithin s.mailed (finalPetitionDay s) (some s.petition) &&
     s.forum  !=  .district false && depositRequirement s

inductive AuditLimitCases where
 | noticeDelivery (n : PartnershipNotice)
 | petitionCourt (s : ReadjustmentSuit)
 | auditLastDay (y : YearForAudit)
 deriving Repr,ToJson,FromJson

def limitationPlan : AuditLimitCases → Plan AuditOutcome
 | .noticeDelivery n =>
   ⟨"US:6231",[
    [clause True False (.instruct "Mail each notice both to the partnership and its representative.")],
    [clause True False (.instruct "Give notice of initiation, including partner shares.")],
    [clause True False (.instruct "Give notice of proposed partnership adjustment.")],
    [clause True False (.instruct "Give notice of final partnership adjustment."),
     clause True False (.check (mayMailFinal n))],
    [clause n.eitherLastKnownAddress False (.instruct "Final notice sufficient even if the partnership terminated."),
     clause True False (.instruct "Include administrative adjustment proceedings.")],
    [clause True False (displayLimit (last6235 true n.window)),
     clause True False (.check (proposalValid n))],
    [clause n.window.noticeProposed.isSome False (.deadline (minFinalDay n))],
    [clause True False (displayLimit (last6235 false n.window))],
    [clause n.priorFinalAndPetitionForSameYear n.fraudMalfeasanceOrMaterialMisrepresentation (.instruct "Bar a second final notice for the year.")],
    [clause n.rescissionWithConsent False (.instruct "Rescinded notice loses effect and cannot support a 6234 suit.")]]⟩
 | .petitionCourt s =>
   let allowed := eligibleSuit s
   ⟨"US:6234",[
    [clause True False (.deadline (finalPetitionDay s)),
     clause True False (.check (allowed))],
    [clause True False (.check (allowed && s.forum == .taxCourt))],
    [clause True False (.check (allowed && s.forum == .district true))],
    [clause True False (.check (allowed && s.forum == .claims))],
    [clause (s.forum ≠ .taxCourt) False (.cents s.imputedPlusPenaltiesAndAdditionsCents),
     clause True False (.check (depositRequirement s))],
    [clause (s.forum ≠ .taxCourt ∧ s.depositedByFilingCents>0) False (.instruct "While deposited, do not treat as tax paid except for chapter 67.")],
    [clause allowed False (.instruct "Jurisdiction over all partnership-related items for the year, allocations and penalty applicability.")],
    [clause (allowed ∧ s.determinationEntered.isSome) False (.instruct "Court decision or judgment is reviewable and effective as of entry."),
     clause (allowed ∧ s.determinationEntered.isSome) False (.deadline s.determinationEntered)],
    [clause s.dismissed s.rescinded (.instruct "Enter an order deeming the final adjustment correct.")]]⟩
 | .auditLastDay y =>
   ⟨"US:6235",[
    [clause True False (displayLimit (last6235 false y))],
    [clause (¬open6235 y) False (.deadline (some (anniversary6235 y)))],
    [clause y.filed.isSome y.only6020b (.deadline y.filed)],
    [clause True False (.deadline (some y.dueWithoutExtensions))],
    [clause y.validAAR.isSome False (.deadline y.validAAR)],
    [clause y.completeModification.isSome False (.deadline (windowFromModification y))],
    [clause y.noticeProposed.isSome False (.deadline (windowFromProposal y))],
    [clause (¬y.chronologicalAgreements.isEmpty) False (.instruct "Honor each agreement made while the period including prior extensions was open."),
     clause (¬y.chronologicalAgreements.isEmpty) False (displayLimit (last6235 false y))],
    [clause y.fraudIntent False .forever],
    [clause y.largeOmission6501e1AorC False (.deadline (some (Procedure.months (anniversaryBase y) 72)))],
    [clause y.filed.isNone False .forever],
    [clause y.only6020b False .forever],
    [clause y.information6501c8Minimum.isSome False (.deadline y.information6501c8Minimum)],
    [clause y.listed6501c10Minimum.isSome False (.deadline y.listed6501c10Minimum)]]⟩

def missedDeposit (venue : AuditForum) : ReadjustmentSuit :=
   ⟨⟨2027,3,1⟩,false,⟨2027,5,28⟩,[],0,venue,1000000,999999,true,true,false,none,false⟩

theorem one_cent_deposit :
   eligibleSuit (missedDeposit .taxCourt) ∧ ¬eligibleSuit (missedDeposit .claims) ∧
   eligibleSuit {missedDeposit .claims with courtOrderAllows:=true} := by decide +kernel

theorem rescission_bars_suit (s : ReadjustmentSuit) (h : s.rescinded) :
   eligibleSuit s=false := by simp [eligibleSuit,h]


abbrev AuditLimitCasesOutcome := Judgments AuditOutcome
abbrev partnershipLitigationRule := readPlan limitationPlan

theorem partnershipLitigation_cases (k : String) (x : AuditLimitCases) (v : AuditLimitCasesOutcome) :
    resolve (partnershipLitigationRule k) x=some v ↔ permits (partnershipLitigationRule k) x v :=
  prescribed_effect (partnershipLitigationRule k) x v
end TaxLaw.HouseholdCreditsLaw
