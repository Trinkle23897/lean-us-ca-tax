import TaxLaw.ReadingEveryParagraph
import TaxLaw.ChangesAfterAStateAudit
import TaxLaw.TaxProcedureDecisions
namespace TaxLaw.HouseholdCreditsLaw
open TaxLaw.CodeConstructionLaw (Norm clause Judgment judge three_judgments Plan sentence Judgments decidePlan coveredRows readPlan right_section_only claimAt decision_at every_effect_iff every_paragraph_answered Interpretation interpretationOf CoversSource every_answer_on_record)
open Lean
open TaxLaw.ReturnsAndCollectionLaw (resolve permits Resolution casesFor resolve_by_cases prescribed_effect)
open California (Date)
inductive AuditInTwoPlaces where
 | auditReportCA (q : StateAudit)
 deriving Repr,ToJson,FromJson

def auditCaliforniaPlan : AuditInTwoPlaces → Plan AuditOutcome
 | .auditReportCA q =>
   let f := q.election
   let standard := standardAudit q
   let d := q.dates
   let items := q.shares
   let channel := stateChannel f
   let tax := imposedAtEntity q
   let partners := standard && channel == .partnerReports
   let tier := items.any (fun p => p.indirect || p.kind == .tiered)
   let unitary := items.any (·.unitaryIncludedOriginal)
   let groupRequired := partners && items.any (fun p => !p.indirect && p.nonresidentDirectOnGroup)
   let groupTax := if q.directGroupChanges.isEmpty then none else groupOnAudit q.directGroupChanges
   let revised := standard && q.correctedOverstatement
   let settled := tax && q.properPaymentAndReport
   let approved := standard && mustAllowChange f
   let scope := subjectTo18622_5 f || q.administrativeRequestOrFederalRefund
   ⟨"18622.5",[
    [clause standard False (.instruct "Report each final change for the reviewed year, as prescribed and with sufficient detail to compute California tax."),
     clause standard False (.deadline (sixMonthAudit d))],
    [clause scope False (.instruct "Use the definitions in subdivision (b).")],
    [clause q.administrativeRequestOrFederalRefund False (.instruct "Test administrative requests under IRC 6227 separately from federal refund claims.")],
    [clause scope False (.instruct "Determine California share under 17951 et seq. and 25101 et seq.")],
    [clause standard False (.deadline (some d.final6203))],
    [clause True False (.check (items.any (fun p => !p.indirect)))],
    [clause scope False (.instruct "Include relevant IRS, refund and AAR changes. Determine sign under Parts 10 and 11."),
     clause scope False (.cents (items.map StateShare.federalChangeUnderStateLawCents).sum)],
    [clause True False (.check (f.elected6226))],
    [clause True False (.check (items.any (·.indirect)))],
    [clause True False (.check (f.adjustmentOrCorrectionFromAudit))],
    [clause True False (.check (isPublic f))],
    [clause True False (.check (f.partnership7704))],
    [clause True False (.check (ownedByPTP f.largerOwnershipShare))],
    [clause True False (.check (items.any (·.reallocation)))],
    [clause scope False (.year q.reviewYear)],
    [clause True False (.check (items.any (fun p => p.kind == .tiered)))],
    [clause scope False (.instruct "Apply the partnership-related item definition in 6241(2)(B).")],
    [clause standard (approved ∨ isPublic f) (.instruct "Apply federal subchapter C elections in Parts 10, 10.2 and 11.")],
    [clause (standard ∧ unitary) False (.instruct "Exclude relevant unitary share from PLT. Partner must file its own amended 18622 return.")],
    [clause True False (.check (approved))],
    [clause (approved ∧ wouldPass f) False (.instruct "FTB must grant properly computed entity-payment election.")],
    [clause (approved ∧ ¬wouldPass f) False (.instruct "FTB must grant partner election upon demonstrated collection protection and proper reporting.")],
    [clause (standard ∧ tier) False (.instruct "Apply elections, reporting and payment requirements through tiered and indirect partners.")],
    [clause (standard ∧ tier) False (.deadline (tierDeadline d))],
    [clause tax False (.scaledCents (amountAtEntity q))],
    [clause True False (.check (items.any exemptWithoutUBTI))],
    [clause True False (.check (items.any (·.amended18622AndPaid)))],
    [clause tax False (.scaledCents (taxAtGroup .corporate q.rates items))],
    [clause tax False (.scaledCents (taxAtGroup .individualSource q.rates items))],
    [clause tax False (.scaledCents (taxAtGroup .fullResident q.rates items))],
    [clause tax False (.scaledCents (amountAtEntity q)),
     clause tax False (.instruct "Treat sum as a Part 10 liability due under section 19001.")],
    [clause tax False (.instruct "Apply interest and penalties from the original reviewed-year partnership return due date."),
     clause tax False (.deadline (some d.originalReviewedReturnDue))],
    [clause groupRequired False (.instruct "Amend 18535 group return covering nonresident direct partners and pay additional tax."),
     clause (groupRequired ∧ groupTax.isSome) False (.scaledCents (Int.ofNat (1000*groupTax.getD 0))),
     clause (groupRequired ∧ groupTax.isNone) False (.instruct "Obtain properly determined group tax, or complete qualifying facts."),
     clause partners False (.instruct "Other partners report their share under 18622.")],
    [clause (scope ∧ q.approvedAgreementDisplacesStandardTerms) False (.instruct "Apply the approved alternative agreement's reporting, payment and time requirements.")],
    [clause (standard ∧ d.reported.isSome ∧ ¬normalAuditLimit d) False (displayLimit (lastStateAudit d))],
    [clause (standard ∧ normalAuditLimit d) False (displayLimit (lastStateAudit d))],
    [clause (standard ∧ d.reported.isNone) False (displayLimit (lastStateAudit d))],
    [clause (standard ∧ q.partnerOrEntityFailedAnyRequiredFilingOrPayment) False (.instruct "Direct or indirect partners can still be assessed for taxes owed.")],
    [clause True False (.check (revised))],
    [clause (revised ∧ q.originalAdjustmentPassedThrough) False (.instruct "Pass revision through. Partnership must file or amend.")],
    [clause (revised ∧ ¬q.originalAdjustmentPassedThrough) False (.deadline (limitRefund19311 d)),
     clause (revised ∧ ¬q.originalAdjustmentPassedThrough) False (.cents (refundCeiling18622 q))],
    [clause settled False (.instruct "Payment satisfies corresponding direct and indirect liability. No partner deduction, state credit or refund for that payment."),
     clause q.otherStatePaidOnBehalf False (.instruct "Preserve possible 18001 et seq. credit for payments to another state.")],
    [clause True False (.instruct "FTB standards and procedures are outside Government Code chapter 3.5.")],
    [clause True False (.instruct "FTB may issue implementing regulations, including California share rules.")],
    [clause (standard ∧ isPublic f) False (.instruct "PTP reports direct shares only. Deem federal push-out absent its different-election request."),
     clause (standard ∧ isPublic f ∧ f.otherwiseCompliant) False (.instruct "Subdivision (d)(2) group-return procedure excluded.")],
    [clause True False (.instruct "FTB must consult interested parties regarding de minimis partner burdens.")],
    [clause scope False (.instruct "Reviewed-year state representative alone may act. Partners and indirect partners are bound.")],
    [clause scope q.qualifiedStateRepresentativeInWriting (.instruct "Federal representative acts as state representative."),
     clause (scope ∧ q.qualifiedStateRepresentativeInWriting) False (.instruct "Use the qualified person designated in writing.")],
    [clause True False (.instruct "FTB may establish reasonable qualifications and procedures for a separate state representative.")],
    [clause True False (.check (subjectTo18622_5 f))]]⟩

-- The same income transfer is used in the federal and state ledgers.
-- Assume the corporate share is 50% California and apportioned as
-- entered in corporationReceives. Its approved federal rate is 21%.
def reviewOfTransfer := {shiftedProfit 270 with ledgers:=[earningsMoved]}
def stateCorporatePayment (unitary : Bool) := amountAtEntity (caTransferCase unitary)

theorem two_places_one_transfer :
  reviewImputed reviewOfTransfer=210000*10000 ∧
  stateCorporatePayment false=44200*10000 ∧
  stateCorporatePayment true=0 := by decide +kernel

def originalGroup := CodeConstructionLaw.mixedGroups 680000
def revisedGroup := CodeConstructionLaw.mixedGroups 680001
def crossingCorrection := GroupAdjustment.qualified2025 originalGroup revisedGroup 0 0
def pushedInState : StateAudit :=
   {caTransferCase false with
       election:={validEntityElection with elected6226:=effectivePush (statementSent 20)},
       shares:=[⟨.nonresidentIndividualOrFiduciary,false,true,false,false,false,false,100,100,100⟩],
       directGroupChanges:=[crossingCorrection]}

theorem amended_group_crosses :
   stateChannel pushedInState.election = .partnerReports ∧
   amountAtEntity pushedInState=0 ∧
   groupOnAudit pushedInState.directGroupChanges=some (6800010+123) := by decide +kernel


abbrev AuditInTwoPlacesOutcome := Judgments AuditOutcome
abbrev changesOnStateAuditRule := readPlan auditCaliforniaPlan

theorem changesOnStateAudit_cases (k : String) (x : AuditInTwoPlaces) (v : AuditInTwoPlacesOutcome) :
    resolve (changesOnStateAuditRule k) x=some v ↔ permits (changesOnStateAuditRule k) x v :=
  prescribed_effect (changesOnStateAuditRule k) x v
end TaxLaw.HouseholdCreditsLaw
