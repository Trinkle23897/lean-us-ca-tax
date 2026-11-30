import TaxLaw.FranchisePaymentPlans
namespace TaxLaw.StateProcedureLaw
open CodeConstructionLaw
open California (Date)
open California.Statute (plusDays)

def enteringInstallments (q : InstallmentAccount) : List (List (Norm Effect)) :=
  let p := q.proposal
  let transfer := validPlanDates q
  let person := transfer && p.individual && personalPlanPart p.part
  let required := mandatoryInstallment p
  let prior := priorPaymentCompliance p
  let may := transfer && discretionaryInstallment p
  [[clause may False (.instruction "Hardship and facilitated full or partial collection permit agreed installments, including additions, interest, fees, penalties and related amounts."),
    clause (may || (person && required == some true)) False (.cents (entireProposalDebt p)),
    clause (!transfer) False (.review "Check coverage, calendar dates and disposition of this offer.")],
   [clause (person && required == some true) False (.instruction "FTB must agree to full payment in installments based on circumstances at the offer date."),
    clause (person && required.isNone) False (.review "Obtain FTB's finding on inability to pay in full when due.")],
   [clause person (p.liabilityBeforeIncidentalsCents > 2500000)
      (.instruction "Aggregate liability net of statutory incidentals does not exceed $25,000.")],
   [clause person (!Additions.clean false prior)
      (.instruction "No specified default in the preceding five taxable years by this taxpayer or a spouse liable on the joint return.")],
   directRow (person && prior.anyMissedReturn) "A required Part 10 or 10.2 return was missed.",
   directRow (person && prior.defaultedOnAgreement) "A term of an earlier agreement for covered liability was breached.",
   directRow (person && p.requestedInformationSubmitted && p.unableToPayWhenDueFinding == some true)
      "Required information submitted and inability to pay in full when due found.",
   directRow (person && p.fullPaymentRequiredInMonths.any (· ≤ 60)) "Terms require full payment within five years.",
   directRow (person && p.agreesToComply) "Taxpayer agrees to comply with Parts 10 and 10.2 throughout the agreement."]
def changingInstallments (q : InstallmentAccount) : List (List (Norm Effect)) :=
  let old := validPlanDates q && oldInstallmentAgreement q
  let modern := validPlanDates q && !old && exercisedBy q.today q.agreed
  let act := activeAct q
  let done := effectiveInstallmentAct q
  let exempt := act.any (fun a => a.mutualConsent || exercisedBy a.date q.jeopardyFinding)
  let early := done.any (fun a => a.change == .terminate && exercisedBy a.date q.jeopardyFinding)
  let voided := old && done.any (fun a => endedByChange a && a.oldTermsBreached && !a.ftbDeterminesReasonableCause)
  let modernGround (test : InstallmentAct → Bool) (name : String) := directRow (modern && act.any test) name
  let overdue := (act.map (·.otherUnpaidOnDueDateCents)).getD 0
  let altered := modern && done.any (fun a => !endedByChange a)
  let hasNotice := act.any advanceNotice30
  let reason := act.any (·.explainsReason)
  [[clause voided False (.instruction "Unexcused noncompliance voids the prior agreement and accelerates all tax, interest and penalties."),
    clause voided False (.cents q.unpaidTaxInterestPenaltiesCents),
    clause (old && exempt) False (.instruction "Jeopardy or mutual consent dispenses with the old termination notice prerequisites."),
    clause (old && act.isSome && done.isNone) False (.review "Check the alleged default, reasonable cause and conditions for termination.")],
   [clause (old && act.isSome) exempt (.instruction "Give at least thirty days' advance notice of termination."),
    clause (old && hasNotice) False (.instruction "Thirty days' notice shown.")],
   [clause (old && act.isSome) exempt (.instruction "State the reason for intended termination."),
    clause (old && reason) False (.instruction "Reason supplied.")],
   directRow old "Apply the rule for agreements entered before January 1, 2024.",
   [clause (modern && done.isSome) False (.instruction "FTB may take this alteration, modification or termination action."),
    clause (modern && act.isSome && done.isNone) False (.review "Check a statutory ground, hardship if required and explained advance notice.")],
   modernGround (·.priorInformationInaccurateOrIncomplete) "Pre-agreement information was inaccurate or incomplete.",
   modernGround (fun a => exercisedBy a.date q.jeopardyFinding) "FTB finds collection in jeopardy.",
   modernGround (·.ftbFindsSignificantFinancialChange) "FTB finds a significant financial change.",
   modernGround (·.missedInstallmentWhenDue) "An installment was missed.",
   modernGround (fun a => a.requiredReturnNotFiled || a.otherUnpaidOnDueDateCents > 0) "A required return or other payment was missed.",
   modernGround (·.failedToSupplyRequestedFinancialUpdate) "Requested financial information was not updated.",
   [clause (altered && overdue > 0) False (.instruction "FTB may add the other liability unpaid when due."),
    clause (altered && overdue > 0) False (.cents overdue)],
   directRow modern "FTB may require hardship to alter or modify either type of agreement.",
   [clause (modern && act.isSome) early (.instruction "Require both notice safeguards before a change.")],
   [clause (modern && act.isSome) early (.instruction "Give notice at least thirty days before the action."),
    clause (modern && hasNotice) False (.instruction "Thirty days' notice shown.")],
   [clause (modern && act.isSome) early (.instruction "Include the rationale."),
    clause (modern && reason) False (.instruction "Rationale supplied.")],
   directRow (modern && early) "On a jeopardy finding FTB may terminate and demand immediate payment of the jeopardized liability or deficiency.",
   directRow modern "Apply the rule for agreements entered on or after January 1, 2024."]
def restrictedPlanLevies (q : InstallmentAccount) : List (List (Norm Effect)) :=
  let d := q.today
  let active := validPlanDates q
  let live := active && q.unpaidLiabilityCents > 0
  let rejected := active && exercisedBy d q.rejected
  let signed := active && exercisedBy d q.agreed
  let ended := (installmentTerminated q).isSome
  let exit := exercisedBy d (firstPlanExit q) || leviableBeforeOffer q || repeatRefusedOffer q
  let trigger := (reviewTrigger q).filter (fun t => t.stamp ≤ d.stamp)
  let review := active && trigger.any (fun t => q.reviewFiled.any (fun f => t.stamp ≤ f.stamp && f.stamp ≤ d.stamp))
  let pending := (timelyPlanReview q).isSome && q.reviewResolved.all (fun done => d.stamp ≤ done.stamp)
  let appealPeriod := (trigger.map (plusDays 30)).any (fun last => d.stamp ≤ last.stamp)
  let cutoff := (trigger.map (plusDays 30)).getD d
  let barrier (basis : Bool) (message : String) := [clause (live && basis) exit (Effect.instruction message)]
  let audit := q.lastRepresentativeComplianceReview.filter (fun t => t.stamp ≤ d.stamp)
  let auditDue := audit.map (fun t => Procedure.months t 24)
  let tolled := !(installmentStops q).isEmpty
  [directRow (installmentLevyProhibited q) "Issuing this levy on property or rights to property for the unpaid liability is prohibited.",
   barrier (!rejected && !signed && !exercisedBy d q.offerWithdrawn) "The offer is pending with FTB.",
   barrier (rejected && (appealPeriod || pending)) "Restriction continues for thirty days after rejection and during timely requested review.",
   barrier (signed && !ended) "Installment agreement remains effective.",
   barrier (ended && (appealPeriod || pending)) "Restriction continues for thirty days after FTB termination and during timely requested review.",
   directRow (live && exit) "An exception to levy protection applies.",
   directRow (live && (exercisedBy d q.writtenLevyWaiverFiled || exercisedBy d q.jeopardyFinding)) "Apply the liability-specific exception.",
   directRow (live && exercisedBy d q.writtenLevyWaiverFiled) "Written waiver filed with FTB.",
   directRow (live && exercisedBy d q.jeopardyFinding) "FTB finds collection in jeopardy.",
   directRow (live && leviableBeforeOffer q) "The levy was first issued before this proceeding.",
   directRow (live && repeatRefusedOffer q) "FTB elects to exclude this subsequent offer on the same rejected liability.",
   [clause tolled False (.instruction "Suspend §19371 during prohibition of new levies. Check separately for a qualifying lien still in force."),
    clause tolled False (limitEffect (installmentRecoveryPeriod q))],
   [clause (active && trigger.isSome) False (.instruction "Rights Advocate must establish independent departmental review on request outside Government Code Chapter 4.5."),
    clause (active && trigger.isSome) False (.deadline cutoff),
    clause review False (.instruction "Provide independent review of the rejected offer or voided or terminated agreement."),
    clause (review && (timelyPlanReview q).isNone) False (.instruction "Late review does not stay collection.")],
   [clause True False (.instruction "FTB must review a representative sample of existing agreements for compliance at least once every two years."),
    clause auditDue.isSome False (.deadline (auditDue.getD d))],
   directRow true "FTB may prescribe necessary or appropriate regulations.",
   directRow true "The Administrative Procedure Act does not govern FTB standards, criteria, procedures, determinations, rules, notices or guidance under this section."]
def incomeInstallmentRows (src : String) (q : InstallmentAccount) : Plan Effect :=
  ⟨src,enteringInstallments q ++ changingInstallments q ++ restrictedPlanLevies q⟩
def personalProposal : PaymentProposal :=
  ⟨⟨2024,5,1⟩,"10",true,true,2500000,220000,true,true,some true,true,
    [⟨6,true,"10",true,false⟩],some 60,true⟩
def missedPayment := InstallmentAct.mk .terminate ⟨2025,7,1⟩ (some ⟨2025,6,1⟩) true false
  true true false false true false 0 false false false
def installmentDispute : InstallmentAccount :=
  ⟨⟨2025,8,4⟩,personalProposal,none,none,some ⟨2024,6,1⟩,some missedPayment,
   some ⟨2025,7,31⟩,none,1900000,1900000,none,none,none,false,false,none,
   some ⟨2024,4,15⟩,some ⟨2024,9,19⟩⟩
theorem joint_five_year_history_and_new_termination :
    mandatoryInstallment personalProposal = some true ∧
    mandatoryInstallment {personalProposal with liabilityBeforeIncidentalsCents := 2500001} = some false ∧
    mandatoryInstallment {personalProposal with history := [⟨5,true,"10",false,true⟩]} = some false ∧
    paymentPlanChangeAllowed installmentDispute missedPayment ∧
    ¬paymentPlanChangeAllowed {installmentDispute with
        proposal := {personalProposal with onDate := ⟨2023,5,1⟩}
        agreed := some ⟨2023,6,1⟩} missedPayment ∧
    ¬paymentPlanChangeAllowed installmentDispute {missedPayment with taxpayerNotice := some ⟨2025,6,2⟩} :=
  by decide +kernel
theorem review_vs_levy_stay :
    let q := installmentDispute
    installmentLevyProhibited q ∧ installmentRecoveryPeriod q = some .awaitsInformation ∧
    ¬installmentLevyProhibited {q with reviewFiled := some ⟨2025,8,1⟩} ∧
    ¬installmentLevyProhibited {q with firstIssueOfExistingLevy := some ⟨2024,4,30⟩} ∧
    installmentRecoveryPeriod {q with writtenLevyWaiverFiled := some ⟨2024,5,2⟩} =
      some (.finite ⟨2034,4,16⟩) := by decide +kernel
end TaxLaw.StateProcedureLaw
