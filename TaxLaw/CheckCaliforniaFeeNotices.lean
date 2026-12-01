import TaxLaw.CheckCaliforniaHazardousNotice
import TaxLaw.Home

namespace TaxLaw.CheckCalifornia.Amendment
open Lean StatutoryCheck California


/-- Distinguish the reporting period, the statutory due date and the action date. -/
structure HazardAction where
  charge : HazardousFee
  due : Date
  action : Date
  deriving Repr, ToJson, FromJson

def specific (a : HazardAction) : Bool :=
  a.due.stamp ≥ 20241130 && (a.charge == .hsc25205_5 || a.charge == .former25205_5_2)

def separateSchedule (a : HazardAction) : Prop :=
  (a.charge = .former25205_5_2 ∨ a.charge = .hsc25205_5) ∧ 20241130 ≤ a.due.stamp

theorem specific_agrees (a : HazardAction) : specific a ↔ separateSchedule a := by
  simp [specific,separateSchedule,and_comm,or_comm]

def actionValid (a : HazardAction) : Bool :=
  a.due.valid && a.action.valid && a.action.year ≥ 2025 &&
    (a.charge != .former25205_5_2 || a.due.stamp ≤ 20250228)

structure AdditionalFee where
  account : HazardAction
  missingPaymentOrReport : Bool
  cdtfaQuestionsAmountOrReturn : Bool
  authorizedToBillForAnotherAgency : Bool
  additionalDeterminationCents : Nat
  partFromNegligenceOrIntentionalDisregard : Bool
  partFromFraudOrIntentToEvade : Bool
  knowingOrWillfulErrorOrWithholding : Bool
  cdtfaFoundItCausedShortOrNoPayment : Bool
  establishedByPreponderance : Bool
  requestedSecureTransmission : Bool
  departmentHasEvidenceMailUndeliverable : Bool
  previouslySuppliedEmail : Bool
  deriving Repr, ToJson, FromJson

structure FeeAssessment where
  mayDetermineFromAvailableInformationAndOffsetOverpayments : Bool
  mayIssueAnotherAgencyBill : Bool
  negligencePenaltyHundredthsOfCent : Nat
  evasionOrMisstatementPenaltyHundredthsOfCent : Nat
  additionsExpresslyCumulative : Bool
  mayServeWrittenNoticeViaSecurePortal : Bool
  deriving Repr, DecidableEq, ToJson

def badInformation (x : AdditionalFee) : Bool :=
  x.knowingOrWillfulErrorOrWithholding && x.cdtfaFoundItCausedShortOrNoPayment &&
    (x.account.action.stamp < 20260706 || x.establishedByPreponderance)

def actualInformationFinding (x : AdditionalFee) : Prop :=
  x.cdtfaFoundItCausedShortOrNoPayment ∧ x.knowingOrWillfulErrorOrWithholding ∧
    (20260706 ≤ x.account.action.stamp → x.establishedByPreponderance)

theorem badInformation_agrees (x : AdditionalFee) : badInformation x ↔ actualInformationFinding x := by
  simp [badInformation,actualInformationFinding]; grind

def assessment (generation : Bool) (x : AdditionalFee) : FeeAssessment :=
  let rate := if generation then (if badInformation x then 300 else 0)
    else if x.partFromFraudOrIntentToEvade then 25 else 0
  ⟨x.missingPaymentOrReport || x.cdtfaQuestionsAmountOrReturn, x.authorizedToBillForAnotherAgency,
   if x.partFromNegligenceOrIntentionalDisregard then 10*x.additionalDeterminationCents else 0,
   x.additionalDeterminationCents*rate,generation,x.requestedSecureTransmission ||
    (x.departmentHasEvidenceMailUndeliverable && x.previouslySuppliedEmail)⟩

def additionalAmounts (special : Bool) (x : AdditionalFee) (a : FeeAssessment) : Prop :=
  let n := x.additionalDeterminationCents
  let p := a.evasionOrMisstatementPenaltyHundredthsOfCent
  (a.mayDetermineFromAvailableInformationAndOffsetOverpayments ↔
    x.cdtfaQuestionsAmountOrReturn ∨ x.missingPaymentOrReport) ∧
  a.mayIssueAnotherAgencyBill = x.authorizedToBillForAnotherAgency ∧
  a.negligencePenaltyHundredthsOfCent = (if x.partFromNegligenceOrIntentionalDisregard then n*10 else 0) ∧
  ((special ∧ ((actualInformationFinding x ∧ p = n*300) ∨ (¬actualInformationFinding x ∧ p = 0))) ∨
    (¬special ∧ p = (if x.partFromFraudOrIntentToEvade then 25*n else 0))) ∧
  a.additionsExpresslyCumulative = special ∧
  (a.mayServeWrittenNoticeViaSecurePortal ↔
    (x.previouslySuppliedEmail ∧ x.departmentHasEvidenceMailUndeliverable) ∨ x.requestedSecureTransmission)

theorem assessment_agrees (g : Bool) (x : AdditionalFee) (a : FeeAssessment) :
    assessment g x = a ↔ additionalAmounts g x a := by
  rcases a with ⟨c,b,n,p,s,r⟩
  unfold assessment additionalAmounts
  simp only [FeeAssessment.mk.injEq,←badInformation_agrees]
  rw [bool_equivalence _ c, bool_equivalence _ r]
  simp
  grind

def determinationReview :=
  "Supply the statutory due date and CDTFA action date. Former section 25205.5.2 concerns earlier periods."

def additionalRun (g : Bool) (x : AdditionalFee) : Outcome FeeAssessment :=
  recordWhen (g == specific x.account) (actionValid x.account) determinationReview (assessment g x)

def additionalLaw (g : Bool) (x : AdditionalFee) : Outcome FeeAssessment → Prop :=
  recordLaw (g ↔ separateSchedule x.account) (actionValid x.account)
    determinationReview (additionalAmounts g x)

theorem additional_agrees (g : Bool) (x : AdditionalFee) (y : Outcome FeeAssessment) :
    additionalRun g x = y ↔ additionalLaw g x y := by
  apply record_agrees
  · simp only [beq_iff_eq,←specific_agrees]
    rw [bool_equivalence, iff_comm (a := specific x.account = true)]
  · rfl
  · exact assessment_agrees g x

def assessedFee (special : Bool) : AdditionalFee :=
  ⟨⟨if special then .hsc25205_5 else .hsc25205_2,⟨2025,2,28⟩,⟨2025,5,16⟩⟩,
    false,true,false,100000,false,true,true,true,false,false,true,true⟩

def feeDeficiency (special : Bool) : Rule :=
  rule (additionalLaw special) (additionalRun special) (additional_agrees special) (assessedFee special)

theorem earlier_determination_and_new_proof_requirement :
    additionalRun true (assessedFee true) = .ordinary ⟨true,false,0,30000000,true,true⟩ ∧
    additionalRun false (assessedFee true) = .outside ∧
    additionalRun true {(assessedFee true) with
      account := ⟨.hsc25205_5,⟨2027,2,28⟩,⟨2027,4,1⟩⟩} =
      .ordinary ⟨true,false,0,0,true,true⟩ := by decide +kernel

structure CrossCredit where
  action : Date
  site : SiteFeeHistory
  otherAssessmentInProgress : Bool
  deriving Repr, ToJson, FromJson

def crossing (x : CrossCredit) : Bool :=
  let a := x.site
  a.otherSite == a.site && a.otherPeriod == a.period && (a.otherFeePaid || x.otherAssessmentInProgress) &&
    pairedFees false a.otherFee a.proposedFee

def creditWindow (x : CrossCredit) : Prop :=
  let a := x.site
  alternativeFees false a.otherFee a.proposedFee ∧
    (x.otherAssessmentInProgress ∨ a.otherFeePaid) ∧ a.period = a.otherPeriod ∧ a.site = a.otherSite

def creditReview :=
  "Check dates, site and period. A former §25205.25(b) credit after July 5, 2026 needs transition authority."

def crossRun (x : CrossCredit) : Outcome (Option Date) :=
  recordWhen (crossing x) (x.action.valid && x.action.year ≥ 2025 && siteEntered x.site &&
    (x.action.stamp < 20260706 || pairedFees true x.site.otherFee x.site.proposedFee))
    creditReview ((lastSiteAction x.site).map (Statute.plusDays 90))

def crossLaw (x : CrossCredit) : Outcome (Option Date) → Prop :=
  recordLaw (creditWindow x)
    ((20260706 ≤ x.action.stamp → alternativeFees true x.site.otherFee x.site.proposedFee) ∧
      siteEvidence x.site ∧ 2025 ≤ x.action.year ∧ x.action.valid)
    creditReview fun deadline => ∀ d, deadline = some d ↔
       ∃ f, finalSiteAction x.site f ∧ Statute.plusDays 90 f = d

theorem cross_agrees (x : CrossCredit) (y : Outcome (Option Date)) :
    crossRun x = y ↔ crossLaw x y := by
  apply record_agrees
  · simp [crossing,creditWindow,pairedFees_agree]; grind
  · simp [siteEntered_agrees,pairedFees_agree]; grind
  · intro a
    rw [option_iff_some]
    simp only [←finalSiteAction_agrees]
    cases lastSiteAction x.site <;> simp [eq_comm]

def alternateCredit : Rule := rule crossLaw crossRun cross_agrees
  ⟨⟨2025,6,2⟩,bothSiteFees.siteHistory,true⟩

end TaxLaw.CheckCalifornia.Amendment
