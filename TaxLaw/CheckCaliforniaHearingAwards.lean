import TaxLaw.CheckCaliforniaHearingLimits
import TaxLaw.CheckCaliforniaCalendarPowers

namespace TaxLaw.CheckCalifornia
open Lean StatutoryCheck California

inductive PublishedGuidance where
  | regulation | legalRuling | notice | informationRelease | announcement
  | chiefCounselRulingIssuedToATaxpayer | determinationLetterIssuedToATaxpayer | other
  deriving Repr, ToJson, FromJson, DecidableEq

structure ExpenseFiling where
  forum : FeeTribunal
  filedWrittenClaimDay : Int
  signedAndAllRequiredMaterialFiledDay : Option Int
  mandatoryBoardClaimForm : Bool
  openingBriefFiledByAgency : Option Int
  briefInHandAtSameDayClaim : Bool
  briefInHandAtSameDayResolution : Bool
  /-- For FTB, the actual disposition may be a dismissal or withdrawal. -/
  opinionIssuedOrProceedingResolved : Int
  dispositionFinal : Date
  consecutiveHolidaysAtYearAnniversary : Nat
  writtenExtensionRequestedDay : Option Int
  extensionGrantedForCauseThrough : Option Int
  additionalThirtyDayCompletionWindowEnds : Option Int
  deriving Repr, ToJson, FromJson

def claimYear (x : ExpenseFiling) : Int :=
  dayIn2025 (Procedure.months x.dispositionFinal 12) + x.consecutiveHolidaysAtYearAnniversary

def filingEnd (x : ExpenseFiling) : Int :=
  let last := claimYear x
  if x.forum != .department && x.writtenExtensionRequestedDay.any (· < last) then
    max last (x.extensionGrantedForCauseThrough.getD last)
  else last

def filingLimit (x : ExpenseFiling) (d : Int) : Prop :=
  let later := fun t => x.forum ≠ .department ∧ x.extensionGrantedForCauseThrough = some t ∧ t > claimYear x ∧
    ∃ requested, x.writtenExtensionRequestedDay = some requested ∧ requested < claimYear x
  later d ∨ (d = claimYear x ∧ ¬∃ t, later t)

theorem filingLimit_agrees (x : ExpenseFiling) (d : Int) : filingEnd x = d ↔ filingLimit x d := by
  unfold filingEnd filingLimit
  cases x.writtenExtensionRequestedDay <;> cases x.extensionGrantedForCauseThrough <;> simp <;> grind

def filedInWindow (p : Account) (x : ExpenseFiling) : Bool :=
  let first := if p == .income then x.openingBriefFiledByAgency else some (dayIn2025 x.dispositionFinal)
  let last := filingEnd x
  let finish := max last (x.additionalThirtyDayCompletionWindowEnds.getD last)
  first.any (· ≤ x.filedWrittenClaimDay) && x.filedWrittenClaimDay ≤ last &&
    (p != .income || first != some x.filedWrittenClaimDay || x.briefInHandAtSameDayClaim) &&
    x.signedAndAllRequiredMaterialFiledDay.any (fun n => x.filedWrittenClaimDay ≤ n && n ≤ finish)

def windowAndCompletion (p : Account) (x : ExpenseFiling) : Prop :=
  (p = .income → ∃ b, x.openingBriefFiledByAgency = some b ∧ b ≤ x.filedWrittenClaimDay ∧
    (b = x.filedWrittenClaimDay → x.briefInHandAtSameDayClaim)) ∧
  (p ≠ .income → x.filedWrittenClaimDay ≥ dayIn2025 x.dispositionFinal) ∧
  ∃ d n, filingLimit x d ∧ x.filedWrittenClaimDay ≤ d ∧
    x.signedAndAllRequiredMaterialFiledDay = some n ∧ n ≥ x.filedWrittenClaimDay ∧
    (n ≤ d ∨ ∃ m, x.additionalThirtyDayCompletionWindowEnds = some m ∧ n ≤ m)

theorem windowAndCompletion_agrees (p : Account) (x : ExpenseFiling) :
    filedInWindow p x = true ↔ windowAndCompletion p x := by
  unfold filedInWindow windowAndCompletion
  simp only [← filingLimit_agrees]
  by_cases h : p = .income <;> cases x.openingBriefFiledByAgency <;>
    cases x.signedAndAllRequiredMaterialFiledDay <;> cases x.additionalThirtyDayCompletionWindowEnds <;>
      simp [h] <;> grind

structure AppealCosts where
  account : Account
  filing : ExpenseFiling
  claimantIsTaxpayerOrFeePayer : Bool
  grantedAtLeastInPart : Bool
  soughtBoardReviewOfAdverseRecommendation : Bool
  disregardedApplicableGuidance : List PublishedGuidance
  presumptionRebutted : Bool
  consideredAgencyShowingOfSubstantialJustification : Bool
  writtenFinding : Bool
  issuesFoundUnreasonable : List String
  costsRelatedToHearing : List HearingExpense
  specificAwardCents : Option Nat
  effectiveDay : Int
  availableAsPublicRecordFrom : Option Int
  deriving Repr, ToJson, FromJson

def hearingQualifies (p : Account) (x : AppealCosts) : Bool :=
  let f := x.filing
  let inForum := if f.forum == .stateBoard then
      f.mandatoryBoardClaimForm && x.soughtBoardReviewOfAdverseRecommendation
    else x.writtenFinding && f.openingBriefFiledByAgency.any (fun b =>
      b < f.opinionIssuedOrProceedingResolved ||
        (b == f.opinionIssuedOrProceedingResolved && f.briefInHandAtSameDayResolution))
  let onAppeal := f.forum == hearsExpenses p && inForum && x.grantedAtLeastInPart && filedInWindow p f
  let direct := f.forum == .department && p != .income && hearsExpenses p == .ota &&
    dayIn2025 f.dispositionFinal ≤ f.filedWrittenClaimDay && f.filedWrittenClaimDay ≤ claimYear f &&
    f.filedWrittenClaimDay ≤ x.effectiveDay
  (onAppeal || direct) && x.consideredAgencyShowingOfSubstantialJustification &&
    !x.issuesFoundUnreasonable.isEmpty

def reimbursementProceeding (p : Account) (x : AppealCosts) : Prop :=
  let f := x.filing
  x.issuesFoundUnreasonable ≠ [] ∧ x.consideredAgencyShowingOfSubstantialJustification ∧
    ((p ∉ [Account.alcohol,.privateRail,.income] ∧ f.forum = .department ∧
      dayIn2025 f.dispositionFinal ≤ f.filedWrittenClaimDay ∧ f.filedWrittenClaimDay ≤ claimYear f ∧
      f.filedWrittenClaimDay ≤ x.effectiveDay) ∨
     (x.grantedAtLeastInPart ∧ windowAndCompletion p f ∧
      ((p ∈ [Account.alcohol,.privateRail] ∧ f.forum = .stateBoard ∧ f.mandatoryBoardClaimForm ∧
        x.soughtBoardReviewOfAdverseRecommendation) ∨
       (p ≠ .alcohol ∧ p ≠ .privateRail ∧ f.forum = .ota ∧ x.writtenFinding ∧
        ∃ b, f.openingBriefFiledByAgency = some b ∧ b ≤ f.opinionIssuedOrProceedingResolved ∧
          (b = f.opinionIssuedOrProceedingResolved → f.briefInHandAtSameDayResolution)))))

theorem reimbursementHearing_agrees (p : Account) (x : AppealCosts) :
    hearingQualifies p x = true ↔ reimbursementProceeding p x := by
  simp only [hearingQualifies,reimbursementProceeding,←windowAndCompletion_agrees,hearsExpenses]
  cases x.filing.forum <;> cases x.filing.openingBriefFiledByAgency <;> simp <;> grind

def expenseLawStart (p : Account) :=
  dayIn2025 (if p == .sales then ⟨1999,1,1⟩ else
    if p == .timber || p == .privateRail then ⟨2001,1,1⟩ else ⟨2000,1,1⟩)

structure CostDecision where
  lastFilingDay : Int
  mustConsiderSubstantialJustification : Bool
  operativePresumptionAgainstJustification : Bool
  hearingAndClaimPrerequisitesMet : Bool
  statuteCeilingCents : Nat
  administeredCeilingCents : Nat
  deferUntilAtLeast : Option Int
  publishProposedAwardBy : Int
  proposedAwardPublicInTime : Bool
  amountAuthorizedAtProposedEffectiveDate : Option Nat
  deriving Repr, ToJson, DecidableEq

def costsRun (p : Account) (x : AppealCosts) : Outcome CostDecision :=
  let f := x.filing
  let inForce := p == .income || f.filedWrittenClaimDay ≥ expenseLawStart p
  let presumption := p == .income && !x.presumptionRebutted &&
    x.disregardedApplicableGuidance.any (· != .other)
  let defer := if p == .income && f.filedWrittenClaimDay < f.opinionIssuedOrProceedingResolved
    then some (dayIn2025 f.dispositionFinal+30) else none
  let publicNotice := x.availableAsPublicRecordFrom.any (· ≤ x.effectiveDay-10)
  let cap := costTotal p false x.issuesFoundUnreasonable x.costsRelatedToHearing
  let admin := costTotal p (f.forum != .department) x.issuesFoundUnreasonable x.costsRelatedToHearing
  let hearing := hearingQualifies p x
  let award := if hearing && publicNotice && defer.all (· ≤ x.effectiveDay) &&
      f.signedAndAllRequiredMaterialFiledDay.all (· ≤ x.effectiveDay) &&
      x.specificAwardCents.all (· ≤ min cap admin)
    then x.specificAwardCents else none
  recordWhen (p == x.account && x.claimantIsTaxpayerOrFeePayer && inForce) f.dispositionFinal.valid
    "Final disposition date" ⟨filingEnd f,true,presumption,hearing,cap,admin,defer,x.effectiveDay-10,publicNotice,award⟩

def operativeAward (x : AppealCosts) (r : CostDecision) (n : Nat) : Prop :=
  x.specificAwardCents = some n ∧ r.hearingAndClaimPrerequisitesMet ∧ r.proposedAwardPublicInTime ∧
  n ≤ r.administeredCeilingCents ∧ n ≤ r.statuteCeilingCents ∧
  (∀ t, r.deferUntilAtLeast = some t → t ≤ x.effectiveDay) ∧
  (∀ t, x.filing.signedAndAllRequiredMaterialFiledDay = some t → t ≤ x.effectiveDay)

def costsLaw (p : Account) (x : AppealCosts) : Outcome CostDecision → Prop :=
  let f := x.filing
  recordLaw (x.account = p ∧ x.claimantIsTaxpayerOrFeePayer ∧
     (p ≠ .income → f.filedWrittenClaimDay ≥ expenseLawStart p))
    f.dispositionFinal.valid "Final disposition date" fun r =>
      filingLimit f r.lastFilingDay ∧ r.mustConsiderSubstantialJustification ∧
      (r.operativePresumptionAgainstJustification ↔ ¬x.presumptionRebutted ∧ p = .income ∧
        ∃ g ∈ x.disregardedApplicableGuidance, g ≠ .other) ∧
      (r.hearingAndClaimPrerequisitesMet ↔ reimbursementProceeding p x) ∧
      allowedCosts p false x.issuesFoundUnreasonable x.costsRelatedToHearing r.statuteCeilingCents ∧
      allowedCosts p (f.forum != .department) x.issuesFoundUnreasonable x.costsRelatedToHearing
        r.administeredCeilingCents ∧
      (∀ t, r.deferUntilAtLeast = some t ↔ t - dayIn2025 f.dispositionFinal = 30 ∧
        f.opinionIssuedOrProceedingResolved > f.filedWrittenClaimDay ∧ p = .income) ∧
      r.publishProposedAwardBy + 10 = x.effectiveDay ∧
      (r.proposedAwardPublicInTime ↔ ∃ d, x.availableAsPublicRecordFrom = some d ∧ x.effectiveDay-d ≥ 10) ∧
      (∀ n, r.amountAuthorizedAtProposedEffectiveDate = some n ↔ operativeAward x r n)

private theorem awardConditions (hear pub : Bool) (defer complete : Option Int) (eff : Int)
    (a b : Nat) (award : Option Nat) (n : Nat) :
    (if hear && pub && defer.all (· ≤ eff) && complete.all (· ≤ eff) &&
      award.all (· ≤ min a b) then award else none) = some n ↔
      award = some n ∧ hear ∧ pub ∧ n ≤ b ∧ n ≤ a ∧
      (∀ d, defer = some d → d ≤ eff) ∧ (∀ d, complete = some d → d ≤ eff) := by
  cases defer <;> cases complete <;> cases award <;> simp <;> grind

theorem costs_agree (p : Account) (x : AppealCosts) (y : Outcome CostDecision) :
    costsRun p x = y ↔ costsLaw p x y := by
  apply record_agrees
  · simp; grind
  · rfl
  · have hp : (x.availableAsPublicRecordFrom.any (· ≤ x.effectiveDay-10)) = true ↔
        ∃ d, x.availableAsPublicRecordFrom = some d ∧ x.effectiveDay - d ≥ 10 := by
      cases x.availableAsPublicRecordFrom <;> simp; grind
    have hd (d : Int) :
        (if p == .income && x.filing.filedWrittenClaimDay < x.filing.opinionIssuedOrProceedingResolved
         then some (dayIn2025 x.filing.dispositionFinal+30) else none) = some d ↔
         d - dayIn2025 x.filing.dispositionFinal = 30 ∧
          x.filing.opinionIssuedOrProceedingResolved > x.filing.filedWrittenClaimDay ∧ p = .income := by
      simp; grind
    have hg : (p == .income && !x.presumptionRebutted &&
        x.disregardedApplicableGuidance.any (· != .other)) = true ↔
        ¬x.presumptionRebutted ∧ p = .income ∧ ∃ g ∈ x.disregardedApplicableGuidance, g ≠ .other := by
      simp; grind
    rintro ⟨d,j,g,h,s,a,t,l,v,w⟩
    simp only [CostDecision.mk.injEq,operativeAward,←filingLimit_agrees,←reimbursementHearing_agrees,
        ←hearingCosts_agree,←hp,←hd,←hg,←awardConditions]
    rw [← bool_equivalence _ g,←bool_equivalence _ h,←bool_equivalence _ v,
        ←option_iff_some _ t,←option_iff_some _ w]
    grind

def appealExpenses (p : Account) : AppealCosts :=
  let tribunal := if p == .emergencyPhone then FeeTribunal.department else hearsExpenses p
  let f : ExpenseFiling :=
    ⟨tribunal,215,some 215,true,some 122,false,false,169,⟨2025,7,18⟩,2,none,none,none⟩
  ⟨p,f,true,true,true,[.notice],false,true,true,["refund"],[representationExample],some 7100,290,some 280⟩

def hearingAward (p : Account) : Rule := rule (costsLaw p) (costsRun p) (costs_agree p) (appealExpenses p)

theorem proposed_award_needs_ten_days :
    let x := appealExpenses .income
    let effect : CostDecision := ⟨566,true,true,true,9500,9500,none,280,true,some 7100⟩
    costsRun .income x = .ordinary effect ∧
    costsRun .income {x with availableAsPublicRecordFrom := some 281} =
      .ordinary {effect with proposedAwardPublicInTime := false, amountAuthorizedAtProposedEffectiveDate := none} ∧
    costsRun .income {x with presumptionRebutted := true} =
      .ordinary {effect with operativePresumptionAgainstJustification := false} := by decide +kernel

theorem same_day_brief_and_department_hearing :
    let x := appealExpenses .income
    let f := {x.filing with openingBriefFiledByAgency := some 169}
    let phone := appealExpenses .emergencyPhone
    let df := {phone.filing with openingBriefFiledByAgency := none}
    hearingQualifies .income {x with filing := f} = false ∧
    hearingQualifies .income {x with filing := {f with briefInHandAtSameDayResolution := true}} = true ∧
    hearingQualifies .emergencyPhone {phone with filing := df} = true ∧
    hearingQualifies .emergencyPhone {phone with filing := {df with forum := .ota}} = false := by
  decide +kernel

end TaxLaw.CheckCalifornia
