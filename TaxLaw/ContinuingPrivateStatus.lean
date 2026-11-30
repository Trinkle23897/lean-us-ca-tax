import TaxLaw.TestingPublicSupport
namespace TaxLaw.EntityIncomeLaw
open Lean
structure PrivateStatus where
   domesticOrForeign501c3 : Bool
   special170b1AExceptSevenOrEight : Bool
   normalSupport509a2 : Bool
   supporting509a3 : Bool
   exclusivelyTestsPublicSafety : Bool
   wasPrivateAtOrAfterRelevant1969Or1970Date : Bool
   firstDayAfterTermination : Option Nat
   transferredBetweenFoundationsInReorganizationOrAdjustment : Bool
   deriving Repr,ToJson,FromJson

def privateNow (q : PrivateStatus) :=
   q.domesticOrForeign501c3 && !q.special170b1AExceptSevenOrEight &&
      !q.normalSupport509a2 && !q.supporting509a3 && !q.exclusivelyTestsPublicSafety

/-- Date of deemed creation pertains to this termination. A
    subsequent, independent return to private status is possible. -/
def foundationHistory (q : PrivateStatus) :=
   (privateNow q || (q.wasPrivateAtOrAfterRelevant1969Or1970Date && q.firstDayAfterTermination.isNone),
    if q.transferredBetweenFoundationsInReorganizationOrAdjustment then none else q.firstDayAfterTermination)

theorem continuation_and_day_after_exit (q : PrivateStatus) (v : Bool × Option Nat) :
   some (foundationHistory q)=some v ↔
      (v.1 ↔ (q.domesticOrForeign501c3 ∧ ¬(q.special170b1AExceptSevenOrEight ∨
            q.normalSupport509a2 ∨ q.supporting509a3 ∨ q.exclusivelyTestsPublicSafety)) ∨
        (q.wasPrivateAtOrAfterRelevant1969Or1970Date ∧ q.firstDayAfterTermination=none)) ∧
      v.2=(if q.transferredBetweenFoundationsInReorganizationOrAdjustment then none
               else q.firstDayAfterTermination) := by
   have term : privateNow q ↔ q.domesticOrForeign501c3 ∧
       ¬(q.special170b1AExceptSevenOrEight ∨ q.normalSupport509a2 ∨ q.supporting509a3 ∨
          q.exclusivelyTestsPublicSafety) := by simp [privateNow];grind
   rw [←term]
   cases v; cases h : q.firstDayAfterTermination <;> simp [foundationHistory,h] <;> grind

structure DonorShares where
   trustCreator : Bool
   previouslySubstantial : Bool
   valuedGiftsAndBequests : Nat
   spouseGiftsAndBequests : Nat
   totalAtCloseOfContributionYear : Nat
   yearsSinceLastGiftByAnyRelatedPersonIncludingSelf : Nat
   yearsWithoutSuchManager : Nat
   secretaryDeterminesInsignificantWithAppreciation : Bool
   deriving Repr,ToJson,FromJson

def continuingDonor (x : DonorShares) :=
   TaxExempt.substantialDonor ⟨x.trustCreator,x.previouslySubstantial,x.valuedGiftsAndBequests,
     x.spouseGiftsAndBequests,x.totalAtCloseOfContributionYear,
     min x.yearsSinceLastGiftByAnyRelatedPersonIncludingSelf x.yearsWithoutSuchManager,
     x.secretaryDeterminesInsignificantWithAppreciation⟩

theorem substantial_through_close (x : DonorShares) (v : Bool) :
  some (continuingDonor x)=some v ↔
    (v ↔ (x.trustCreator ∨ x.previouslySubstantial ∨
           (x.valuedGiftsAndBequests+x.spouseGiftsAndBequests>5000 ∧
             2*x.totalAtCloseOfContributionYear<100*(x.valuedGiftsAndBequests+x.spouseGiftsAndBequests))) ∧
       ¬(10≤x.yearsSinceLastGiftByAnyRelatedPersonIncludingSelf ∧ 10≤x.yearsWithoutSuchManager ∧
           x.secretaryDeterminesInsignificantWithAppreciation)) := by
    simp [continuingDonor,TaxExempt.substantialDonor];grind

structure CaliforniaDistributee where
   clauseUnder23707b1A : Nat
   continuouslyQualifiedCalendarMonths : Nat
   exempt501c3Or23701dMonths : Nat
   deriving Repr,ToJson,FromJson

def qualifiedRecipient (s : CaliforniaDistributee) :=
    s.clauseUnder23707b1A≥1 && s.clauseUnder23707b1A≤6 &&
       s.continuouslyQualifiedCalendarMonths≥60 && s.exempt501c3Or23701dMonths≥60

structure StateExit where
   privateFoundation : Bool
   prescribedVoluntaryNoticeToBoard : Bool
   terminatedByAGOrUnder507 : Bool
   distributedAllNetAssets : Bool
   recipientsImmediatelyBeforeTransfer : List CaliforniaDistributee
   qualifying507bor509aStatus : Bool
   sentBoardFederalNotices : Bool
   transferredAssetsToOtherFoundationInAdjustment : Bool
   deriving Repr,ToJson,FromJson

def transfersQualify (s : StateExit) :=
   s.distributedAllNetAssets && !s.recipientsImmediatelyBeforeTransfer.isEmpty &&
     s.recipientsImmediatelyBeforeTransfer.all qualifiedRecipient
def alternativeExit (s : StateExit) :=
   s.prescribedVoluntaryNoticeToBoard || s.terminatedByAGOrUnder507 ||
     (s.qualifying507bor509aStatus && s.sentBoardFederalNotices)

def endInState (s : StateExit) :=
   (s.privateFoundation && (transfersQualify s || alternativeExit s),
       s.privateFoundation && s.transferredAssetsToOtherFoundationInAdjustment)

theorem termination_in_state (s : StateExit) (v : Bool × Bool) :
   some (endInState s)=some v ↔
    (v.1 ↔ s.privateFoundation ∧ (transfersQualify s ∨ s.prescribedVoluntaryNoticeToBoard ∨
          s.terminatedByAGOrUnder507 ∨ (s.qualifying507bor509aStatus ∧ s.sentBoardFederalNotices))) ∧
    (v.2 ↔ s.privateFoundation ∧ s.transferredAssetsToOtherFoundationInAdjustment) := by
   cases v; simp [endInState,alternativeExit];grind

theorem every_recipient_qualified (s : StateExit) :
   transfersQualify s ↔ s.distributedAllNetAssets ∧ s.recipientsImmediatelyBeforeTransfer≠[] ∧
      ∀ t∈s.recipientsImmediatelyBeforeTransfer,
       1≤t.clauseUnder23707b1A ∧ t.clauseUnder23707b1A≤6 ∧
        60≤t.continuouslyQualifiedCalendarMonths ∧ 60≤t.exempt501c3Or23701dMonths := by
   simp [transfersQualify,List.all_eq_true,qualifiedRecipient,and_assoc]

def grantsOut (clause months : Nat) : StateExit :=
    ⟨true,false,false,true,[⟨2,72,72⟩,⟨clause,72,months⟩],false,false,false⟩

def federalExit (s : TaxExempt.Termination) :=
    if TaxExempt.exitValid s then some (TaxExempt.exitFinding s) else none

theorem lesser_termination_tax (s : TaxExempt.Termination) (v : TaxExempt.Exit) :
   federalExit s=some v ↔ TaxExempt.exitValid s ∧
      v.automaticFederal=TaxExempt.ordinaryConversion s ∧
      v.section507c=(if TaxExempt.specialConversion s then
        min s.recordedBenefit (max s.netFirstDay s.netLastDay) else 0) ∧
      v.outstandingUS+s.paid+s.amountAbated=v.section507c ∧
      (v.endedFederal ↔ v.automaticFederal ∨ (TaxExempt.specialConversion s ∧ v.outstandingUS=0)) ∧
      v.endedCalifornia=TaxExempt.endedCA s := by
   have ok : TaxExempt.exitValid s → s.paid+s.amountAbated≤TaxExempt.terminationLevy s := by
      simp [TaxExempt.exitValid];grind
   change _ ↔ _ ∧ _ ∧ v.section507c=TaxExempt.terminationLevy s ∧ _
   cases v; simp [federalExit,TaxExempt.exitFinding,TaxExempt.endedUS,TaxExempt.outstanding];grind
end TaxLaw.EntityIncomeLaw
