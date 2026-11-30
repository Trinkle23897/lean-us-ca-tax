import TaxLaw.ReadingEveryParagraph
import TaxLaw.ForumAndPartnershipNotices
import TaxLaw.TaxProcedureDecisions
namespace TaxLaw.HouseholdCreditsLaw
open TaxLaw.CodeConstructionLaw (Norm clause Judgment judge three_judgments Plan sentence Judgments decidePlan coveredRows readPlan right_section_only claimAt decision_at every_effect_iff every_paragraph_answered Interpretation interpretationOf CoversSource every_answer_on_record)
open Lean
open TaxLaw.ReturnsAndCollectionLaw (resolve permits Resolution casesFor resolve_by_cases prescribed_effect)
open California (Date)

inductive CollectionType where
 | imputed | tierKeepingPayment | assessedPartnershipPartner | aar
 deriving Repr,ToJson,FromJson,DecidableEq

structure CollectionPhase where
   obligation : CollectionType
   signedWaiverOrOtherStatutoryException : Bool
   mathOrClerical : Bool
   tier6222Inconsistency : Bool
   actionOn : Date
   finalNotice : Option Date
   ninetiethDayExtendedBy : Nat
   suitPending : Bool
   timelySuitOnTheseAdjustments : Bool
   actionAttempted : Bool
   finalNoticeLiabilityCents : Nat
   timelySuitBrought : Bool
   noticeAndDemand : Option Date
   stillUnpaidOnTenthDay : Bool
   unpaidIncludingRecomputedAdditionsCents : Nat
   paidByEachPartnerCents : List Nat
   -- Shares with a common denominator. Sum must be exactly 100%.
   determinedNumerators : List Nat
   shareDenominator : Nat
   laterAssessmentException : Bool
   shortTermBps : Nat
   deriving Repr,ToJson,FromJson

def similarAmount (p : CollectionPhase) :=
 p.obligation == .tierKeepingPayment || p.obligation == .assessedPartnershipPartner
def bypass6232b (p : CollectionPhase) :=
  similarAmount p || p.obligation == .aar || p.signedWaiverOrOtherStatutoryException ||
     p.mathOrClerical || p.tier6222Inconsistency
def lastRestricted (p : CollectionPhase) :=
   p.finalNotice.map (California.Statute.plusDays (90+p.ninetiethDayExtendedBy))
def assessmentAllowed (p : CollectionPhase) :=
  p.actionOn.valid && p.finalNotice.all (·.valid) && (bypass6232b p ||
    (!p.suitPending && (lastRestricted p).any (·.stamp < p.actionOn.stamp)))

-- "Unpaid" already excludes all partnership payments. Partner
-- payments on the same liability then reduce the remaining debt.
def remainingImputation (p : CollectionPhase) :=
   p.unpaidIncludingRecomputedAdditionsCents - p.paidByEachPartnerCents.sum
def delinquentImputation (p : CollectionPhase) :=
  (p.obligation== .imputed || similarAmount p) && p.actionOn.valid &&
    p.stillUnpaidOnTenthDay && p.noticeAndDemand.any (fun d =>
     d.valid && (California.Statute.plusDays 10 d).stamp < p.actionOn.stamp)
def fullShares (p : CollectionPhase) :=
  p.shareDenominator>0 && p.determinedNumerators.sum==p.shareDenominator
def validReconciliation (p : CollectionPhase) :=
  p.determinedNumerators.length == p.paidByEachPartnerCents.length &&
   (p.determinedNumerators.zip p.paidByEachPartnerCents).all fun s =>
      s.2*p.shareDenominator ≤ s.1*p.unpaidIncludingRecomputedAdditionsCents

def ownerCollectionEnd (p : CollectionPhase) :=
  p.noticeAndDemand.map fun d => Procedure.months d 24
def chargeOwners (p : CollectionPhase) :=
  assessmentAllowed p && delinquentImputation p && remainingImputation p>0 &&
   fullShares p && validReconciliation p && (p.laterAssessmentException ||
    (ownerCollectionEnd p).any fun untilDay => p.actionOn.stamp≤untilDay.stamp)

-- Proportions multiply the total liability as determined by the
-- Secretary. Already-paid shares must be credited to the respective
-- partner. Never redistribute a paid share to other partners.
def assessmentShares (p : CollectionPhase) :=
  p.determinedNumerators.map (·*p.unpaidIncludingRecomputedAdditionsCents)

def netShares (p : CollectionPhase) :=
   ((assessmentShares p).zip p.paidByEachPartnerCents).map fun s => s.1 - s.2*p.shareDenominator

theorem no_double_recovery (p : CollectionPhase)
   (h : p.unpaidIncludingRecomputedAdditionsCents≤p.paidByEachPartnerCents.sum) :
   chargeOwners p=false := by simp [chargeOwners,remainingImputation,Nat.sub_eq_zero_of_le h]

theorem all_shares_accounted (p : CollectionPhase) (h : fullShares p) :
   (assessmentShares p).sum=p.shareDenominator*p.unpaidIncludingRecomputedAdditionsCents := by
  have hsum : p.determinedNumerators.sum=p.shareDenominator := by simpa [fullShares] using (Bool.and_eq_true_iff.mp h).2
  unfold assessmentShares
  rw [←hsum]
  generalize p.determinedNumerators = owners
  induction owners with
  | nil => simp
  | cons a owners ih => simp [Nat.add_mul,ih]

structure ImputedInterest where
  year : ReviewedYear
  reviewedDue : Date
  adjustmentDue : Date
  prescribedPayDay : Date
  paid : Option Date
  asOf : Date
  dueInterveningAdjustmentCents : Int
  subjectToDeposit6603 : Bool
  deriving Repr,ToJson,FromJson

def endAccrual (p : ImputedInterest) :=
   let finish := p.paid.getD p.adjustmentDue
   if finish.stamp < p.adjustmentDue.stamp then finish else p.adjustmentDue
def validAccrual (p : ImputedInterest) :=
   [p.reviewedDue,p.adjustmentDue,p.prescribedPayDay,p.asOf].all (·.valid) &&
     p.paid.all (·.valid) && p.reviewedDue.stamp≤p.adjustmentDue.stamp
def pastPayment (p : ImputedInterest) :=
   decide (p.prescribedPayDay.stamp < (p.paid.getD p.asOf).stamp)

def collectTiers (day : Nat) : CollectionPhase :=
  ⟨.tierKeepingPayment,false,false,false,⟨2027,6,day⟩,none,0,false,false,true,90000,false,
    some ⟨2027,6,1⟩,true,90000,[0,0],[1,2],3,false,400⟩

theorem tenth_day_protected :
   !chargeOwners (collectTiers 11) && chargeOwners (collectTiers 12) &&
   !chargeOwners {collectTiers 12 with shareDenominator:=4} := by decide +kernel
end TaxLaw.HouseholdCreditsLaw
