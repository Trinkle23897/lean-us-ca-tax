import TaxLaw.ProduceEvidence
namespace TaxLaw.TraderRights
open SourceReading Merchants
structure Joint where
  writtenRequestByFiler : Bool
  noLongerMarriedOrLivingTogether : Bool
  jointDeficiencyAssessedAndCollectible6502 : Bool
  stateJointAmountDueAndPayable : Bool
  requested : Date
def discloseJoint (irs : Bool) := direct (fun q : Joint =>
    q.writtenRequestByFiler && q.noLongerMarriedOrLivingTogether &&
    if irs then q.jointDeficiencyAssessedAndCollectible6502 else
      q.stateJointAmountDueAndPayable && q.requested.stamp ≥ 19980101)
    (fun _ => "Written response to requesting filer about attempts against other, general nature and amounts collected")
def jointIRS : Article "US:6103" := ⟨discloseJoint true⟩
def jointState : Article "CA:21023" := ⟨discloseJoint false⟩
def unassociated : Article "CA:21025" :=
  ⟨direct (fun receivedAndCannotMatch : Date × Bool => receivedAndCannotMatch.1.year ≥ 1998 && receivedAndCannotMatch.2)
     (fun x => (California.Statute.plusDays 60 x.1,"Reasonable notification efforts"))⟩
structure Uncollected where
  taxYearBegan : Date
  delinquentAccount : Bool
  priorNoticeReturnedFromRecordAddress : Bool
  dischargedFromAccountability : Bool
  balanceAsOfNotice : Nat
def annualDuty (irs : Bool) :=
  direct (fun q : Uncollected => q.delinquentAccount &&
    (irs || (q.taxYearBegan.year ≥ 1998 && !q.priorNoticeReturnedFromRecordAddress && !q.dischargedFromAccountability)))
    (fun x => (x.balanceAsOfNotice,"Written at least annually"))
def debtNotice : Article "US:7524" := ⟨annualDuty true⟩
def incomeReminder : Article "CA:21026" := ⟨annualDuty false⟩

inductive Mark where
  | postOffice (day : Nat) | registered (day : Nat)
  | authorizedOtherPostmark (day : Nat)
  | serviceDesignatedRegularDatabaseOrCover (day : Nat)
  | other
def cancelDay : Mark → Option Nat
  | .postOffice d | .registered d | .authorizedOtherPostmark d | .serviceDesignatedRegularDatabaseOrCover d => some d
  | .other => none
structure Delivery where
  codeItem : Bool
  depositedPrepaidProperlyAddressedInUS : Bool
  barredNonTaxCourtOrOtherMethodMandated : Bool
  mediumOfPaymentNotActuallyReceivedAndAccounted : Bool
  windowBegan : Nat
  dueIncludingExtension : Nat
  mailed : Nat
  mark : Mark
  lateDeliveredProperOfficeOrBank : Bool
  deposit6302c : Bool
  amountCents : Nat
  anyTaxDepositedMoreThanMonthlyRequired : Bool
def mailDay (d : Delivery) : Option Nat :=
  if !d.codeItem || !d.depositedPrepaidProperlyAddressedInUS || !d.lateDeliveredProperOfficeOrBank ||
     d.barredNonTaxCourtOrOtherMethodMandated || d.mediumOfPaymentNotActuallyReceivedAndAccounted then none
  else if d.deposit6302c then
    if d.mailed+2 ≤ d.dueIncludingExtension &&
      !(d.anyTaxDepositedMoreThanMonthlyRequired && d.amountCents ≥ 2000000) then some d.mailed else none
  else (cancelDay d.mark).filter (fun k => d.windowBegan ≤ k && k ≤ d.dueIncludingExtension &&
            d.windowBegan ≤ d.mailed && d.mailed ≤ d.dueIncludingExtension)
def mailing : Article "US:7502" := ⟨onFacts mailDay⟩
def deliveryService : Article "CA:21027" :=
  ⟨onFacts (fun q : Mark => (match q with
    | .serviceDesignatedRegularDatabaseOrCover d => some d | _ => none,
    "§11003 equivalent. Apply TD 8932 electronic filing evidence and postmark rules."))⟩
theorem received_currency (q : Delivery) (notAccounted : q.mediumOfPaymentNotActuallyReceivedAndAccounted) :
    mailDay q = none := by simp [mailDay,notAccounted]
end TaxLaw.TraderRights
