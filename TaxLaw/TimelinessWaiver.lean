import TaxLaw.IndividualClaimClocks
import TaxLaw.InterestFreeMonthlyPenalty
namespace TaxLaw.StateProcedureLaw
open Lean CodeConstructionLaw
open California (Date)

inductive WithdrawalGround where
  | causeOnTaxpayer | causeOnSpouse | once19132_5 | other
  deriving Repr, DecidableEq, ToJson, FromJson
structure TimelinessWithdrawal where
  granted : Date
  ground : WithdrawalGround
  sectionNumber : Nat
  deriving Repr, ToJson, FromJson
structure ReturnAndOtherBalances where
  yearBegan : Date
  part10ReturnRequired : Bool
  filingDeadline : Date
  filed : Option Date
  -- Amounts due and unpaid as of the request, except the targeted penalties.
  unpaidTaxCents : Nat
  otherPenaltiesCents : Nat
  feesCents : Nat
  interestCents : Nat
  outstandingCoveredByInstallmentAgreement : Nat
  installmentArrearsCents : Nat
  deriving Repr, ToJson, FromJson
def otherWaiverDebt (r : ReturnAndOtherBalances) :=
  r.unpaidTaxCents+r.otherPenaltiesCents+r.feesCents+r.interestCents
def filedByWaiver (r : ReturnAndOtherBalances) (d : Date) :=
  r.filed.any (fun f => f.valid && f.stamp ≤ d.stamp)
def ordinaryTimingSection (n : Nat) := n == 19131 || n == 19132
inductive WaiverChoice where
  | afterOrdinaryRejection | insteadOfOrdinary | awaitingOrdinaryDecision | noRequest
  deriving Repr, DecidableEq, ToJson, FromJson
structure OneWaiverRequest where
  individual : Bool
  requested : Date
  targetYear : ReturnAndOtherBalances
  unextendedDue : Date
  otherReturns : List ReturnAndOtherBalances
  sectionNumber : Nat
  assessedCents : Nat
  abatedForCauseOfTaxpayerOrSpouse : Bool
  earlierAbatements : List TimelinessWithdrawal
  route : WaiverChoice
  written : Bool
  oral : Bool
  -- One paid portion, if a refund is also requested.
  refund : Option IncomeClaimClock
  deriving Repr, ToJson, FromJson
def requiredAtRequest (x : OneWaiverRequest) :=
  (x.targetYear :: x.otherReturns).filter fun r => r.part10ReturnRequired &&
    (r.filingDeadline.stamp ≤ x.requested.stamp || filedByWaiver r x.requested)
def waiverDates (x : OneWaiverRequest) :=
  x.requested.valid && x.unextendedDue.valid &&
    x.unextendedDue.stamp ≤ x.targetYear.filingDeadline.stamp &&
    x.earlierAbatements.all (fun p => p.granted.valid) &&
    (x.targetYear :: x.otherReturns).all (fun r => r.yearBegan.valid && r.filingDeadline.valid &&
      r.yearBegan.stamp ≤ r.filingDeadline.stamp && r.filed.all Date.valid)
def requestedTimingPenalty (x : OneWaiverRequest) :=
  x.individual && filedByWaiver x.targetYear x.requested &&
    ordinaryTimingSection x.sectionNumber && x.assessedCents > 0 &&
    !x.abatedForCauseOfTaxpayerOrSpouse && x.unextendedDue.stamp ≤ x.requested.stamp
def earlierPart10Duty (x : OneWaiverRequest) :=
  (requiredAtRequest x).any (fun r => r.yearBegan != x.targetYear.yearBegan)
def usedPersonalWaiver (x : OneWaiverRequest) :=
  x.earlierAbatements.any (fun w => w.ground == .once19132_5 && w.granted.stamp ≤ x.requested.stamp)
def allWaiverReturns (x : OneWaiverRequest) :=
  (requiredAtRequest x).all (fun r => filedByWaiver r x.requested)
def otherWaiverBalancesCurrent (x : OneWaiverRequest) :=
  (requiredAtRequest x).all (fun r =>
    otherWaiverDebt r ≤ r.outstandingCoveredByInstallmentAgreement && r.installmentArrearsCents == 0)
def oneTimeWaiver (x : OneWaiverRequest) : Option Bool := do
  guard (waiverDates x)
  -- An earlier lifetime grant combined with a first-required-return
  -- contention needs reconciliation with the FTB 2918 qualification.
  guard (!(usedPersonalWaiver x && !earlierPart10Duty x))
  let request := requestedTimingPenalty x && (x.oral || x.written) &&
    (x.route == .insteadOfOrdinary || x.route == .afterOrdinaryRejection)
  return Additions.once x.targetYear.yearBegan.year request (earlierPart10Duty x)
    (usedPersonalWaiver x) (allWaiverReturns x) false (otherWaiverBalancesCurrent x)
def waivedPaymentRefund (x : OneWaiverRequest) : Option Nat := do
  guard (oneTimeWaiver x == some true && x.written)
  let c ← x.refund
  guard (c.returnAccount.part == 10 && c.returnAccount.taxableYear == x.targetYear.yearBegan.year &&
    c.eventDate == x.requested && taxpayerClaimEvent c && ordinaryPreserved false c)
  return min (preservedPortion c) x.assessedCents
def causeNotImposed (x : OneWaiverRequest) :=
  x.abatedForCauseOfTaxpayerOrSpouse || x.earlierAbatements.any (fun w =>
    ordinaryTimingSection w.sectionNumber && w.granted.stamp ≤ x.requested.stamp &&
    (w.ground == .causeOnTaxpayer || w.ground == .causeOnSpouse))
def penaltyWaiverRows (src : String) (x : OneWaiverRequest) : Plan Effect :=
  let eligible := oneTimeWaiver x
  let timing := requestedTimingPenalty x
  let target := timing && x.targetYear.yearBegan.year ≥ 2022
  let refund := waivedPaymentRefund x
  ⟨src,[
    directRow (target && x.route == .afterOrdinaryRejection) "May elect one-time relief after rejection under the imposing section.",
    directRow (target && x.route == .insteadOfOrdinary) "May elect one-time relief in place of the ordinary request.",
    [clause (eligible == some true) False (.instruction "Abate the requested timeliness penalty for this taxable year."),
     clause (eligible == some true) False (.cents x.assessedCents),
     clause eligible.isNone False (.review "Reconcile dates, prior filing requirements and earlier lifetime relief under FTB 2918."),
     clause refund.isSome False (.cents (refund.getD 0)),
     clause (eligible == some true && x.refund.isSome && refund.isNone) False
        (.review "For a paid portion, check the written refund claim and its limitation period separately.")],
    directRow (target && (!earlierPart10Duty x || !usedPersonalWaiver x))
       "No earlier California personal filing duty or no prior one-time grant.",
    directRow (target && allWaiverReturns x) "Filed all required Part 10 returns as of the request.",
    directRow (target && otherWaiverBalancesCurrent x)
       "Other due balances are paid or covered by a current installment agreement.",
    directRow timing "A §19131 or §19132 penalty on an individual's return for one year.",
    directRow x.individual "Apply the special imposition and withdrawal rules.",
    directRow (causeNotImposed x) "Treat reasonable-cause abatement for the taxpayer or spouse as never imposed for eligibility.",
    [clause (timing && x.unextendedDue.valid) False (.deadline x.unextendedDue)],
    directRow true "FTB rules, guidelines and procedures under this provision are exempt from the specified Administrative Procedure Act chapter.",
    directRow (x.targetYear.yearBegan.valid && x.targetYear.yearBegan.year ≥ 2022)
      "Taxable year within the one-time abatement period."]⟩
def waiverWithPlan : OneWaiverRequest :=
  let target : ReturnAndOtherBalances :=
    ⟨⟨2025,1,1⟩,true,⟨2026,10,15⟩,some ⟨2026,11,1⟩,20000,1000,150,540,21690,0⟩
  let earlier : ReturnAndOtherBalances :=
    ⟨⟨2024,1,1⟩,true,⟨2025,10,15⟩,some ⟨2025,10,1⟩,0,0,0,0,0,0⟩
  ⟨true,⟨2026,11,15⟩,target,⟨2026,4,15⟩,[earlier],19131,5000,false,
    [⟨⟨2025,12,1⟩,.causeOnSpouse,19132⟩],.insteadOfOrdinary,false,true,none⟩
theorem waiver_requires_current_other_balances :
    let q := waiverWithPlan
    oneTimeWaiver q = some true ∧
    oneTimeWaiver {q with targetYear := {q.targetYear with interestCents := 541}} = some false ∧
    oneTimeWaiver {q with targetYear := {q.targetYear with installmentArrearsCents := 1}} = some false ∧
    oneTimeWaiver {q with sectionNumber := 19133} = some false ∧
    oneTimeWaiver {q with earlierAbatements := [⟨⟨2025,12,1⟩,.once19132_5,19132⟩]} = some false :=
    by decide +kernel
end TaxLaw.StateProcedureLaw
