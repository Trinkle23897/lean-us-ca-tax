import TaxLaw.DepositsForCompliance
namespace TaxLaw.StateProcedureLaw
open CodeConstructionLaw Lean
open California (Date)

inductive StampElection where
  | monthly | twiceMonthly | weekly
  deriving Repr, DecidableEq, FromJson, ToJson

structure StampSecurity where
  distributorRequiredToBeLicensed : Bool
  requestsDeferredCredit : Bool
  election30168 : StampElection
  maximumUnpaidPurchasesCents : Nat
  postedCents : Nat
  deposit : DepositAsset
  boardAuthorizesNoAdditionalSecurity : Bool
  reviewedOn : Date
  continuouslyLicensedSince : Option Date
  /-- Total units in the full preceding 12 months. Exclude dollar amounts. -/
  stampsAndSettingsInTwelveMonths : Option Nat
  history : ComplianceHistory
  currentEmailForPaymentInformation : Bool
  meetsOtherBoardCriteria : Bool
  deriving Repr, ToJson, FromJson

def stampCreditRate : StampElection → Nat
  | .monthly => 70 | .twiceMonthly => 50 | .weekly => 25
def minimumStampCreditCents (election : StampElection) (amount : Nat) :=
  max 100000 ((amount * stampCreditRate election + 99) / 100)
def stampVolumeTest (q : StampSecurity) :=
  q.stampsAndSettingsInTwelveMonths.any (fun n => n ≤ 12 * 72000)
def fiveLicensedYears (q : StampSecurity) :=
  q.reviewedOn.valid && q.continuouslyLicensedSince.any (fun d =>
    d.valid && (Procedure.months d 60).stamp ≤ q.reviewedOn.stamp)
def stampHistoryStart (onDay : Date) :=
  let first := {onDay with year := onDay.year - 3}
  if onDay.month == 2 && onDay.day == 29 then {first with day := 28} else first
def neverDelinquentWithin (kind : ComplianceKind) (q : StampSecurity) :=
  let h := q.history
  let first := stampHistoryStart q.reviewedOn
  h.first.valid && h.throughExclusive.valid && h.first.stamp ≤ first.stamp &&
    q.reviewedOn.stamp ≤ h.throughExclusive.stamp &&
    dutiesTimely kind {h with first := first, throughExclusive := q.reviewedOn} &&
    h.records.all (fun x => x.kind != kind || first.stamp ≤ x.due.stamp ||
      x.fulfilled.any (fun d => d.valid && d.stamp < first.stamp))
def stampTaxesTimely (q : StampSecurity) :=
  neverDelinquentWithin .taxOrCollection q &&
    neverDelinquentWithin .otherTaxOrFeeAdministeredByBoard q
def waiverCriteria (q : StampSecurity) :=
  q.distributorRequiredToBeLicensed && q.requestsDeferredCredit && stampVolumeTest q &&
    fiveLicensedYears q && neverDelinquentWithin .reportOrReturn q && stampTaxesTimely q &&
    q.currentEmailForPaymentInformation && q.meetsOtherBoardCriteria
def noAdditionalSecurity (q : StampSecurity) :=
  waiverCriteria q && q.boardAuthorizesNoAdditionalSecurity
def stampDepositInRange (q : StampSecurity) :=
  100000 ≤ q.postedCents &&
    (!q.requestsDeferredCredit || noAdditionalSecurity q ||
      (minimumStampCreditCents q.election30168 q.maximumUnpaidPurchasesCents ≤ q.postedCents &&
       q.postedCents ≤ 2*q.maximumUnpaidPurchasesCents))
def stampMaximumMinimum (desired : Bool) (e : StampElection) (q : StampSecurity) :=
  let applies := desired && q.election30168 == e && !noAdditionalSecurity q
  [clause applies False (Effect.rate (100 * stampCreditRate e) 1),
   clause applies False (.cents (minimumStampCreditCents e q.maximumUnpaidPurchasesCents)),
   clause applies False (.cents (2*q.maximumUnpaidPurchasesCents)),
   clause (applies && stampDepositInRange q) False
     (.instruction "Deposited amount meets the statutory floor and the maximum of twice the authorized purchases."),
   clause (applies && !stampDepositInRange q) False
     (.review "Check the amount of credit authorized by the board and both security limits.")]
def cashOrEquivalent (a : DepositAsset) :=
  a == .cash || a == .insuredBankOrSavingsDeposit || a == .otherCashEquivalent
def distributorDepositRows (src : String) (q : StampSecurity) : Plan Effect :=
  let covered := q.distributorRequiredToBeLicensed
  let defer := covered && q.requestsDeferredCredit
  let waive := noAdditionalSecurity q
  let form := defer && !waive && q.election30168 != .weekly
  ⟨src,[
    [clause covered False (.instruction "Board fixes and may vary the amount. Every distributor required to be licensed must furnish at least $1,000."),
     clause (covered && q.postedCents < 100000) False (.cents (100000-q.postedCents))],
    [clause defer waive (.instruction "Require security for the deferred stamp and meter-setting purchases under Chapter 3.5, Article 2.")],
    stampMaximumMinimum defer .monthly q,stampMaximumMinimum defer .twiceMonthly q,
    stampMaximumMinimum defer .weekly q,
    [clause form False (.instruction "Apply the amount required under (b)(1) or (2) to the permitted security."),
     clause (defer && !waive && q.election30168 == .weekly) False
       (.review "Confirm which form the board accepts for weekly credit. Subdivision (c) names paragraphs (1) and (2) of (b).")],
    directRow (form && cashOrEquivalent q.deposit) "Cash or its equivalent is an authorized form.",
    directRow form "A surety bond is an authorized form. Apply §30141 to the deposit and its trust status.",
    [clause (defer && stampVolumeTest q) False (.instruction "Twelve-month average is within 72,000 stamps or settings per month."),
     clause (defer && q.stampsAndSettingsInTwelveMonths.isNone) False (.review "Supply the total unit count in the preceding 12 months."),
     clause (waiverCriteria q) False (.instruction "Board may authorize deferral without additional security."),
     clause waive False (.instruction "Apply the $1,000 basic security and the payment schedule in §30168(c) without additional security.")],
    directRow (defer && fiveLicensedYears q) "At least five years licensed under this part.",
    directRow (defer && neverDelinquentWithin .reportOrReturn q) "No report or return delinquency under this part in the preceding three consecutive years.",
    directRow (defer && stampTaxesTimely q) "Timely under this part and all other taxes or fees administered or collected by the board for those three years.",
    directRow (defer && q.currentEmailForPaymentInformation) "Supply and maintain an email address for stamp, meter-setting and other payment information.",
    directRow (defer && q.meetsOtherBoardCriteria) "Other criteria imposed by the board satisfied."]⟩
def stampSecurityExample : StampSecurity :=
  ⟨true,true,.weekly,2000000,100000,.cash,true,⟨2025,1,1⟩,some ⟨2020,1,1⟩,some 864000,
   threeTimelyYears,true,true⟩

theorem stamp_volume_and_tenure :
    let q := stampSecurityExample
    noAdditionalSecurity q ∧
    !noAdditionalSecurity {q with stampsAndSettingsInTwelveMonths := some 864001} ∧
    !noAdditionalSecurity {q with continuouslyLicensedSince := some ⟨2020,1,2⟩} ∧
    !stampDepositInRange {q with postedCents := 99999} ∧
    minimumStampCreditCents .monthly 200001 = 140001 ∧
    minimumStampCreditCents .twiceMonthly 200001 = 100001 ∧
    minimumStampCreditCents .weekly 200001 = 100000 := by decide +kernel
theorem security_floor_survives_waiver (q : StampSecurity) (h : stampDepositInRange q) :
    100000 ≤ q.postedCents := by
  simp only [stampDepositInRange,Bool.and_eq_true,decide_eq_true_eq] at h
  exact h.1
theorem preceding_history_window :
    let q := {stampSecurityExample with
               reviewedOn := ⟨2024,2,29⟩
               history := {threeTimelyYears with first := ⟨2020,1,1⟩}}
    let missed : DueRecord := ⟨.otherTaxOrFeeAdministeredByBoard,⟨2021,2,20⟩,none⟩
    stampHistoryStart q.reviewedOn = ⟨2021,2,28⟩ ∧ stampTaxesTimely q ∧
    !stampTaxesTimely {q with history := {q.history with records := [missed]}} := by decide +kernel
end TaxLaw.StateProcedureLaw
