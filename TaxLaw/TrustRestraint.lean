import TaxLaw.SuccessorSale
namespace TaxLaw.Merchants
open SourceReading Procedure Lean
structure Assurance where
  determinedNecessary : Bool
  heldInTrustKind : Bool
  monthly : Bool
  permitSuspendedRevokedOr6070Notice : Bool
  estimatedPeriodCents : Nat
  allTimelyForThreeYears : Bool
def factor (a : Assurance) :=
  if a.permitSuspendedRevokedOr6070Notice then if a.monthly then 5 else 3 else if a.monthly then 3 else 2
def limits (a : Assurance) :=
 (a.determinedNecessary,min (factor a*a.estimatedPeriodCents) 5000000,
  a.heldInTrustKind,a.allTimelyForThreeYears,"Release after compliance. Return any sale surplus.")
def guarantee : Article "CA:6701" := ⟨onFacts limits⟩
structure CollectionDates where
  defaultOrDebtWasDueOn : Date
  mostRecentAbstract : Option Date
  lastRecordedOrFiledLien : Option Date
def through (q : CollectionDates) :=
  later (later (months q.defaultOrDebtWasDueOn 36) (q.mostRecentAbstract.map (months · 120)))
    (q.lastRecordedOrFiledLien.map (months · 120))
structure Restraint where
  delinquentOrUnpaidDetermination : Bool
  clock : CollectionDates
  personalOrFirstClassToHolderOn : Date
  tooLateForStateHolder : Bool
  bankOrSavings : Bool
  specifiesAllAmountsToBranchOrOfficeHolding : Bool
  daysSinceReceipt : Nat
  consented : Bool
  dueAllCents : Nat
  affectedAtReceiptCents : Nat
  wrongReleaseCausingLossSolely : Option Nat
def needsFreeze (x : Restraint) :=
  x.delinquentOrUnpaidDetermination && !x.tooLateForStateHolder &&
  x.personalOrFirstClassToHolderOn.stamp ≤ (through x.clock).stamp &&
  (!x.bankOrSavings || x.specifiesAllAmountsToBranchOrOfficeHolding)
def frozen (x : Restraint) :=
  if x.consented || x.daysSinceReceipt ≥ 60 then 0
  else if x.bankOrSavings then min (2*x.dueAllCents) x.affectedAtReceiptCents else x.affectedAtReceiptCents
def lock : Article "CA:6702" :=
  ⟨direct needsFreeze (fun x => (frozen x,min (frozen x) (min (x.wrongReleaseCausingLossSolely.getD 0) x.dueAllCents),
    "Prompt disclosure. Depository mails each at available current address. Reasonable charge up to $3."))⟩
structure LevyPayment where
  servedByPermittedMeansOnHolder : Bool
  satisfiesSpecialInstitutionRequirements : Bool
  qualifyingPaymentExcluding706_011EarningsOrDeposit : Bool
  paidInFullWithInterestOrWithdrawn : Bool
  received : Date
  paymentDay : Date
  balanceDemanded : Nat
  paymentCents : Nat
def recurring (q : LevyPayment) :=
  q.servedByPermittedMeansOnHolder && q.satisfiesSpecialInstitutionRequirements &&
  q.qualifyingPaymentExcluding706_011EarningsOrDeposit && !q.paidInFullWithInterestOrWithdrawn &&
  q.received.stamp ≤ q.paymentDay.stamp && q.paymentDay.stamp < (months q.received 12).stamp
def levy : Article "CA:6703" :=
  ⟨direct recurring (fun q => (min q.balanceDemanded q.paymentCents,"Writ effect. Transmit as designated."))⟩
theorem annual_stop (q : LevyPayment) (after : (months q.received 12).stamp ≤ q.paymentDay.stamp) :
    recurring q = false := by simp [recurring,Nat.not_lt_of_ge after]
structure WithheldEarnings where
  determinedOnTaxpayerEvidence : Bool
  firstWithheld : Date
  noticeDay : Date
  failedToRemitAfter15Days : Bool
  unremitted : Nat
  employerDeterminationFinalAndPayable : Bool
  withdrawnOrRevisedAndTaxpayerNotified : Bool
def employer : Article "CA:6704" :=
  ⟨direct WithheldEarnings.determinedOnTaxpayerEvidence (fun q =>
    (q.unremitted,California.Statute.plusDays 15 q.noticeDay,q.failedToRemitAfter15Days,months q.firstWithheld 84,
      !q.employerDeterminationFinalAndPayable && !q.withdrawnOrRevisedAndTaxpayerNotified,
      if q.employerDeterminationFinalAndPayable then some (q.firstWithheld,q.unremitted) else none,
      "Employer assessment strictly before seven years. Interest from first withholding. Stay, then immediate retroactive credit and exclusive remedy."))⟩
end TaxLaw.Merchants
