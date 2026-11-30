import TaxLaw.WageWithholding
import TaxLaw.MarketEntries
import TaxLaw.ReleaseClocks

namespace TaxLaw.BusinessCreditsLaw
open Lean CodeConstructionLaw
open California (Date)

inductive ReturnCategory where
  | interest | dividend | patronage | payment6041 | service6041A | proceeds6045
  | fishermen | royalty | card | thirdParty | other
  deriving DecidableEq, Repr, ToJson, FromJson

inductive CureKind where
  | noUnderstatement | correctedAndPaid | hardshipNoRecurrence | dispute
  deriving DecidableEq, Repr, ToJson, FromJson

structure Determination3406 where
  reason : CureKind
  found : Date
  payorNotified : Option Date := none
  payeeSentCertificate : Option Date := none
  deriving Repr, ToJson, FromJson

def quickStop (x : Determination3406) :=
  x.reason==.noUnderstatement || x.reason==.hardshipNoRecurrence

def octoberCutoff (d : Date) := if d.stamp>(Date.mk d.year 10 15).stamp then d.year+1 else d.year

def certifyBy3406 (x : Determination3406) :=
  if quickStop x then California.Statute.plusDays 45 x.found else Date.mk (octoberCutoff x.found) 12 1

def effectiveStop (x : Determination3406) :=
  if quickStop x then x.found else Date.mk (octoberCutoff x.found+1) 1 1

def noticeOfStop (x : Determination3406) : Option Date :=
  match x.payorNotified,x.payeeSentCertificate with
  | some p,some q => some (if p.stamp≤q.stamp then p else q)
  | some p,none | none,some p => some p
  | none,none => none

def withholdingStop (x : Determination3406) : Option Date := do
  let informed ← noticeOfStop x
  let effective := effectiveStop x
  return if effective.stamp>informed.stamp then effective else informed

structure CNotice where
  filedWithOmission : Bool := false
  noReturnThoughRequired : Bool := false
  deficiencyAssessed : Bool := false
  noticesMailed : List Date := []
  payorReceived : Option Date := none
  result : Option Determination3406 := none
  requestedPayorAndBrokerList : Bool := false
  deriving Repr, ToJson, FromJson

def noticeHistorySufficient (x : CNotice) :=
  let xs := x.noticesMailed.map civilDay
  xs.length≥4 && (xs.min?).getD 0+120≤(xs.max?).getD 0

def maySendCNotice (x : CNotice) :=
  (x.noReturnThoughRequired || (x.filedWithOmission && x.deficiencyAssessed)) &&
  noticeHistorySufficient x

structure BrokerContact where
  issueTraded : Bool := false
  quotedRegularlyAndNotExcepted : Bool := false
  acquiredDirectly : Bool := false
  payorNominee : Bool := false
  closestRelevantBroker : Bool := false
  intermediaryIsPayor : Bool := false
  excludedRealEstateBroker : Bool := false
  acquisitionDate : Option Date := none
  brokerPreviouslyCertified : Bool := false
  certifiedWithAcquisition : Bool := false
  accountBefore1984 : Bool := false
  brokerActiveIn1983 : Bool := false
  priorBrokerCNotice : Bool := false
  brokerLackedTIN : Bool := false
  brokerPriorIncorrectNotice : Bool := false
  certificationFailureNoticeFromBroker : Option Date := none
  deriving Repr, ToJson, FromJson

def tradable3406 (b : BrokerContact) := b.issueTraded || b.quotedRegularlyAndNotExcepted
def intermediary (b : BrokerContact) :=
  b.closestRelevantBroker && !b.intermediaryIsPayor && !b.excludedRealEstateBroker

def brokerReportingRequired (b : BrokerContact) :=
  tradable3406 b && intermediary b && b.acquisitionDate.isSome &&
    !(b.accountBefore1984 && b.brokerActiveIn1983 && !b.priorBrokerCNotice) &&
    (b.priorBrokerCNotice || b.brokerLackedTIN || b.brokerPriorIncorrectNotice ||
      !(b.brokerPreviouslyCertified || b.certifiedWithAcquisition))

/-- One payer's payment to the first listed payee. Times are end-of-day
    unless the payer chooses immediate commencement or cessation. -/
structure BackupCheck where
  day : Date
  category : ReturnCategory
  amount : Nat
  cashComponent : Option Nat := none
  categoryAndPayeeReportable : Bool := true
  regulationAllowsTenDollarException : Bool := false
  annualized : Nat := 0
  earlierAggregate : Nat := 0
  networkTransactionsThroughPayment : Nat := 0
  priorReturnRequiredForPayee : Bool := false
  priorBackupRequired : Bool := false
  priorNetworkReportable : Bool := false
  couponOrSavingsRedemption : Bool := false
  similarRegulatedInterest : Bool := false
  properTinDigits : Bool := true
  requiredTINMissing : Bool := false
  furnishedOn : Option Date := none
  incorrectNotice : Option Date := none
  secondIncorrectNoticeInThreeYears : Bool := false
  validatedOn : Option Date := none
  exemptAwaitingTIN : Bool := false
  exemptOrganizationOrGovernment : Bool := false
  exemptByRegulation : Bool := false
  otherFederalWithholdingRequired : Bool := false
  interestCertificationFailed : Bool := false
  certifiedOn : Option Date := none
  legacyInterestContract : Bool := false
  underreported : CNotice := {}
  broker : BrokerContact := {}
  daysBeforeStart : Nat := 30
  electedCessationDelay : Nat := 0
  holidays : List Date := []
  jointPayees : Bool := false
  reportableCalifornia : Bool
  ordinaryInstitutionLoanRelease : Bool := false
  otherRequiredCaliforniaCents : Nat := 0
  actualFederalCents : Option Nat := none
  actualStateCents : Option Nat := none
  deriving Repr, ToJson, FromJson

def interestGroup (k : ReturnCategory) := [ReturnCategory.interest,.dividend,.patronage].contains k

def moneySubjectToBackup (x : BackupCheck) :=
  if x.category==.patronage || x.category==.fishermen then x.cashComponent.getD x.amount else x.amount

def allowCTrigger (x : BackupCheck) :=
  interestGroup x.category && !x.couponOrSavingsRedemption && !x.similarRegulatedInterest &&
   (x.category != .patronage || 2*moneySubjectToBackup x≥x.amount)

def belowReportingThreshold (x : BackupCheck) :=
  let small := x.regulationAllowsTenDollarException && x.amount≤10 && x.annualized≤10
  let sum := x.earlierAggregate+x.amount
  small || match x.category with
    | .payment6041 | .service6041A =>
      sum<600 && !x.priorReturnRequiredForPayee && !x.priorBackupRequired
    | .thirdParty => !x.priorNetworkReportable && (sum≤20000 || x.networkTransactionsThroughPayment≤200)
    | _ => false

def beginOnNotice (x : BackupCheck) (d : Option Date) : Option Bool := do
  let some n := d | return false
  let threshold ← TraderRights.businessAfter n x.daysBeforeStart x.holidays
  return if x.daysBeforeStart==0 then x.day.stamp≥threshold.stamp else x.day.stamp>threshold.stamp

def beforeCessation (x : BackupCheck) (endDate : Option Date) (delay := true) :=
  endDate.all (fun last => civilDay x.day < civilDay last + if delay then x.electedCessationDelay else 0)

def validBackupTimeline (x : BackupCheck) :=
  let c := x.underreported
  let contact := x.broker
  let days := [x.furnishedOn,x.incorrectNotice,x.validatedOn,x.certifiedOn,c.payorReceived,
    c.result.map (·.found),c.result.bind (·.payorNotified),c.result.bind (·.payeeSentCertificate),
    contact.acquisitionDate,contact.certificationFailureNoticeFromBroker]
  x.day.valid2025 && x.daysBeforeStart≤30 && x.electedCessationDelay≤30 &&
    days.all (fun d => d.all (·.valid)) && c.noticesMailed.all (·.valid) &&
    x.cashComponent.all (· ≤ x.amount) && (!x.secondIncorrectNoticeInThreeYears || x.incorrectNotice.isSome) &&
    c.result.all (fun r => [r.payorNotified,r.payeeSentCertificate].all (fun d => d.all (fun n =>
      n.stamp≥r.found.stamp)))

structure BackupAmounts where
  missing : Bool
  mismatch : Bool
  notifiedUnderreporting : Bool
  uncertified : Bool
  reportable : Bool
  usCents : Nat
  caCents : Nat
  stateReplacesOther : Bool
  actualFederalCents : Nat
  actualStateCents : Nat
  deriving Repr, DecidableEq, ToJson

def correctiveNumber (x : BackupCheck) :=
  let n := if x.secondIncorrectNoticeInThreeYears then x.validatedOn else x.furnishedOn
  n.filter (fun a => x.incorrectNotice.all (fun first => first.stamp≤a.stamp))

def backupAmounts (x : BackupCheck) : Option BackupAmounts := do
  guard (validBackupTimeline x)
  let b := x.broker
  let c := x.underreported
  let stop := c.result.bind withholdingStop
  let delayedStop := stop.isSome && stop==c.result.bind noticeOfStop
  let useB ← beginOnNotice x x.incorrectNotice
  let useC ← beginOnNotice x c.payorReceived
  let throughBroker ← beginOnNotice x b.certificationFailureNoticeFromBroker
  let missing := (x.requiredTINMissing || !x.properTinDigits) && !x.exemptAwaitingTIN &&
    beforeCessation x x.furnishedOn
  let mismatch := useB && beforeCessation x (correctiveNumber x)
  -- A notified payor need not investigate the IRS's confidential underreporting record.
  let under := allowCTrigger x && useC && beforeCessation x stop delayedStop
  let directCert := x.interestCertificationFailed && (!tradable3406 b || b.acquiredDirectly || b.payorNominee)
  let failCert := allowCTrigger x && !x.legacyInterestContract && beforeCessation x x.certifiedOn &&
    (directCert || (tradable3406 b && throughBroker))
  let reportable := x.categoryAndPayeeReportable && x.category != .other && !(belowReportingThreshold x)
  let exempt := x.exemptOrganizationOrGovernment || x.exemptByRegulation || x.otherFederalWithholdingRequired
  let p := Withheld.Backup.mk (moneySubjectToBackup x) reportable x.reportableCalifornia (interestGroup x.category)
    x.ordinaryInstitutionLoanRelease (missing || mismatch) (under || failCert) (reportable && !exempt)
    x.otherRequiredCaliforniaCents
  let us := if Withheld.mustBackup p then 24*p.amount else 0
  let state := Withheld.localBackup p
  let withheld := x.actualFederalCents.getD us
  let here := x.actualStateCents.getD state
  guard (withheld+here≤100*x.amount)
  return ⟨missing,mismatch,under,failCert,reportable,us,state,Withheld.mustBackupCA p,withheld,here⟩

end TaxLaw.BusinessCreditsLaw
