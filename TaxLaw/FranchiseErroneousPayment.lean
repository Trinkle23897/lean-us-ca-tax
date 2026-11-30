import TaxLaw.IncomeLimitationConsents
import TaxLaw.FranchiseCreditInterest
namespace TaxLaw.StateProcedureLaw
open CodeConstructionLaw Lean
open California (Date)
open California.Statute (plusDays)

-- Distinguish an assessment period with no end from an unknown deadline.
inductive NpaWindow where
  | determined (through : Date)
  | measured (agreements : LimitationConsents)
  | requiredReturnUnfiled | fraudulentReturnWithIntentToEvade | investigate
  deriving Repr, ToJson, FromJson
def npaOpen : NpaWindow → Bool
  | .requiredReturnUnfiled | .fraudulentReturnWithIntentToEvade => true
  | _ => false
def lastNpaDay : NpaWindow → Option Date
  | .determined d => if d.valid then some d else none
  | .measured q => (resultOfConsents q).map (·.assessmentEnd)
  | _ => none

inductive ErrantTransfer where
  | credit | directDeposit | check | otherRefund
  deriving Repr, DecidableEq, ToJson, FromJson
inductive TransferCause where
  | taxpayer | preparer | electronicReturnOriginator | agency | unrelatedParty | unknown
  deriving Repr, DecidableEq, ToJson, FromJson
structure RefundDemand where
  date : Date
  demandMade : Bool
  noticeAndDemandMailedToPayee : Bool
  lastKnownAddress : Bool
  deriving Repr, ToJson, FromJson
structure ErrantPayment where
  transfer : ErrantTransfer
  made : Date
  payeeIsThirdParty : Bool
  paidOrCredited : Nat
  portionDueToThisPayee : Nat
  cause : TransferCause
  taxpayerOrRelatedPartyContributed : Bool
  ftbDeterminedError : Bool
  assessment : NpaWindow
  demand : Option RefundDemand
  closures : Option (List Date)
  checkReturnedUncashed : Bool
  chargeThrough : Date
  account : AccountType
  periodTaxUnderpaymentCents : Nat
  samePeriodNotices : List RateNotice
  deriving Repr, ToJson, FromJson
def recoverablePrincipal (q : ErrantPayment) :=
  if q.transfer == .check && q.checkReturnedUncashed then 0
  else q.paidOrCredited - q.portionDueToThisPayee
def yearTwo (q : ErrantPayment) := withClosures (Procedure.months q.made 24) q.closures
def refundRecoveryDay (q : ErrantPayment) : Option Date := do
  guard q.made.valid
  let assessment ← lastNpaDay q.assessment
  withClosures (Remedy.laterDate (Procedure.months q.made 24) assessment) q.closures
def withinRefundRecovery (q : ErrantPayment) (day : Date) :=
  q.made.valid && day.valid && q.made.stamp ≤ day.stamp &&
   (npaOpen q.assessment || (yearTwo q).any (·.stamp ≥ day.stamp) ||
    (refundRecoveryDay q).any (·.stamp ≥ day.stamp))
def demandMadeOn (q : ErrantPayment) : Option Date := do
  let d ← q.demand
  guard (d.demandMade && q.made.valid && d.date.valid && q.made.stamp ≤ d.date.stamp)
  return d.date
def graceOnErrantRefund (q : ErrantPayment) :=
  q.transfer != .credit && recoverablePrincipal q > 0 &&
    q.cause != .taxpayer && !q.taxpayerOrRelatedPartyContributed
def errantRefundOrigin (q : ErrantPayment) : Option Date := do
  guard q.made.valid
  if graceOnErrantRefund q then return plusDays 30 (← demandMadeOn q)
  return q.made

-- Split at the first day *after* the applicable large-corporation date.
-- A day-30 settlement with competing statutory and FTB readings is left
-- for review exactly when it could change interest on the interval.
def underpaymentSpans (first last : Date) (account : AccountType) (underprincipal : Nat)
    (notices : List RateNotice) : Option (List Reciprocal.Span) := do
  let ordinary ← creditSpans false first last
  let d : InterestDay := ⟨first,underprincipal,account,false,false,true,notices,.published⟩
  if first.stamp ≥ last.stamp || !largeCase d then return ordinary
  let firstHigh (throughDay30 : Bool) :=
    let applicable := applicableDay d throughDay30
    let start := (applicable.map (plusDays 1)).getD last
    Remedy.laterDate first (earlierDay start last)
  let switchDay := firstHigh false
  guard (switchDay == firstHigh true && (adjustedRateBP d).isSome)
  let normal ← creditSpans false first switchDay
  let high ← creditSpans false switchDay last
  return normal ++ high.map (fun span => {span with annualBP := span.annualBP + 200})
def erroneousInterest (q : ErrantPayment) : Option Nat := do
  guard (q.made.valid && q.chargeThrough.valid && q.made.stamp ≤ q.chargeThrough.stamp)
  if recoverablePrincipal q == 0 then return 0
  guard (q.demand.all (fun d => !d.demandMade || (demandMadeOn q).isSome))
  if graceOnErrantRefund q && (demandMadeOn q).isNone then return 0
  let first ← errantRefundOrigin q
  let intervals ← underpaymentSpans first q.chargeThrough q.account q.periodTaxUnderpaymentCents q.samePeriodNotices
  return Reciprocal.interestCents (recoverablePrincipal q) intervals
def erroneousChargeRow (applies : Bool) (q : ErrantPayment) :=
  let eligible := applies && q.made.valid && recoverablePrincipal q > 0
  let grace := graceOnErrantRefund q
  let first := errantRefundOrigin q
  let amount := erroneousInterest q
  [clause (eligible && grace) False (Effect.instruction "Under §19104(c), abate all interest on the erroneous refund until 30 days after repayment demand."),
   clause (eligible && q.transfer != .credit && !grace) False (.instruction "Causation by the taxpayer or a related party excludes the mandatory refund-interest abatement."),
   clause (eligible && first.isSome) False (.deadline (first.getD q.made)),
   clause (eligible && amount.isSome) False (.cents (amount.getD 0)),
   clause (eligible && amount.isNone) False (.review "Check the demand date, daily principal, published rates and any large corporate underpayment notices.")]

structure MistakenRefundSuit where
  payment : ErrantPayment
  sacramentoCounty : Bool
  competentCourt : Bool
  byFtbInNameOfPeople : Bool
  broughtOn : Date
  deriving Repr, ToJson, FromJson
def recoversInCourt (q : MistakenRefundSuit) :=
  let p := q.payment
  recoverablePrincipal p > 0 && withinRefundRecovery p q.broughtOn &&
   q.sacramentoCounty && q.competentCourt && q.byFtbInNameOfPeople
def recaptureSuitRows (src : String) (q : MistakenRefundSuit) : Plan Effect :=
  let p := q.payment
  let scope := p.made.valid && recoverablePrincipal p > 0
  let action := recoversInCourt q
  let day := refundRecoveryDay p
  ⟨src,[
    [clause scope False (.instruction "FTB may sue in the name of the People in a competent Sacramento County court to recover the erroneous portion plus §19521 interest, even if the taxpayer or a related person caused it."),
     clause (action && p.payeeIsThirdParty) False (.instruction "Proceed against the third-party recipient."),
     clause (action && !p.payeeIsThirdParty) False (.instruction "Proceed against the taxpayer."),
     clause action False (.cents (recoverablePrincipal p))],
    [clause (scope && (yearTwo p).isSome) False (.deadline ((yearTwo p).getD p.made))],
    [clause (scope && day.isSome) False (.instruction "The later of two years and the last NPA mailing day controls."),
     clause (scope && day.isSome) False (.deadline (day.getD p.made)),
     clause (scope && npaOpen p.assessment) False (.instruction "The period continues while assessment is open without limitation."),
     clause (scope && day.isNone && !npaOpen p.assessment) False (.review "Verify the additional NPA mailing period.")],
    erroneousChargeRow scope p]⟩
def issuedToThirdParty : ErrantPayment :=
  ⟨.check,⟨2025,6,1⟩,true,40000,3500,.agency,false,true,.determined ⟨2029,4,15⟩,
   some ⟨⟨2025,6,2⟩,true,true,true⟩,none,false,⟨2025,7,3⟩,.personal,0,[]⟩
def mistakenSuit : MistakenRefundSuit := ⟨issuedToThirdParty,true,true,true,⟨2025,7,3⟩⟩
theorem errant_interest_after_demand :
    let refund := issuedToThirdParty
    erroneousInterest refund = some 7 ∧
    erroneousInterest {refund with chargeThrough := ⟨2025,7,2⟩} = some 0 ∧
    erroneousInterest {refund with demand := none} = some 0 ∧
    erroneousInterest {refund with checkReturnedUncashed := true} = some 0 ∧
    errantRefundOrigin {refund with taxpayerOrRelatedPartyContributed := true} = some ⟨2025,6,1⟩ ∧
    errantRefundOrigin {refund with transfer := .credit} = some ⟨2025,6,1⟩ := by decide +kernel
theorem recovery_requires_timeliness_and_venue :
    recoversInCourt {mistakenSuit with broughtOn := ⟨2029,4,15⟩} ∧
    !recoversInCourt {mistakenSuit with broughtOn := ⟨2029,4,16⟩} ∧
    !recoversInCourt {mistakenSuit with sacramentoCounty := false} ∧
    recoversInCourt {mistakenSuit with
      payment := {issuedToThirdParty with assessment := .requiredReturnUnfiled},broughtOn := ⟨2032,3,31⟩} :=
    by decide +kernel
end TaxLaw.StateProcedureLaw
