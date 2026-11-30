import TaxLaw.RefundClockCalendar
import TaxLaw.RefundBoth
import TaxLaw.TaxProcedureDecisions
namespace TaxLaw.ReturnsAndCollectionLaw
open Lean
open Remedy
structure IncomeDates where
  facts : Claims
  californiaOverpaidOn : Date
  deriving Repr, FromJson, ToJson

inductive IncomeTiming where
  | dueAt (day : Date)
  | stateLimit (day : Date) (inTime : Bool)
  | deemedFiledAndPaid (filed : Option Date) (filingAndLookback : List (Date × Date)) (available : Nat)
  | federalLimit (x : Window)
  | superseded
  deriving Repr, ToJson, DecidableEq

def claimDates (k : String) (x : IncomeDates) : Option (Resolution IncomeTiming) := do
  let q := x.facts
  guard (q.unextendedDue.valid && q.claimOrAgencyAllowance.valid && x.californiaOverpaidOn.valid &&
    !q.returnFiled.any (fun d => !d.valid || d.stamp>q.claimOrAgencyAllowance.stamp) &&
     q.deposits.all (fun p => p.actual.valid && p.actual.stamp≤q.claimOrAgencyAllowance.stamp))
  let ordinary (answer : IncomeTiming) := Resolution.onlyWhen true .superseded answer
  if k="19363" then
    guard (q.deposits.any (fun d => d.kind == .estimated && d.dollars>0))
    return ordinary (.dueAt q.unextendedDue)
  if k="19306" then
    let finalDay := stateClaimEnd q x.californiaOverpaidOn
    return ordinary (.stateLimit finalDay (q.claimOrAgencyAllowance.stamp≤finalDay.stamp))
  if k="US:6513" then
    return ordinary (.deemedFiledAndPaid (q.returnFiled.map (laterDate q.unextendedDue))
        (q.deposits.map fun p => (paidOn false q p,paidOn true q p)) (leftOver q))
  guard (k=="US:6511")
  return ⟨true,withinThree q,.superseded,.federalLimit (limited false q),.federalLimit (limited true q)⟩

def withheldClaim : IncomeDates :=
  ⟨originalClaims ⟨2029,7,12⟩ 6 18500 13455,date25⟩

def estimatedClaim : IncomeDates :=
  let q := originalClaims ⟨2026,10,15⟩ 6 0 5056
  ⟨{q with deposits := [⟨.estimated,⟨2025,6,15⟩,8500⟩]},date25⟩

theorem payment_kind_matters :
    resolve (claimDates "19363") withheldClaim=none ∧
    resolve (claimDates "19363") estimatedClaim=some (.dueAt date25) := by decide +kernel

/-- Two explicit refund claims filed with the first returns by a single
    calendar-year wage earner. Original calculation supplies the amounts
    and unsuspended horizons. Claims are at/after the unextended due day.
    Disability is the sole time adjustment in this comparison. -/
structure WithDisability where
  base : YoungClaim
  history : History
  deriving Repr, ToJson, FromJson

structure CollectibleAfterPause where
  ordinary : Collectible
  federalDays : Nat
  californiaDays : Nat
  federalRecoverable : Nat
  californiaRecoverable : Nat
  beforeOffsets : Nat
  deriving Repr, ToJson, DecidableEq

def amendedLookback (x : WithDisability) (r : Collectible) : CollectibleAfterPause :=
  let day := x.base.filedBothFirstReturnsAndExplicitValidClaims
  let usa := daysStopped .federalRefund x.history date25 day
  let california := daysStopped .californiaIncome x.history date25 day
  let lookback := r.federalLimit.startOfLookback
  let inWindow := civilDay lookback ≤ civilDay date25+usa
  let stateOk := civilDay day ≤ civilDay r.nominalStateEnd+california
  let a := if inWindow then r.federalLimit.overpaidAfterNextYear else 0
  let b := if stateOk then r.stateOverpayment else 0
  ⟨r,usa,california,a,b,a+b⟩

def forOneTaxpayer (x : WithDisability) :=
  x.base.resident.base.household.filing == .single && x.history.coveredIndividual && x.history.usable
def personalRecovery (x : WithDisability) :=
  if forOneTaxpayer x then (originalRefund x.base).toOption.map (amendedLookback x) else none

theorem first_claim_refunds (x : WithDisability) (r : CollectibleAfterPause) :
    personalRecovery x=some r ↔ forOneTaxpayer x ∧
      ∃ b, originalRefund x.base = .ok b ∧ amendedLookback x b=r := by
  unfold personalRecovery
  cases forOneTaxpayer x <;> cases originalRefund x.base <;> simp [Except.toOption]

theorem no_more_than_overpayments (x : WithDisability) (r : CollectibleAfterPause)
    (posted : personalRecovery x=some r) :
    r.federalRecoverable≤r.ordinary.federalLimit.overpaidAfterNextYear ∧
    r.californiaRecoverable≤r.ordinary.stateOverpayment ∧
    r.federalRecoverable+r.californiaRecoverable=r.beforeOffsets := by
  obtain ⟨_,b,_,rfl⟩ := (first_claim_refunds x r).mp posted
  dsimp [amendedLookback]
  grind

def wageRecovery (stateLimit : Bool) (expected : Nat) : WithDisability :=
  let year := if stateLimit then 2030 else 2029
  let month := if stateLimit then 4 else 10
  ⟨delayedRefund true year month 19,overlapHistory (civilDay ⟨year,month,3⟩) expected⟩

def recovered (w : WithDisability) := (personalRecovery w).map
  (fun r => (r.ordinary.totalAvailable,r.federalRecoverable,r.californiaRecoverable))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem distinct_time_and_amount_limits :
   recovered (wageRecovery false 12)=some (3444,5045,3444) ∧
   recovered (wageRecovery true 12)=some (0,0,3444) ∧
   recovered (wageRecovery true 11)=some (0,0,0) := by decide +kernel

theorem original_claim_dates (k : String) (x : IncomeDates) (v : IncomeTiming) :
    resolve (claimDates k) x=some v ↔ permits (claimDates k) x v :=
  prescribed_effect (claimDates k) x v
end TaxLaw.ReturnsAndCollectionLaw
