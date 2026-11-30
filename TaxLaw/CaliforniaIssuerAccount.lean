import TaxLaw.FederalIssuerAccount

namespace TaxLaw.CorporateEarningsLaw
open Lean
open Advance (Entity Past)
open Payments (Four)

structure RevokedExemption where
  actualNoticeToPay : Bool
  irsDeniedOrRevoked : Bool
  ordinaryIRSNoticeInferenceRebutted : Bool
  deriving Repr, FromJson, ToJson
def revocationExcuses (r : RevokedExemption) :=
  !r.actualNoticeToPay && (!r.irsDeniedOrRevoked || r.ordinaryIRSNoticeInferenceRebutted)
structure StateEstimateRelief where
  onlyMinimumAndSubsDue19025Established : Bool := false
  -- Match credit identifiers, so an item cannot count twice.
  withheld18662IDs : List Nat := []
  netIncomeAndPortionWithheld : Option (Nat × Nat) := none
  retroactiveRevocation23731 : Option RevokedExemption := none
  increasedUnderpaymentFromLawChapteredAndOperative2025 : Four := zeroPayments
  deriving Repr, FromJson, ToJson
structure StateDepositYear where
  current : CaliforniaEstimate
  account : DepositHistory
  category : Entity
  financial : Bool
  financialPrior : Option BankEstimate := none
  relief : StateEstimateRelief := {}
  calendarWithoutOtherWaiversVerified : Bool
  deriving FromJson, ToJson, Repr
def pastOnState (x : StateDepositYear) : Option Past := do
  let past := x.account.past
  if x.financial && Advance.priorAllowed past then
    let p ← x.financialPrior
    let prior ← due19021 p
    return {past with annualLiability := prior}
  guard x.financialPrior.isNone
  return past
def withheldOnState (x : StateDepositYear) : Option Nat := do
  let ids := x.relief.withheld18662IDs
  guard (ids.length == ids.eraseDups.length)
  let actual := x.account.payments.filter (fun p => ids.contains p.sourceID)
  guard (actual.length == ids.length && actual.all (fun p => p.credited.stamp ≥ 20250415))
  return (actual.map (·.cents)).sum

structure PeriodException where
  cumulativePaidCents : Nat
  priorTargetCents : Option Nat
  priorExceptionMet : Bool
  projection : PeriodProjection
  annualizedExceptionMet : Bool
  seasonalExceptionMet : Bool
  deriving Repr, ToJson, DecidableEq
def stateExceptionApplies (p : PeriodException) :=
  p.priorExceptionMet || p.annualizedExceptionMet || p.seasonalExceptionMet
def paidThroughCA (x : StateDepositYear) (k : Fin 4) :=
  paymentsBy (timelyThrough true x.category k) x.account.payments
def statePeriodException (x : StateDepositYear) (p : Past) (annual floor : Nat)
    (methods : List PeriodProjection) (k : Fin 4) : PeriodException :=
  let paid := paidThroughCA x k
  let large := Advance.large true p
  let target := if large then Advance.regularPlan true p annual floor
    else Advance.ordinary true (max floor p.annualLiability) floor
  let canUse := Advance.priorAllowed p && (!large || (p.annualLiability < annual && k.val < 2))
  let prior := if canUse then some (Advance.cumulative target k) else none
  -- Form 5806, line 30 conditions the large company's first-installment
  -- exception on timely recapture by the second installment.
  let both := paidThroughCA x 0 ≥ target.first && paidThroughCA x 1 ≥ target.first+target.second
  let met := prior.any (fun n => paid ≥ n) && (!large || both)
  let proj := atPeriod methods k
  ⟨paid,prior,met,proj,proj.annual.any (fun n => paid ≥ n.cumulativeTargetCents),
    proj.seasonal.any (fun n => paid ≥ n.cumulativeTargetCents)⟩

structure StateEstimatedPayments where
  annualTax : Nat
  parentAndSubMinimum : Nat
  largeCompany : Bool
  minimumOnly19149 : Bool
  basedOnCurrentCents : Four
  withheldCents : Nat
  fullTaxWithheld : Bool
  netFullySubjectToWithholdingAndMinimumMet : Bool
  revocationWithoutNotice : Bool
  periodicExceptions : List PeriodException
  attach5806ForExceptionalMethod : Bool
  payments : PaymentAccount
  deriving DecidableEq, Repr, ToJson
def stateDepositAccount (x : StateDepositYear) : Option StateEstimatedPayments := do
  let s := x.account
  let r := x.relief
  let c := x.current
  guard (x.calendarWithoutOtherWaiversVerified && depositHistoryComplete true s &&
    (c.verifiedSubsIncludingLaterAcquisitions.isEmpty || x.category == .sCorporation) &&
    (!r.retroactiveRevocation23731.isSome || Advance.charity x.category))
  let p ← pastOnState x
  let annual ← part11Estimate c
  let fees ← splitSubFees c
  let minimum := c.parentMinimum+fees.sum
  let large := Advance.large true p
  let simple := c.firstExcessMonth ≤ 3 && fees.sum == fees.first
  guard (simple || (!Advance.priorAllowed p && s.methods.annual.isNone && s.methods.seasonal.isNone))
  let flat := !large && r.onlyMinimumAndSubsDue19025Established && minimum > 0
  let floorByDate := addPayments ⟨100*c.parentMinimum,0,0,0⟩ (byQuarter (fun k => 100*Advance.part fees k))
  let normal ← payable19025 c
  let due := if flat then floorByDate else normal
  let methods ← companyProjections ⟨true,x.category,x.financial,minimum⟩ s.methods
  let one := statePeriodException x p annual minimum methods
  let exceptions := quarterNumbers.map one
  let withheld ← withheldOnState x
  let fully := annual > 0 && withheld ≥ 100*annual
  let allItems := withheld > 0 && r.netIncomeAndPortionWithheld.any (fun a => a.1 > 0 && a.1 ≤ a.2) &&
    quarterNumbers.all (fun k => paidThroughCA x k ≥ Advance.cumulative floorByDate k)
  let revoked := r.retroactiveRevocation23731.any revocationExcuses
  let relief := byQuarter fun k =>
    if fully || allItems || revoked || stateExceptionApplies (one k) then Advance.part due k
    else Advance.part r.increasedUnderpaymentFromLawChapteredAndOperative2025 k
  let ledger ← calendarAccount true x.category due relief s.payments
  let usesAlternative := exceptions.any (fun a => a.annualizedExceptionMet || a.seasonalExceptionMet)
  return ⟨annual,minimum,large,flat,due,withheld,fully,allItems,revoked,exceptions,usesAlternative,ledger⟩

def twoStatePayments (big : Bool) (april june : Nat) : StateDepositYear :=
  let hist := businessHistory 4000 (if big then 1000000 else 999999)
  let deposits := [⟨1,⟨2025,4,15⟩,april⟩,⟨2,⟨2025,6,16⟩,june⟩]
  ⟨⟨true,10000,800,1,[]⟩,⟨hist,true,deposits,{}⟩,.ordinary,false,none,{},true⟩
def firstStateRisk (x : StateDepositYear) :=
  (stateDepositAccount x).bind fun y => (y.payments.installments.head?).map (fun p => p.shortfallCents-p.exceptedCents)
theorem missed_exception_restores_current_basis :
    firstStateRisk (twoStatePayments false 120000 0) = some 0 ∧
    firstStateRisk (twoStatePayments false 119999 0) = some 180001 ∧
    firstStateRisk (twoStatePayments true 120000 580000) = some 0 ∧
    firstStateRisk (twoStatePayments true 120000 579999) = some 180000 := by decide +kernel
def minimumDueOnly (big : Bool) :=
  {twoStatePayments big 80000 0 with relief := {onlyMinimumAndSubsDue19025Established := true}}
theorem minimum_and_new_law :
    firstStateRisk (minimumDueOnly false) = some 0 ∧
    firstStateRisk (minimumDueOnly true) = some 220000 ∧
    firstStateRisk {twoStatePayments false 119999 0 with relief :=
      {increasedUnderpaymentFromLawChapteredAndOperative2025 := ⟨80000,0,0,0⟩}} = some 100001 := by decide +kernel
end TaxLaw.CorporateEarningsLaw
