import TaxLaw.InterestPortions
import TaxLaw.SortedBy
namespace TaxLaw.Additions
open SourceReading Procedure Merchants Lean
open Remedy Payments
structure Regular where
  resident : Personal.Input
  usPrior : Option Prior
  statePrior : Option Prior
  usWithholding : Nat
  federalEstimates : List SALT.Deposit
  state453AInterestIn63 : Nat
  datesConfirmedRegularNoWaiversOrEarlyReturn : Bool
  deriving Repr,ToJson,FromJson
structure Underpayment where
  requiredCents : Nat
  byInstallmentRoundedCents : List Nat
  onceRoundedCents : Nat
  deriving Repr,ToJson,DecidableEq
def events (loc : Place) (held : Nat) (xs : List SALT.Deposit) :=
  let heldDays := nominal (installments loc (100*held))
  let deposits := xs.map (fun x => Event.mk x.on (100*x.amount))
  SortedBy.oldest (·.day.stamp) (deposits++heldDays)
def estimate (loc : Place) (required held : Nat) (xs : List SALT.Deposit) : Underpayment :=
  let due := nominal (installments loc required)
  let all := byQuarter (loc == .federal) (events loc held xs) 0 due
  ⟨required,all.map penaltyCents,penaltyCents all.sum⟩
def quarterly : Article "US:6654" :=
  ⟨onFacts (fun x : Nat × Nat × List SALT.Deposit => estimate .federal x.1 x.2.1 x.2.2)⟩
structure DaysBoth where
  us : Underpayment
  california : Underpayment
  combinedCents : Nat
  deriving Repr,ToJson,DecidableEq
def deposits (prior : Option Prior) (held : Nat) (xs : List SALT.Deposit) : Deposits :=
  xs.foldl dated ⟨prior,held,⟨0,0,0,0⟩,0⟩
def estimatePair (x : Regular) : Except String DaysBoth := do
  let t ← Personal.calculate x.resident
  let some s := x.resident.localTaxes? | throw "Supply the state withholding and estimate ledger."
  let payments := SALT.estimates s
  if !x.datesConfirmedRegularNoWaiversOrEarlyReturn ||
      !(x.federalEstimates ++ payments).all (fun d =>
        d.on.valid && d.on.stamp ≥ 20250101 && d.on.stamp ≤ date25.stamp) then
    throw "Need calendar-year regular individual, 2210 and 5805 basis checked, deemed withholding, no exceptions or changed dates."
  let summary ← reconcile x.resident t ⟨deposits x.usPrior x.usWithholding x.federalEstimates,
    deposits x.statePrior 0 [], x.state453AInterestIn63⟩
  let f := estimate .federal summary.federal.requiredCentsBeforeWithholding x.usWithholding x.federalEstimates
  let c := estimate .california summary.california.requiredCentsBeforeWithholding s.caWithholding payments
  return ⟨f,c,f.onceRoundedCents+c.onceRoundedCents⟩
def payOne (month day : Nat) : Regular :=
  let p := SALT.Deposit.mk ⟨2025,month,day⟩ 5200
  let s := SALT.Ledger.mk true 0 [p] 0 0 none .income 0 0 none 0
  ⟨{Cases.baseline with localTaxes? := some s},none,none,0,[{p with amount := 14000}],0,true⟩
end TaxLaw.Additions
