import TaxLaw.ForeignOwner
namespace TaxLaw.Overseas
open Lean SourceReading

def cumulative (n : Nat) : Nat :=
  if n ≤ 5 then 8*n else if n == 6 then 55 else if n == 7 then 75 else 100
inductive EarlyDue where
  | none | penaltyForMissed | liquidation | saleSubstantiallyAll (successorAgreement : Bool)
  | cessationOrSimilar | bankruptcy
  deriving DecidableEq, Repr, FromJson, ToJson
def accelerateTax : EarlyDue → Bool
  | .none => false
  | .saleSubstantiallyAll yes => !yes
  | _ => true
structure TransitionCase where
  timelyElection : Bool
  yearOfReturn : Nat
  unextendedReturnNowDue : Nat
  netWith : Nat
  adjustedNetWithout : Nat
  cumulativePaidCents : Nat
  event : EarlyDue
  deriving Repr, ToJson, FromJson
structure Installments where
  instalment : Nat
  amountForYearCents : Nat
  balanceDueCents : Nat
  laterCents : Nat
  excessCents : Nat
  eventDue : Bool
  beforePetition : Bool
  deriving DecidableEq, Repr, ToJson
def roll (x : TransitionCase) : Installments :=
  let n := x.unextendedReturnNowDue+1-x.yearOfReturn
  let net := x.netWith-x.adjustedNetWithout
  let total := 100*net
  let normal := net * cumulative n
  let early := accelerateTax x.event
  let soFar := if early then total else min total normal
  ⟨n,normal-net*cumulative (n-1),soFar-x.cumulativePaidCents,
   total-max soFar x.cumulativePaidCents,x.cumulativePaidCents-total,early,x.event == .bankruptcy⟩
def windingDown (x : TransitionCase) : Except String Installments := do
  if !x.timelyElection || (x.yearOfReturn != 2017 && x.yearOfReturn != 2018) ||
      x.unextendedReturnNowDue < x.yearOfReturn then
    throw "Use an effective §965(h) installment election, whole-dollar 2017 or 2018 net tax, and tax year of return, not calendar year of filing."
  return roll x
def phaseOfPayment : Article "US:965" := ⟨direct TransitionCase.timelyElection windingDown⟩
theorem installments_reconcile (x : TransitionCase) :
    let v := roll x
    v.balanceDueCents+v.laterCents+x.cumulativePaidCents =
      (x.netWith-x.adjustedNetWithout)*100 + v.excessCents ∧
    (accelerateTax x.event → v.laterCents = 0) := by
  cases h : accelerateTax x.event <;> simp [roll,h] <;> omega

def billTax (event : EarlyDue) (since := 2018) : TransitionCase :=
  ⟨true,since,2024,180000,80000,if since == 2017 then 7500000 else 5500000,event⟩

-- §982. Elapsed civil days for petition v. unstayed days for response.
structure Demand where
  overseasRelevant : Bool
  regularProcessFailed : Bool
  byRegisteredOrCertifiedMailToLastKnown : Bool
  listsTimePlaceReasonsDocumentsAndConsequences : Bool
  petitionAfterMail : Option Nat
  responseAfterUnstayedDays : Option Nat
  responseTimeExpired : Bool
  grantedExtraDays : Nat
  pendingAndAppealDays : Nat
  secretaryMovedInRelevantCivilCase : Bool
  reasonableCauseIndependentOfForeignPenalty : Bool
def validDemand (v : Demand) :=
  v.overseasRelevant && v.regularProcessFailed && v.byRegisteredOrCertifiedMailToLastKnown &&
      v.listsTimePlaceReasonsDocumentsAndConsequences
def complied (x : Demand) := x.responseAfterUnstayedDays.any (· < 90+x.grantedExtraDays)
def timelyChallenge (x : Demand) := x.petitionAfterMail.any (· ≤ 90)
def barred (x : Demand) := validDemand x && x.secretaryMovedInRelevantCivilCase &&
  x.responseTimeExpired && !complied x && !x.reasonableCauseIndependentOfForeignPenalty
def production : Article "US:982" :=
  ⟨direct validDemand (fun x => (timelyChallenge x,
     if timelyChallenge x then x.pendingAndAppealDays else 0,barred x))⟩
theorem separate_deadlines (x : Demand) (p : x.petitionAfterMail = some 90)
    (r : x.responseAfterUnstayedDays = some 90) (normal : x.grantedExtraDays = 0) :
    timelyChallenge x = true ∧ complied x = false := by
  simp [timelyChallenge,complied,p,r,normal]
end TaxLaw.Overseas
