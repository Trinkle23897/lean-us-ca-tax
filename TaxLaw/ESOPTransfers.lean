import TaxLaw.SharedPlans

namespace TaxLaw.EmployeePlan
open Lean SourceReading
open California (Date)

-- §409(o), calendar plans, account excludes unpaid §404(a)(9) loan shares.
def commenceBy (electionAndConsents disabilityDeathNormalRetirement hiredBack : Bool)
    (separatedCycle : Nat) : Option Nat :=
  if !electionAndConsents || (hiredBack && !disabilityDeathNormalRetirement) then none
  else some (separatedCycle + (if disabilityDeathNormalRetirement then 1 else 6))
def paymentYears (includedBalance : Nat) :=
  5 + min 5 (Retirement.centsUp (includedBalance-1415000) 280000)

-- §409(n). The 25% test reaches ownership at allocation OR within
-- the year ending on the sale. It is independent of the ten-year test.
structure Award where
  securities1042OrSubstitutes : Bool
  sold : Date
  finalDebtAllocation : Option Date
  allocated : Date
  electingSeller : Bool
  related267 : Bool
  descendant : Bool
  descendantAllocationBP : Nat
  maximumClassOwnershipBP : Nat
  benefitValue : Nat
  deriving Repr, ToJson, FromJson
def restrictedUntil (a : Award) :=
  let ten := ISO.afterMonths a.sold 120
  let final := a.finalDebtAllocation.getD ten
  if final.stamp < ten.stamp then ten else final
def violation (a : Award) :=
  let relative := a.related267 && !(a.descendant && a.descendantAllocationBP ≤ 500)
  let period := a.allocated.stamp ≤ (restrictedUntil a).stamp
  a.securities1042OrSubstitutes && a.sold.stamp ≤ a.allocated.stamp &&
    ((period && (a.electingSeller || relative)) || a.maximumClassOwnershipBP > 2500)
def deemedPaid (a : Award) := if violation a then a.benefitValue else 0
def allocatedStocks : Article "US:409" :=
  ⟨direct violation deemedPaid⟩
def awardTax : Article "US:4979A" :=
  ⟨direct violation (fun a => 50*deemedPaid a)⟩
def disqualifiedS (person groupOfFamily totalDeemed : Nat) :=
  totalDeemed > 0 && (10*person ≥ totalDeemed || 5*groupOfFamily ≥ totalDeemed)
def nonallocationS (holdsEmployerStock : Bool) (disqualified total : Nat) :=
  holdsEmployerStock && total > 0 && 2*disqualified ≥ total
def equityTaxCents (blocked firstNonallocationYear : Bool)
    (violationValue allDeemedDisqualifiedValue syntheticShareValue : Nat) :=
  if blocked then 50*((if firstNonallocationYear then allDeemedDisqualifiedValue else violationValue)+syntheticShareValue)
  else 0
theorem descendant_still_tested (a : Award)
    (used : a.securities1042OrSubstitutes) (before : a.sold.stamp ≤ a.allocated.stamp)
    (interest : a.maximumClassOwnershipBP > 2500) :
    deemedPaid {a with descendant := true,descendantAllocationBP := 500} = a.benefitValue := by
  simp [deemedPaid,violation,used,before,interest]

inductive Departure where
  | ordinary | death | disability | retire (ageMonths : Nat) | yearBreak
  | exchange368 | cooperativeLiquidation332 | requiredDiversification
  deriving Repr, ToJson, FromJson
def reversal : Departure → Bool
  | .ordinary => false
  | .retire n => n ≥ 714
  | _ => true

-- One block of covered shares with uniform prices, no reorganizations
-- except §4978(d). Keep counts after an excepted disposition, too.
structure ESOPSale where
  gratuitous664g : Bool
  obtained : Date
  sold : Date
  postSaleTestCount : Nat
  postDispositionCount : Nat
  valueHeldAfterBP : Nat
  sharesDisposed : Nat
  coveredWithinPeriod : Nat
  otherBeforeDisposition : Nat
  dollarsEach : Nat
  employeeDistributionFairValueEach : Option Nat
  reason : Departure
  verifiedOneLotEmployerSharesRequiredStatementAndCounts : Bool
  deriving Repr, ToJson, FromJson
def fallen (x : ESOPSale) :=
  x.postDispositionCount < x.postSaleTestCount ||
    x.valueHeldAfterBP < (if x.gratuitous664g then 6000 else 3000)
-- §4978(d)(2)-(3) treat these exchanges as no disposition.
def continuingSecurity : Departure → Bool
  | .exchange368 | .cooperativeLiquidation332 => true
  | _ => false
def coveredOut (x : ESOPSale) :=
  if continuingSecurity x.reason then 0 else
  min x.coveredWithinPeriod (x.sharesDisposed-(if reversal x.reason then x.otherBeforeDisposition else 0))
def involvedSale (x : ESOPSale) :=
  if reversal x.reason || !fallen x || x.sold.stamp ≤ x.obtained.stamp ||
      (ISO.afterMonths x.obtained 36).stamp < x.sold.stamp then 0
  else coveredOut x * max x.dollarsEach (x.employeeDistributionFairValueEach.getD 0)
def securitiesTax : Article "US:4978" :=
  ⟨direct (fun q => q.verifiedOneLotEmployerSharesRequiredStatementAndCounts) (fun x => 10*involvedSale x)⟩
theorem qualified_last (x : ESOPSale) (except : reversal x.reason)
    (available : x.sharesDisposed ≤ x.otherBeforeDisposition) :
    involvedSale x = 0 ∧ coveredOut x = 0 := by
  simp [involvedSale,coveredOut,except,Nat.sub_eq_zero_of_le available]

structure StockReview where
  sale : ESOPSale
  independent1042Award : Award
  includedAccountBalance : Nat
  deriving Repr, ToJson, FromJson
structure StockEffect where
  coveredSharesUsed : Nat
  employerSaleExciseCents : Nat
  allocationRestrictedUntil : Date
  allocationDeemedDistributed : Nat
  employerAllocationExciseCents : Nat
  defaultInstallmentYearsAtMost : Nat
  deriving Repr, ToJson, DecidableEq

def planStock (q : StockReview) : Except String StockEffect := do
  let x := q.sale
  let a := q.independent1042Award
  if !x.verifiedOneLotEmployerSharesRequiredStatementAndCounts ||
    !x.obtained.valid || !x.sold.valid2025 || !(ISO.afterMonths x.obtained 36).valid ||
    x.sold.stamp ≤ x.obtained.stamp || x.valueHeldAfterBP > 10000 ||
    x.postDispositionCount+x.sharesDisposed != x.otherBeforeDisposition+x.coveredWithinPeriod ||
    !a.sold.valid || !a.allocated.valid2025 || a.sold.stamp > a.allocated.stamp ||
    !(ISO.afterMonths a.sold 120).valid || !a.finalDebtAllocation.all Date.valid then
    throw "Use a single 1042 or 664(g) lot, established assessment base, departure and attribution. Resolve any further sales, missing debt maturity and 409(p) separately."
  return ⟨coveredOut x,10*involvedSale x,restrictedUntil a,deemedPaid a,50*deemedPaid a,
           paymentYears q.includedAccountBalance⟩
def employerShares (months allocatedBP : Nat) : StockReview :=
  let x := ESOPSale.mk false ⟨2023,5,2⟩ ⟨2025,3,2⟩ 2000 1900 4000 100 1600 400 80 (some 100)
    (.retire months) true
  let a := Award.mk true ⟨2014,6,15⟩ (some ⟨2026,7,31⟩) ⟨2025,8,9⟩ false true true allocatedBP 500 17000
  ⟨x,a,1415001⟩
end TaxLaw.EmployeePlan
