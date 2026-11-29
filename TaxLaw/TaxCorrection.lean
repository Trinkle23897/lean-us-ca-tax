import TaxLaw.CorrectionFacts
namespace TaxLaw.Elections
open Lean SourceReading
open California (Date)

structure Redetermination where
  year : Nat
  declared : Nat
  earlierDeficiencies : Nat
  rebates : Nat
  correctedOnlyForThisItem : Nat
  wrongfullyCollectedInterestAndAdditions : Nat
  unrelatedSetoffRequested : Int
  deriving Repr, ToJson, FromJson
def taxDetermined (p : Redetermination) := p.declared + p.earlierDeficiencies-p.rebates
def delta (p : Redetermination) : Int :=
  (p.correctedOnlyForThisItem:Int)-taxDetermined p-p.wrongfullyCollectedInterestAndAdditions
structure Mitigation where
  facts : Finding
  errorYear : Redetermination
  affected172Or1212Only : List Redetermination
  actionOn : Date
  oneItemCompleteYearsFinalFactsOtherTimeLimitsResolved : Bool
  deriving Repr, ToJson, FromJson
structure Remedy where
  qualifies : Bool
  nominalLastDay : Date
  inTime : Bool
  collectiblePositiveRefundNegative : List (Nat × Int)
  deriving Repr, ToJson, DecidableEq
def remedy (m : Mitigation) : Remedy :=
  let d := m.facts.atDate
  let ok := adjust m.facts (delta m.errorYear > 0)
  let timely := ISO.within d 12 m.actionOn
  ⟨ok,ISO.afterMonths d 12,timely,
   if ok && timely then (m.errorYear::m.affected172Or1212Only).map (fun p => (p.year,delta p)) else []⟩
def validAdjustment (m : Mitigation) :=
  let ys := m.errorYear::m.affected172Or1212Only
  m.oneItemCompleteYearsFinalFactsOtherTimeLimitsResolved && m.facts.atDate.valid &&
    m.actionOn.valid && (ISO.afterMonths m.facts.atDate 12).valid &&
    delta m.errorYear != 0 && ((ys.map (·.year)).eraseDups.length == ys.length) &&
    ys.all (fun t => t.rebates ≤ t.declared+t.earlierDeficiencies &&
      (delta t == 0 || decide (delta t > 0) == decide (delta m.errorYear > 0)))
def correctionAmounts : Article "US:1314" := ⟨direct validAdjustment remedy⟩
def correction (m : Mitigation) : Except String Remedy :=
  if validAdjustment m then .ok (remedy m)
  else .error "Confirm finality dates, relationship times, carryovers and unadjusted one-year deadline. Exclude holidays, mixed directions, altered agreements and other offsets."
theorem no_setoff (x : Redetermination) (n : Int) :
    delta {x with unrelatedSetoffRequested := n} = delta x := rfl
theorem no_employment_cure (m : Mitigation) (e : m.facts.employmentTax) :
    (remedy m).collectiblePositiveRefundNegative = [] := by
  simp [remedy,adjust,generalCorrection,e]
def refundJuly (day : Nat) : Mitigation :=
  ⟨⟨.courtFinal,⟨2025,7,8⟩,.includedTwice,.same,true,true,true,false,false,false,true,false⟩,
    ⟨2018,25000,3000,200,23000,500,2500⟩,[⟨2019,10000,0,0,9100,0,0⟩],⟨2026,7,day⟩,true⟩
def twiceOmitted (openAtFirst : Bool) : Mitigation :=
  let p := refundJuly 7
  {p with
    affected172Or1212Only := [],errorYear := ⟨2018,25000,0,0,30000,0,500⟩,
    facts := {p.facts with
      error := .doubleExclusion false,inErrorYear := .spouses,
      openAtFirstSpecifiedWrittenAssertion := openAtFirst,positionsAdoptedAgainstEarlierTreatment := false}}

-- §1351 one recovery, after elective recomputation with current-year
-- §11 rates, benefits, previous recoveries, credits and carryovers.
structure ForeignSeizure where
  domesticBothYears11Or801 : Bool
  eligibleTakingAndElection : Bool
  cashPlusReceiptValue : Nat
  life807Release : Nat
  earlierRecoveries : Nat
  deductibleLoss : Nat
  recomputedPriorIncrease : Nat
def expropriation (p : ForeignSeizure) :=
  let n := p.cashPlusReceiptValue+p.life807Release
  let exempt := min n (p.deductibleLoss-p.earlierRecoveries)
  (exempt,n-exempt,if exempt == 0 then 0 else p.recomputedPriorIncrease)
def seizure : Article "US:1351" :=
  ⟨direct (fun q => q.domesticBothYears11Or801 && q.eligibleTakingAndElection) expropriation⟩
theorem no_second_recovery (q : ForeignSeizure) (t : q.earlierRecoveries ≥ q.deductibleLoss) :
    expropriation q = (0,q.cashPlusReceiptValue+q.life807Release,0) := by
  simp [expropriation,Nat.sub_eq_zero_of_le t]
end TaxLaw.Elections
