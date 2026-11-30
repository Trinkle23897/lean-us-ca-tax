import TaxLaw.MethodChanges

namespace TaxLaw.Accounts
open SourceReading Lean
open California (Date)

structure Redemption where
  eligibleDiscountOrSubstitute : Bool
  alreadyIncludedByMethod : Bool
  previouslyElected : Bool
  permittedChange : Bool
  newElection : Bool
  ownedAtBeginning : Bool
  priorIncrease : Nat
  annualIncrease : Nat

def redemption (x : Redemption) :=
  let active := x.newElection || (x.previouslyElected && !x.permittedChange)
  if !active || x.alreadyIncludedByMethod then none
  else some (x.annualIncrease + if !x.previouslyElected && x.ownedAtBeginning then x.priorIncrease else 0)

def discount : Article "US:454" := ⟨direct Redemption.eligibleDiscountOrSubstitute redemption⟩
/-- Under RTC §24674(a) eligibility here means a discount obligation
    without stated interest and with scheduled redemption increases.
    Only the current-year increment is assigned by this section.
    Any historical adjustment under §24721 is computed separately. -/
def redemptionCA (x : Redemption) := redemption {x with priorIncrease := 0}
def discountCA : Article "CA:24674" :=
   ⟨direct Redemption.eligibleDiscountOrSubstitute redemptionCA⟩

structure Advance where
  eligibleLiabilitySpansYears : Bool
  accrual : Bool
  effectiveElectionIncludesReceipt : Bool
  organizedWithoutStockAndDistribution : Bool
  months : Nat
  permittedImmediateIfWithin12 : Bool
  diesOrDissolves : Bool
  lastYearInStateTax : Bool
  liabilityEnds : Bool
  previouslyUnreported : Nat
  allocableNow : Nat
  deriving Repr, ToJson, FromJson

def validAdvance (dues : Bool) (x : Advance) :=
  x.eligibleLiabilitySpansYears && x.accrual && x.effectiveElectionIncludesReceipt &&
    x.months > 0 && x.allocableNow ≤ x.previouslyUnreported &&
    (!dues || (x.organizedWithoutStockAndDistribution && x.months ≤ 36))

def flushBalance (ca : Bool) (x : Advance) :=
  (x.months ≤ 12 && x.permittedImmediateIfWithin12) || x.liabilityEnds ||
    (if ca then x.lastYearInStateTax else x.diesOrDissolves)
def revenue (ca : Bool) (x : Advance) :=
  if flushBalance ca x then x.previouslyUnreported else x.allocableNow

def timing (dues ca : Bool) :=
  checked (validAdvance dues) (flushBalance ca) Advance.allocableNow
    Advance.previouslyUnreported (revenue ca) (fun _ _ => rfl)

def subscriptions : Article "US:455" := ⟨timing false false⟩
def memberships : Article "US:456" := ⟨timing true false⟩
def subscriptionsCA : Article "CA:24676" := ⟨timing false true⟩

theorem exit_accelerates (p : Advance) (y : p.lastYearInStateTax) :
    revenue true p = p.previouslyUnreported := by simp [revenue,flushBalance,y]

inductive Series where | periodical | paperback | recording
  deriving DecidableEq, Repr, ToJson, FromJson

structure Copy where
  kind : Series
  accrualAndEffectiveClassElection : Bool
  obligationAtSaleForUnsold : Bool
  returnedOrSatisfactoryEvidence : Date
  priceAdjustmentAgreed : Date
  shorterCutoff : Option Date
  contractual : Nat
  adjustedForFailure : Nat
  deriving Repr, ToJson, FromJson

def returnEnd (s : Copy) : Nat :=
  let usual := if s.kind == .periodical then 20260315 else 20260515
  min usual ((s.shorterCutoff.map Date.stamp).getD usual)

def qualified (x : Copy) :=
  x.accrualAndEffectiveClassElection && x.obligationAtSaleForUnsold &&
    max x.returnedOrSatisfactoryEvidence.stamp x.priceAdjustmentAgreed.stamp ≤ returnEnd x
def excluded (x : Copy) := if qualified x then min x.contractual x.adjustedForFailure else 0

structure History where
  initial : Nat
  opening : Nat
  prevYearWouldExclude : Nat
  first : Bool
  deriving Repr, ToJson, FromJson

def movement (excludedNow : Nat) (a : History) :=
  let closing := min excludedNow a.initial
  let extra := if a.first then a.initial-a.prevYearWouldExclude else 0
  (closing,(closing:Int) - a.opening + extra)

def returns : Article "US:458" :=
  ⟨direct (fun _ => true) (fun q : Copy × History =>
    let n := excluded q.1
    (n,if q.1.kind == .periodical then none else some (movement n q.2)))⟩
def returnsLocal : Article "CA:24676.5" := ⟨returns.rule⟩

theorem suspense_bound (n : Nat) (a : History) :
    (movement n a).1 ≤ a.initial ∧ (movement n a).1 ≤ n := by simp only [movement]; omega

structure Publisher where
  sale : Copy
  history : Option History
  recognizedSaleIncome : Nat
  regularCalendarYearSingleSaleAndTimingConfirmed : Bool
  deriving Repr, ToJson, FromJson

structure Current where
  lastStamp : Nat
  deductible : Nat
  suspenseClose : Option Nat
  added : Int
  afterSuspense : Int
  deriving Repr, ToJson, DecidableEq

def saleYear (p : Publisher) : Except String Current := do
  let s := p.sale
  if !p.regularCalendarYearSingleSaleAndTimingConfirmed || !s.accrualAndEffectiveClassElection ||
     s.contractual > p.recognizedSaleIncome ||
     ![s.returnedOrSatisfactoryEvidence,s.priceAdjustmentAgreed].all (fun d => d.valid && d.stamp > 20251231) ||
     s.shorterCutoff.any (fun d => !d.valid || d.stamp ≤ 20251231 || returnEnd s != d.stamp) ||
     (p.history.isNone != (s.kind == .periodical)) ||
     p.history.any (fun h => h.opening > h.initial ||
         (h.first && (h.initial < h.prevYearWouldExclude || h.initial != h.opening))) then
    throw "Verify the category, contract, dates and suspense account for one calendar-2025 class, no periodical §481 change"
  let excludedNow := excluded s
  let a := p.history.map (movement excludedNow)
  let delta := (a.map Prod.snd).getD 0
  return ⟨returnEnd s,excludedNow,a.map Prod.fst,delta,(p.recognizedSaleIncome:Int)-excludedNow+delta⟩

def booksCase (recording : Bool) (day : Nat) : Publisher :=
  let category := if recording then Series.recording else Series.periodical
  let d := Date.mk 2026 3 day
  ⟨⟨category,true,true,d,d,none,23000,20000⟩,if recording then some ⟨18000,15000,0,false⟩ else none,
    125000,true⟩

theorem categories :
    excluded (booksCase false 15).sale = 20000 ∧
    excluded (booksCase false 16).sale = 0 ∧
    excluded (booksCase true 16).sale = 20000 := by decide +kernel

end TaxLaw.Accounts
