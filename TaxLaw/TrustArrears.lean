import TaxLaw.CharitableRemainder
import TaxLaw.InterestOnTax

namespace TaxLaw.TrustIncome
open Lean SourceReading

structure CarryYear where
  currentDNI : Nat
  mandatory : Nat
  discretionary : Nat
  currentAccountingIncome : Nat
  taxesOnDNI : Nat
  foreignNow : Bool
  formerlyForeignNoException : Bool
  preMarch1984AggregationNotDisproved : Bool
  domesticPre21Excluded : Nat

def accumulates (x : CarryYear) :=
  (x.foreignNow || x.formerlyForeignNoException || x.preMarch1984AggregationNotDisproved) &&
    x.mandatory+x.discretionary > x.currentAccountingIncome

def unallocated (x : CarryYear) :=
  x.currentDNI-x.mandatory-x.discretionary-x.taxesOnDNI
def throwback (x : CarryYear) :=
  if accumulates x then x.discretionary-(x.currentDNI-x.mandatory)-
    (if x.foreignNow then 0 else x.domesticPre21Excluded) else 0
def deferred : Article "US:665" :=
  ⟨direct (fun _ => true) (fun x => (unallocated x,throwback x))⟩

structure Prior where
  age : Nat
  remainingUNI : Nat
  usTaxesAttributable : Nat
  foreignTaxesAttributable : Nat
  otherPriorTrustCountAt1000 : Nat
  sameTrustPreviously : Nat

structure Allocated where
  yearAgo : Nat
  amount : Nat
  usTaxes : Nat
  overseasTaxes : Nat

def forYear (cash : Nat) (q : Prior) :=
  let suppress := q.otherPriorTrustCountAt1000 ≥ 2 && q.sameTrustPreviously+cash ≥ 1000
  let ratio := DRD.ratio (if suppress then 0 else cash) q.remainingUNI
  Allocated.mk q.age cash (ratio q.usTaxesAttributable) (ratio q.foreignTaxesAttributable)

/-- Valid, complete records of eligible years, oldest first. -/
def oldest (n : Nat) : List Prior → List Allocated
  | [] => []
  | h::tail => forYear (min n h.remainingUNI) h :: oldest (n-h.remainingUNI) tail
def allocate : Article "US:666" := ⟨direct (fun x : Bool × Nat × List Prior => x.1)
  (fun x => oldest x.2.1 x.2.2)⟩

theorem allocated_in_full (n : Nat) (rows : List Prior) :
    ((oldest n rows).map Allocated.amount).sum = min n (rows.map Prior.remainingUNI).sum := by
  induction rows generalizing n with
  | nil => simp [oldest]
  | cons a tail ih =>
    simp only [oldest,List.map_cons,List.sum_cons,forYear,ih]; omega

def qualifyCount (x : List Allocated) :=
  let all := (x.filter (fun y => y.amount > 0)).length
  let paid := (x.map Allocated.amount).sum
  (x.filter (fun y => y.amount > 0 && 4*y.amount*all ≥ paid)).length

def taxableShare (x : List Allocated) := DRD.ratio 1 (qualifyCount x)
  ((x.map (fun p => p.amount+p.usTaxes+p.overseasTaxes)).sum)

structure Increase where
  baseIncomeFlooredAtZero : Nat
  verifiedAdditionalAfterCredits : Nat

/-- There are five returns. Insert from the right so equal incomes
    keep their input order and the kernel can evaluate the sort. -/
def insertReturn (x : Increase) : List Increase → List Increase
  | [] => [x]
  | y::ys => if x.baseIncomeFlooredAtZero ≤ y.baseIncomeFlooredAtZero
      then x::y::ys else y::insertReturn x ys

def incomeOrder (five : List Increase) := five.foldr insertReturn []
def middle (five : List Increase) := ((incomeOrder five).drop 1).take 3

def added (x : List Allocated) (rows : List Increase) :=
  DRD.ratio 1 3 ((middle rows).map Increase.verifiedAdditionalAfterCredits).sum *
     qualifyCount x - (x.map Allocated.usTaxes).sum

def recompute : Article "US:667" := ⟨direct (fun x : List Allocated × List Increase =>
  qualifyCount x.1 > 0 && x.2.length == 5)
  (fun x => (taxableShare x.1,added x.1 x.2))⟩

def yearsWeighted (eligible : List Prior) :=
  ((eligible.map (fun p => p.remainingUNI*p.age)).sum, (eligible.map Prior.remainingUNI).sum)

def charge (cash tax : Nat) (post95 : List Reciprocal.Span) :=
  min (100*(cash-tax)) (Reciprocal.interestCents (100*tax) post95)

def priorInterest : Article "US:668" := ⟨direct
  (fun x : Nat × Nat × List Reciprocal.Span × List Prior => x.1 ≥ x.2.1)
  (fun x => (yearsWeighted x.2.2.2,charge x.1 x.2.1 x.2.2.1,false))⟩

theorem limited_interest (cash tax : Nat) (rates : List Reciprocal.Span) (h : tax ≤ cash) :
    charge cash tax rates + 100*tax ≤ 100*cash := by unfold charge; omega

def priorYears (n : Nat) := min 5 n

inductive Reason where
  | ordinary | unpaidResidenceTax | contingentUntaxed
  deriving Repr, ToJson, FromJson, DecidableEq

structure Arrears where
  reason : Reason
  taxableReceiptOrConstructiveReceipt : Nat
  currentlyResident : Bool
  residentDuringAccumulation : Bool
  leftAndReturnedEachWithinTwelveMonths : Bool
  rebutsResidence : Bool
  priorYearsAccumulated : Nat
  deriving Repr, ToJson, FromJson

def presumedHere (p : Arrears) :=
  p.residentDuringAccumulation && p.leftAndReturnedEachWithinTwelveMonths && !p.rebutsResidence
def contingent (p : Arrears) :=
  p.reason == .contingentUntaxed && (p.currentlyResident || presumedHere p)
def localAmount (p : Arrears) : Option (Nat × Nat) :=
  if contingent p then some (p.taxableReceiptOrConstructiveReceipt,1+priorYears p.priorYearsAccumulated)
  else if p.reason == .unpaidResidenceTax then some (p.taxableReceiptOrConstructiveReceipt,1)
  else none
def arrears : Article "CA:17745" := ⟨direct (fun _ => true) localAmount⟩
def adoption : Article "CA:17745.1" :=
  ⟨direct (fun _ => true) (fun year : Nat => decide (year ≥ 1963))⟩
def noSecondCharge : Article "CA:17779" :=
  ⟨direct contingent (fun _ => "exclude665to668")⟩

theorem lookback (q : Arrears) (k : contingent q) (n y : Nat)
    (h : localAmount q = some (n,y)) : 1 ≤ y ∧ y ≤ 6 := by
  simp [localAmount,k,priorYears] at h; omega

structure OldTax where
  year : Nat
  after : Nat
  before : Nat
  confirmedReturnWithSurcharges : Bool
  deriving Repr, ToJson, FromJson

structure Delayed where
  fact : Arrears
  wages : Nat
  /-- Each year is refigured on the SAME increment, not current rates.
      None means the old returns are unknown. Missing data is never zero. -/
  earlier : Option (List OldTax)
  qualifiedDomesticFederalExcludedAndCurrentResident : Bool
  deriving Repr, ToJson, FromJson

structure Added where
  yearsNeeded : List Nat
  addEachYear : Nat
  priorDue : Option Nat
  totalWithPriorTax : Option Int
  owner : Personal.Output
  deriving Repr, ToJson

def includePrior (x : Delayed) : Except String Added := do
  if !x.qualifiedDomesticFederalExcludedAndCurrentResident || !x.fact.currentlyResident ||
     !contingent x.fact || x.wages < 60000 then
    throw "Confirm resident contingent interest, year of receipt, §17745(b) and exclusion of federal accumulation"
  let n := priorYears x.fact.priorYearsAccumulated
  let total := x.fact.taxableReceiptOrConstructiveReceipt
  if total % (n+1) != 0 then throw "Review rounding of ratable amount"
  let annual := total/(n+1)
  let years := (List.range n).map (fun i => 2024-i)
  let r ← Personal.calculate (Payout.ordinaryOwner x.wages true 0 annual)
  if let some rows := x.earlier then
    if rows.map OldTax.year != years || !rows.all (fun a => a.confirmedReturnWithSurcharges && a.before ≤ a.after)
      then throw "Need each prior return recomputed in the right year and reverse chronological order"
    let addition := (rows.map (fun a => a.after-a.before)).sum
    return ⟨years,annual,some addition,some (r.netTax+addition),r⟩
  if n == 0 then return ⟨[],annual,some 0,some r.netTax,r⟩
  return ⟨years,annual,none,none,r⟩

def accumulate (prior : Nat) : Delayed :=
  ⟨⟨.contingentUntaxed,120000,true,true,false,false,prior⟩,120000,none,true⟩

end TaxLaw.TrustIncome
