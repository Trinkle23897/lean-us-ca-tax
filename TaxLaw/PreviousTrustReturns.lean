import TaxLaw.RemainderOverTime
import TaxLaw.TrustArrears
import TaxLaw.CollegeBasis

namespace TaxLaw.IncomeDeductionsLaw
open Lean CodeConstructionLaw

open TrustIncome
deriving instance Repr, ToJson, FromJson for CarryYear, Prior, Increase, Reciprocal.Span

structure PriorAccumulation where
  now : CarryYear
  -- Relevant years only, oldest first. The §668 pool is reduced
  -- proportionally for earlier distributions and omits non-US years.
  history : List Prior
  interestPool : List Prior
  yearsFor667 : List Increase
  earliestAgeIfNoRecords : Option Nat := none
  previouslySimple : Bool := false
  exempt103IncomeInAmountsDeemedPaid : Nat := 0
  regularTaxExcludingDistribution : Nat
  taxOnPredeathOrGSTPortion : Nat := 0
  subjectToEstateOrGST : Nat := 0
  predeathPortion : Nat := 0
  foreignTaxDeductionChosen : Bool := false
  nonresidentAlienOrForeignCorporation : Bool := false
  verifiedPeriodThrough1995InHalfYearsSince1977 : Nat := 0
  completeDailyPeriodsSince1995 : Option (List Reciprocal.Span) := none
  deriving Repr, ToJson, FromJson

namespace PriorAccumulation
def descending : List Prior → Bool
  | [] => true
  | [x] => x.age>0
  | a::b::xs => a.age>b.age && descending (b::xs)
def allocation (x : PriorAccumulation) :=
  let amount := throwback x.now
  match x.earliestAgeIfNoRecords with
  | none => oldest amount x.history
  | some age => [Allocated.mk age amount 0 0]
def gross (x : PriorAccumulation) :=
  ((x.allocation.map (fun p => p.amount+p.usTaxes+p.overseasTaxes)).sum-x.exempt103IncomeInAmountsDeemedPaid)
def n (x : PriorAccumulation) := qualifyCount x.allocation
def normalPartial (x : PriorAccumulation) :=
  if !(descending x.history) || x.earliestAgeIfNoRecords==some 0 then none
  else if x.n==0 then some 0
  else if x.yearsFor667.length != 5 then none else some (added x.allocation x.yearsFor667)
def partialTax (x : PriorAccumulation) : Option Nat := do
  let tax ← x.normalPartial
  if x.taxOnPredeathOrGSTPortion==0 then return tax
  let uni := throwback x.now
  guard (x.subjectToEstateOrGST>0 && uni>0 && x.predeathPortion≤uni)
  return tax - Savings.rounded (tax*x.predeathPortion*x.taxOnPredeathOrGSTPortion) (uni*x.subjectToEstateOrGST)

def weight (x : PriorAccumulation) := yearsWeighted x.interestPool
def halves (x : PriorAccumulation) := Savings.rounded (2*x.weight.1) x.weight.2
def interest (x : PriorAccumulation) : Option Nat := do
  if !x.now.foreignNow then return 0
  let t ← x.partialTax
  if t==0 then return 0
  let cash := (x.allocation.map Allocated.amount).sum
  let past := x.verifiedPeriodThrough1995InHalfYearsSince1977
  guard (x.weight.2>0 && t≤cash && past≤min 38 x.halves)
  let periods ← x.completeDailyPeriodsSince1995
  guard (x.halves==past || !periods.isEmpty)
  let simple := 3*t*past
  return min (100*(cash-t)) (simple+Reciprocal.interestCents (100*t+simple) periods)
def totalCents (x : PriorAccumulation) : Option Nat := do
  let t ← x.partialTax
  let i ← x.interest
  return 100*(x.regularTaxExcludingDistribution+t)+i

def tests665 (x : PriorAccumulation) : List EstimateLine :=
  let s := x.now
  let abroad := s.foreignNow || s.formerlyForeignNoException
  let eligible := !abroad && !s.preMarch1984AggregationNotDisproved
  let t := metTest
  [baseLine true (unallocated s),baseLine true (s.discretionary+s.mandatory),baseLine true s.taxesOnDNI,
   baseLine true (throwback s),baseLine true s.discretionary,baseLine true (s.currentDNI-s.mandatory),
   baseLine (!s.foreignNow) s.domesticPre21Excluded,t eligible,baseLine eligible 0,t eligible,
   t abroad,t s.preMarch1984AggregationNotDisproved,t (!eligible),baseLine true s.taxesOnDNI,
   baseLine s.foreignNow (x.history.map Prior.foreignTaxesAttributable).sum,
   numbers true x.history.length,t s.foreignNow,t x.previouslySimple]
def tests666 (x : PriorAccumulation) :=
  let a := x.allocation
  let tax := fun (full : Bool) =>
    let allocatedItems := a.filter (fun y => x.history.any (fun h => h.age==y.yearAgo &&
      (h.remainingUNI==y.amount)==full && y.amount>0))
    baseLine (!allocatedItems.isEmpty) (allocatedItems.map fun y => y.usTaxes+y.overseasTaxes).sum
  [baseLine (descending x.history) (a.map Allocated.amount).sum,tax true,tax false,
   numbers x.earliestAgeIfNoRecords.isSome (x.earliestAgeIfNoRecords.getD 0),
   taxLine (x.n>0) "No prior-year refund or credit due to deemed distributions."]

def tests667 (x : PriorAccumulation) : List EstimateLine :=
  let active := x.n>0
  let valid := x.normalPartial.isSome
  let cross := x.now.foreignNow
  let three := middle x.yearsFor667
  let average := (three.map Increase.verifiedAdditionalAfterCredits).sum
  let t := metTest
  let death := x.subjectToEstateOrGST>0
  let stock := (x.allocation.map Allocated.overseasTaxes).sum
  [baseLine active x.gross ++ installmentLine x.totalCents.isSome (x.totalCents.getD 0),
   baseLine active x.regularTaxExcludingDistribution,knownDollars x.partialTax,
   installmentLine (cross && x.interest.isSome) (x.interest.getD 0),knownDollars x.normalPartial,
   numbers active x.n,numbers (active && valid) three.length,fractionAtRow active (x.gross,x.n),
   fractionLine (active && valid) average 3,knownDollars x.normalPartial,
   t (x.yearsFor667.any (fun r => r.baseIncomeFlooredAtZero==0)),
   numbers active x.n,t valid,t (x.history.any (fun s => s.otherPriorTrustCountAt1000>0)),
   knownDollars (if death then x.partialTax else none),
   baseLine death x.taxOnPredeathOrGSTPortion,baseLine death x.subjectToEstateOrGST,knownDollars x.normalPartial,
   rateAtRow death x.predeathPortion (throwback x.now),
   t (x.history.any (fun r => r.otherPriorTrustCountAt1000≥2)),baseLine active 1000,
   baseLine (cross && !x.foreignTaxDeductionChosen) stock,t (cross && x.foreignTaxDeductionChosen),
   taxLine cross "Apply foreign tax credit limits separately to recomputed increases.",
   taxLine cross "Preserve character for foreign credit adjustment.",
   numbers (active && valid) three.length,t x.nonresidentAlienOrForeignCorporation]

def tests668 (x : PriorAccumulation) : List EstimateLine :=
  let f := x.now.foreignNow && x.n>0
  let w := x.weight
  let early := f && x.verifiedPeriodThrough1995InHalfYearsSince1977>0
  let t := metTest
  let i := installmentLine (f && x.interest.isSome) (x.interest.getD 0)
  [t f,i ++ missingEstimate (f && x.interest.isNone) "Supply complete interest periods and prior-year computations.",
   numbers f (6*x.halves),t f,rateAtRow f w.1 w.2,numbers f w.1,baseLine f w.2,
   numbers f (6*x.halves),numbers f w.1,baseLine f w.2,numbers f x.interestPool.length,
   t (f && w.2>0),taxLine f "Use proportional prior reductions for interest weights.",
   t early,rateAtRow early 6 100,t early,i,taxLine f "Interest is not deductible."]
end PriorAccumulation

def priorDistributions : PriorAccumulation :=
  let past : List Prior := [⟨4,2400,100,0,0,0⟩,⟨1,3600,120,0,0,0⟩]
  { now:=⟨1000,0,5000,1000,0,true,false,false,0⟩,history:=past,interestPool:=past,
    yearsFor667:=[⟨71000,500⟩,⟨61000,400⟩,⟨51000,300⟩,⟨21000,240⟩,⟨91000,550⟩],
    regularTaxExcludingDistribution:=10000 }

theorem oldest_first_distinct_from_interest_weight :
    (priorDistributions.allocation.map Allocated.amount)=[2400,1600] ∧
    priorDistributions.halves=4 ∧ priorDistributions.partialTax=some 647 ∧
    priorDistributions.totalCents=none := by decide +kernel

end TaxLaw.IncomeDeductionsLaw
