import TaxLaw.PostTransitionForeignControl

namespace TaxLaw.CorporateEarningsLaw
open Lean (FromJson ToJson)
open California (Date)
open AccountingYear (Interval lengthDays)
open Overseas (Equity ReceivedByOther)
structure OwnershipYear where
  companyYear : Interval
  singleControlledPeriod : Interval
  actualStockPeriod : Interval
  usShareholderThroughout : Bool
  actual : Markets.Fraction
  includingConstructive : Equity
  onSameStockToOthers : List ReceivedByOther
  subpartF : Nat
  testedIncome : Nat
  domesticInvestmentNetOf959 : Nat
  possible1293Overlap : Nat := 0
  uniformStockAndTaxableIncreasesVerified : Bool
  deriving Repr, ToJson, FromJson
def includesDay (p : Interval) (d : Date) := p.first.stamp ≤ d.stamp && d.stamp ≤ p.last.stamp
def inCompanyYear (y p : Interval) :=
  p.first.valid && p.last.valid && p.first.stamp ≤ p.last.stamp &&
    includesDay y p.first && includesDay y p.last
def shareDatesComplete (s : OwnershipYear) :=
  let year := s.companyYear
  let covered := fun (a : Markets.Fraction) => s.actual.owned*a.total ≤ a.owned*s.actual.total
  s.uniformStockAndTaxableIncreasesVerified && year.first.valid && year.last.valid2025 &&
    year.first.stamp ≤ year.last.stamp && lengthDays year ≤ 366 &&
    inCompanyYear year s.singleControlledPeriod && inCompanyYear year s.actualStockPeriod &&
    s.actual.valid && Overseas.shareOK s.includingConstructive &&
    covered s.includingConstructive.vote && covered s.includingConstructive.value &&
    s.onSameStockToOthers.all (fun d => d.date.valid && includesDay year d.date &&
      d.taxableIncreaseDocumented ≤ d.amount)
def ownsLastCFC (x : OwnershipYear) :=
  x.usShareholderThroughout && Overseas.ownsTenth x.includingConstructive &&
    x.actual.owned > 0 && includesDay x.actualStockPeriod x.singleControlledPeriod.last
def reductionsOnShares (x : OwnershipYear) :=
  let preserve := x.companyYear.last.stamp < 20250628 || x.actualStockPeriod.first.stamp ≤ 20250628
  (x.onSameStockToOthers.map (Overseas.reductionAllowed preserve)).sum
-- Treas. Reg. §1.951-1(b) and Notice 2025-75. The two kinds of
-- income share one reduction pool even in a short taxable year.
def proratedPositive (x : OwnershipYear) (item : Nat) :=
  let total := x.subpartF+x.testedIncome
  let n := x.actual.owned
  let whole := lengthDays x.companyYear
  let divisor := x.actual.total*whole
  let ceiling := total*n*(whole-lengthDays x.actualStockPeriod)
  let reduction := min ceiling (divisor*reductionsOnShares x)
  let amount := total*n*lengthDays x.singleControlledPeriod
  if ownsLastCFC x then DRD.ratio (amount-reduction) (total*divisor) item else 0
structure AssignedInclusions where
  periodDays : Nat
  dividendsBeforeCap : Nat
  subpartF : Nat
  testedIncome : Nat
  investmentInUS : Nat
  remainingQEF : Nat
  deriving Repr, DecidableEq, ToJson
def proRataBefore2026 (x : OwnershipYear) : Option AssignedInclusions := do
  guard (shareDatesComplete x)
  let f := proratedPositive x x.subpartF
  return ⟨lengthDays x.companyYear,reductionsOnShares x,f,proratedPositive x x.testedIncome,
    if ownsLastCFC x then x.domesticInvestmentNetOf959 else 0,x.possible1293Overlap-f⟩
def yearOfInclusionRows (x : OwnershipYear) : List Finding :=
  let r := proRataBefore2026 x
  let n := fun f => optionalAmount (r.map f)
  let ok := r.isSome
  let own := ok && ownsLastCFC x
  [dateIf ok x.singleControlledPeriod.last ++ reviewIf (!ok) "Verify CFC days, share class, dividend facts and periods.",
   n AssignedInclusions.subpartF ++ instructionIf ok "Apply the last-CFC-day rule before the any-day amendment takes effect.",
   n AssignedInclusions.investmentInUS,
   n AssignedInclusions.dividendsBeforeCap ++ n AssignedInclusions.testedIncome,
   fractionFinding own x.actual,
   countIf own (lengthDays x.companyYear),
   countIf own (lengthDays x.actualStockPeriod),
   instructionIf own "Qualified shareholder on the last CFC day.",
   countIf own (lengthDays x.singleControlledPeriod),
   dateIf own x.companyYear.last ++ instructionIf own "Pre-amendment year includes the foreign year's end.",
   instructionIf ok "P.L. 119-21 §70354(c) delays amended pro rata and year closing provisions and limits transition dividends.",
   instructionIf (ok && x.usShareholderThroughout && Overseas.ownsTenth x.includingConstructive) "At least one tenth by vote or value.",
   n AssignedInclusions.remainingQEF]

def shortForeignOwner : OwnershipYear :=
  let closing := christmasClosing 2025 6000
  let last := ((requiredAnnualPeriod closing).map Prod.fst).getD closing.first
  let period : Interval := ⟨closing.first,last⟩
  {companyYear := period,singleControlledPeriod := period,actualStockPeriod := period,usShareholderThroughout := true,
   actual := ⟨60,100⟩,includingConstructive := Overseas.percentOwned 60,onSameStockToOthers := [],
   subpartF := 10000,testedIncome := 20000,domesticInvestmentNetOf959 := 0,uniformStockAndTaxableIncreasesVerified := true}
def acquiredForeignShares (day : Nat) : OwnershipYear :=
  let period : Interval := ⟨⟨2025,1,1⟩,⟨2025,12,31⟩⟩
  {shortForeignOwner with
   companyYear := period,singleControlledPeriod := period,actualStockPeriod := ⟨⟨2025,6,day⟩,period.last⟩,
   onSameStockToOthers := [⟨⟨2025,5,15⟩,20000,5000⟩], subpartF := 20000, testedIncome := 80000}
def assignedPair (x : OwnershipYear) :=
  (proRataBefore2026 x).map (fun v => (v.subpartF,v.testedIncome))
theorem taxable_part_and_first_required_year :
    assignedPair (acquiredForeignShares 28) = some (8000,32000) ∧
    assignedPair (acquiredForeignShares 29) = some (11000,44000) ∧
    assignedPair shortForeignOwner = some (6000,12000) ∧
    assignedPair {shortForeignOwner with actualStockPeriod := ⟨⟨2025,12,1⟩,⟨2025,12,30⟩⟩} = some (0,0) :=
  by refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel
end TaxLaw.CorporateEarningsLaw
