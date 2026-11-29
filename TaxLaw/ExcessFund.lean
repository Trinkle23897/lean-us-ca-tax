import TaxLaw.MarketableFund
import TaxLaw.InterestOnTax
namespace TaxLaw.Markets
open SourceReading Lean
open California (Date)

-- Single homogeneous lot. Prior annual amounts already adjusted under
-- §1291(b)(2),(3). Excess on a profitable sale is the entire gain.
def excessCash (prior : List Nat) (distribution : Nat) :=
  if prior.isEmpty then 0 else
  let denominator := 4*prior.length
  scaled (denominator*distribution-5*prior.sum) 1 denominator
structure PriorAllocation where
  currentOrPrePFICDays : Nat
  priorPFICDays : Nat
  excessDollars : Nat
  priorMaxPercent : Nat
  interestPeriods : List Reciprocal.Span
structure PriorCharge where
  priorDollars : Nat
  ordinaryExcess : Nat
  deferredTax : Nat
  interestCents : Nat
  deriving Repr, DecidableEq, ToJson
def priorCharge (q : PriorAllocation) : PriorCharge :=
  let n := q.currentOrPrePFICDays+q.priorPFICDays
  let allocated := min q.excessDollars (scaled q.excessDollars q.priorPFICDays n)
  let tax := percentDollars allocated q.priorMaxPercent
  ⟨allocated,q.excessDollars-allocated,tax,Reciprocal.interestCents (100*tax) q.interestPeriods⟩
def fundAllocation : Article "US:1291" :=
  ⟨direct (fun q : PriorAllocation => q.currentOrPrePFICDays+q.priorPFICDays > 0 &&
    q.priorMaxPercent ≤ 100) priorCharge⟩
theorem excess_days (q : PriorAllocation) :
    (priorCharge q).priorDollars+(priorCharge q).ordinaryExcess = q.excessDollars := by
  simp only [priorCharge]; omega

-- Resident individual. Unpostponed 2024 and 2025 due dates. Charge
-- daily from just after Apr 15, 2025 through Apr 15, 2026.
def charge2024 : List Reciprocal.Span :=
  [⟨civilDay ⟨2026,3,31⟩-civilDay ⟨2025,4,15⟩,700,false⟩,
   ⟨civilDay ⟨2026,4,15⟩-civilDay ⟨2026,3,31⟩,600,false⟩]
structure DefaultFund where
  person : Personal.Input
  tests : FundHistory
  acquired : Date
  noPassiveFundYearBefore2025 : Bool
  priorFullYearDividend : Nat
  date : Date
  sold : Bool
  positiveSaleGainOrOnlyDividend : Nat
  calendarDirectLotWithoutElectionsAndUnpostponedReturns : Bool
  deriving Repr, ToJson, FromJson
def excessAmount (p : DefaultFund) :=
  let value := p.positiveSaleGainOrOnlyDividend
  if p.sold then value else excessCash
    (if p.acquired.stamp < 20241231 then [p.priorFullYearDividend] else []) value
def earlierDays (p : DefaultFund) :=
  if p.noPassiveFundYearBefore2025 then 0 else civilDay ⟨2024,12,31⟩-civilDay p.acquired
def chargeFacts (p : DefaultFund) : PriorAllocation :=
  let prior := earlierDays p
  ⟨civilDay p.date-civilDay p.acquired-prior,prior,excessAmount p,37,
   if prior == 0 then [] else charge2024⟩
structure ChargeReport where
  excess : Nat
  nonexcessDividend : Nat
  taxAndInterest : PriorCharge
  niitAndMagiAddback : Nat
  ordinaryReturn : Personal.Output
  federalIncludingCharge : Int
  combined : Int
  deriving Repr, ToJson
def defaultTax (p : DefaultFund) : Except String ChargeReport := do
  if !p.calendarDirectLotWithoutElectionsAndUnpostponedReturns || !p.date.valid2025 ||
    !possible p.acquired p.date || p.acquired.stamp == p.date.stamp || p.acquired.stamp < 20231231 ||
    (!p.sold && (p.date.stamp != 20251231 ||
       (p.acquired.stamp < 20241231 && p.acquired.stamp != 20231231))) ||
    p.tests.current.controlled || fundNow p.tests != some true then
    throw "Require one profitable sale or a year-end nonqualified dividend. One or zero prior calendar years. Confirm no §1295 or §1296, splits, FTC, US/CA differences in sale basis, changed holding periods, relief dates, death or collateral."
  let total := p.positiveSaleGainOrOnlyDividend
  let exc := min total (excessAmount p)
  let dividend := total-exc
  let x := p.person
  let old := x.base.household
  let start := {x with base := {x.base with household :=
      {old with ordinaryDividends := old.ordinaryDividends+dividend}}}
  let z := priorCharge (chargeFacts p)
  let u : Entry := {ordinary := z.ordinaryExcess}
  let ca := if p.sold then categorized (laterYear p.acquired p.date) total
            else ({ordinary := exc} : Entry)
  let m ← withBooks start (dual u ca) exc z.priorDollars
  let us := m.federal.line.netTax+z.deferredTax+(z.interestCents+50)/100
  return ⟨exc,dividend,z,z.priorDollars,m,us,us+m.california.netTax⟩

def noElection (first : Bool) : DefaultFund :=
  ⟨pay 160000,ordinaryTest 75 48,⟨2023,12,31⟩,first,0,⟨2025,12,31⟩,true,73100,true⟩
def excessExample (amount : Nat) : DefaultFund :=
  {(noElection false) with
    sold := false,priorFullYearDividend := 10000,
    positiveSaleGainOrOnlyDividend := amount}
theorem first_and_prior :
    excessCash [] 500000 = 0 ∧ excessCash [10000] 12500 = 0 ∧
    earlierDays (noElection false) = 366 ∧ (chargeFacts (noElection false)).currentOrPrePFICDays = 365 ∧
    earlierDays (noElection true) = 0 := by decide +kernel
end TaxLaw.Markets
