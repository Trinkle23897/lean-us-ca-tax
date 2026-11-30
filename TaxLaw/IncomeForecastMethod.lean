import TaxLaw.ExemptionComponents
import TaxLaw.LeasesAndBeneficiaries

namespace TaxLaw.IncomeDeductionsLaw
open Lean CodeConstructionLaw

inductive ForecastAsset167 where
  | film | audio | copyright | book | patent | regulation | other
  deriving Repr, DecidableEq, ToJson, FromJson

structure IncomeForecast where
  kind : ForecastAsset167
  placedYear : Nat
  year : Nat
  costBasis : Nat
  basisAtStart461h : Nat
  forecastToEndOfThisYear : Nat
  earnedBefore : Nat
  earnedNow : Nat
  futureThroughYearTen : Nat
  property197c : Bool := false
  dispositionIncome : Nat := 0
  netPriorTaxChange : Int := 0
  dailyCompoundedInterestCents : Int := 0
  separateCostIncreasesUnforecastRevenue : Bool := false
  addedCost : Nat := 0
  discountedCostIfRequired : Nat := 0
  chooseNotToDiscount : Bool := false
  firstTelevisionEpisodeYear : Option Nat := none
  arrangementYear : Option Nat := none
  syndicationNow : Nat := 0
  incidentalFilmSalesToUnrelatedUltimateUsers : Nat := 0
  reservedUnpaidParticipationsThroughYearTen : Nat := 0
  variableIncomePaymentsThisYear : Nat := 0
  expenseAsPaid : Bool := false
  deriving Repr, ToJson, FromJson

def earliestTVYear (x : IncomeForecast) :=
  x.firstTelevisionEpisodeYear.map fun y => min (y+4) (x.arrangementYear.getD (y+4))

def currentFilmIncome (x : IncomeForecast) :=
  x.earnedNow + (if x.kind== .film then x.incidentalFilmSalesToUnrelatedUltimateUsers else 0) +
    if (earliestTVYear x).all (·≤x.year) then x.syndicationNow else 0

def forecastApplies (x : IncomeForecast) :=
  x.kind != .other && !x.property197c && x.year≥x.placedYear && x.year≤x.placedYear+10

def compareLookback (x : IncomeForecast) :=
  let actual := x.earnedBefore+currentFilmIncome x+x.dispositionIncome
  let estimate := x.forecastToEndOfThisYear
  (x.year==x.placedYear+3 || x.year==x.placedYear+10) &&
    (10*actual < 9*estimate || 10*actual>11*estimate)

def separateAsset167 (x : IncomeForecast) :=
  x.year>x.placedYear+10 || (x.year>x.placedYear && x.separateCostIncreasesUnforecastRevenue)

def basisForForecast (x : IncomeForecast) :=
  x.basisAtStart461h + (if separateAsset167 x then 0 else x.addedCost) +
    if x.placedYear==x.year && !x.expenseAsPaid then x.reservedUnpaidParticipationsThroughYearTen else 0

-- Revised remaining-income estimate. The ledger supplies beginning
-- unamortized basis after all recoveries taken in earlier years.
def forecastRecovery (x : IncomeForecast) : Option (Nat × Nat) :=
  let n := currentFilmIncome x
  if !forecastApplies x then none
  else if x.year==x.placedYear+10 then some (x.basisAtStart461h,1)
  else if n+x.futureThroughYearTen==0 then none
  else some (basisForForecast x*n,n+x.futureThroughYearTen)

def forecast167 (p : IncomeForecast) : List EstimateLine :=
  let ok := forecastApplies p
  let v := forecastRecovery p
  let pay := fractionAtRow v.isSome (v.getD (0,1))
  let realized := p.earnedBefore+currentFilmIncome p+p.dispositionIncome
  let look := ok && compareLookback p && p.costBasis>100000
  let cost := baseLine ok
  let deemed := baseLine look
  let kind := fun k => metTest (ok && p.kind==k)
  let later := separateAsset167 p
  let tv := earliestTVYear p
  let first := ok && !p.expenseAsPaid
  [pay,numbers ok (p.placedYear+10),cost (basisForForecast p),
   baseLine (ok && p.year==p.placedYear+10) p.basisAtStart461h,
   taxLine look "Settle look-back interest.",metTest look,deemed (realized+p.futureThroughYearTen),
   deemed realized,deemed p.futureThroughYearTen,signedLine look p.netPriorTaxChange,
   installmentLine look p.dailyCompoundedInterestCents.natAbs ++
     taxLine look (if p.dailyCompoundedInterestCents<0 then "Receive interest." else "Pay interest."),
   deemed (if p.chooseNotToDiscount then p.addedCost else p.discountedCostIfRequired),
   taxLine (ok && p.costBasis≤100000) "No look-back interest.",metTest (ok && compareLookback p),
   baseLine later p.addedCost,metTest (p.year>p.placedYear+10),metTest (ok && later),
   numbers tv.isSome (tv.getD 0),numbers tv.isSome (4+p.firstTelevisionEpisodeYear.getD 0),
   numbers (tv.isSome && p.arrangementYear.isSome) (p.arrangementYear.getD 0),
   baseLine (p.kind== .film) p.incidentalFilmSalesToUnrelatedUltimateUsers,
   taxLine (look && p.dailyCompoundedInterestCents>0) "Tax under subtitle F except §§6654–55.",
   cost (currentFilmIncome p),deemed p.dispositionIncome,taxLine look "See §460(b)(4).",
   metTest ok,kind .film ++ kind .audio,kind .copyright,kind .book,kind .patent,kind .regulation,
   taxLine p.property197c "Use §197 instead.",
   baseLine (first && p.year==p.placedYear) p.reservedUnpaidParticipationsThroughYearTen,
   cost p.variableIncomePaymentsThisYear,taxLine first "Test estimates annually.",
   baseLine (ok && p.expenseAsPaid) p.variableIncomePaymentsThisYear,
   taxLine ok "Participations exception to timing and capitalization.",taxLine ok "Apply regulations."]

def film167 (n : Nat) : IncomeForecast :=
  {kind:=.film,placedYear:=2022,year:=2025,costBasis:=140000,basisAtStart461h:=99000,
   forecastToEndOfThisYear:=100000,earnedBefore:=50000,earnedNow:=n,futureThroughYearTen:=90000}

theorem ten_percent_is_inside :
    compareLookback (film167 60000)=false ∧ compareLookback (film167 60001)=true ∧
    compareLookback (film167 40000)=false ∧ compareLookback (film167 39999)=true := by decide

end TaxLaw.IncomeDeductionsLaw
