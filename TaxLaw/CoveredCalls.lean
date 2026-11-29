import TaxLaw.Takings

namespace TaxLaw.Disposition
open Lean

/-! §1092(c)(4), (f). 2025 conventional exchange-traded calls,
    after confirming the available unadjusted strikes and rejecting
    longer or otherwise specially regulated terms. -/
structure Call where
  unitsOwnedOrAcquiredAtGrant : Bool
  approvedMarket : Bool
  expirationDays : Nat
  verifiedUnadjustedTermAtMostTwelveMonths : Bool
  ordinaryOrDealerBusiness : Bool
  strikeCents : Nat
  lastCloseCents : Nat
  openingCents : Nat
  availableStrikesCents : List Nat
  onlyOptionAndStockNoLargerStraddle : Bool
  lossClosedThisYearGainLater : Bool
  otherHeldAfterwardsDays246 : Nat
  stockWouldBeLongWhenOptionLossRealized : Bool
  deriving FromJson, ToJson, Repr

def underlying (c : Call) :=
  if 10*c.openingCents > 11*c.lastCloseCents then c.openingCents else c.lastCloseCents

def nextStrike (c : Call) (maxExclusive : Nat) :=
  (c.availableStrikesCents.filter (· < maxExclusive)).foldl max 0

-- Hundredths of a cent to represent the 85% floor exactly.
def benchmark (c : Call) : Option Nat :=
  let spot := underlying c
  let last := nextStrike c spot
  let raw := if c.expirationDays > 90 && c.strikeCents > 5000 then nextStrike c last else last
  if raw == 0 || !c.verifiedUnadjustedTermAtMostTwelveMonths || c.expirationDays > 366 ||
      !c.availableStrikesCents.contains c.strikeCents || c.lastCloseCents == 0 then none
  else some (max (raw*100) (max (if spot ≤ 2500 then spot*85 else 0)
    (if spot ≤ 15000 then (spot-1000)*100 else 0)))

def callTests (c : Call) (cut : Nat) :=
  c.unitsOwnedOrAcquiredAtGrant && c.approvedMarket && c.expirationDays > 30 &&
    c.strikeCents*100 ≥ cut && !c.ordinaryOrDealerBusiness

structure CallResult where
  priceCents : Nat
  benchmarkHundredthsOfCent : Nat
  qualified : Bool
  suspendStockPeriod : Bool
  longOptionLoss : Bool
  outside263g : Bool
  outside1092a : Bool
  deriving DecidableEq, ToJson, Repr

def callEffects (c : Call) (cut : Nat) : CallResult :=
  let ok := callTests c cut
  let exclude := ok && c.onlyOptionAndStockNoLargerStraddle
  let suspended := ok && c.strikeCents < underlying c
  ⟨underlying c,cut,ok,suspended,suspended && c.stockWouldBeLongWhenOptionLossRealized,
    exclude,exclude && !(c.lossClosedThisYearGainLater && c.otherHeldAfterwardsDays246 < 30)⟩

theorem year_end_carveout (c : Call) (l : Nat) (splitYear : c.lossClosedThisYearGainLater = true)
    (exempt : (callEffects c l).outside263g = true) :
    (callEffects c l).outside1092a = true ↔ 30 ≤ c.otherHeldAfterwardsDays246 := by
  simp [callEffects,splitYear] at *; grind

def optionTerms (c : Call) := (benchmark c).map (callEffects c)
def priceCheck (c : Call) : Except String CallResult :=
  match optionTerms c with
  | none => .error "Review covered call term, strikes, closing price, regulatory adjustments and benchmark"
  | some r => .ok r

-- IRS Pub. 550, p. 'Qualified covered call options and optioned stock'.
-- September 19 and unchanged opening supplied, as well as extra
-- synthetic facts on stock character and holding across years.
def callExample (i : Nat) : Call :=
  ⟨true,true,133,true,false,if i == 0 then 12000 else 12500,13025,13025,
    [11000,11500,12000,12500,13000,13500],true,true,if i == 1 then 29 else 30,true⟩

theorem publication550 : benchmark (callExample 0) = some 1250000 ∧
    (optionTerms (callExample 0)).map (·.qualified) = some false := by decide +kernel

end TaxLaw.Disposition
