import TaxLaw.AdjustedFranchiseRates
import TaxLaw.ExciseInterest

namespace TaxLaw.StateProcedureLaw
open Lean CodeConstructionLaw
open California (Date)

-- §6591.5 fixes a rate and the simple-interest method. Other sections
-- identify the principal and the first and last chargeable days.
structure Auction where
  day : Date
  firstInMonth : Bool
  bondEquivalent13WeekBP : Nat
  deriving Repr, ToJson, FromJson
structure Observations where
  federalShortTermBP : List (Nat × Nat × Nat)
  auctions : List Auction
  deriving Repr, ToJson, FromJson
def ordinaryObservations : Observations := ⟨[],[]⟩
def specialAuction (d : Date) := 19910701 ≤ d.stamp && d.stamp ≤ 19920630
def suitableAuction (d : Date) (a : Auction) :=
  a.day.valid && if specialAuction d then a.day.stamp == 19910701
                 else a.firstInMonth && determinationMonth d == (a.day.year,a.day.month)
def agreedValues (published : Option Nat) (computed : List Nat) : Option Nat := do
  let result ← published <|> computed.head?
  guard (computed.all (· == result))
  return result
def modifiedAnnualRate (debit : Bool) (obs : Observations) (d : Date) : Option Nat := do
  guard d.valid
  if debit then
    let published := (personalRateBP d).map Insurers.underpaymentBP
    let computed := obs.federalShortTermBP.filterMap fun (y,m,bp) =>
      (observedBase d false (.federalShortTerm y m bp)).map Insurers.underpaymentBP
    agreedValues published computed
  else
    let published := if d.year == 2025 then some (ElectronicExcise.yearBP false d.month) else none
    let credited := obs.auctions.filter (suitableAuction d)
    agreedValues published (credited.map fun a => Insurers.refundBP a.bondEquivalent13WeekBP)
def monthNumber (d : Date) := d.year*12 + d.month - 1
def includedPeriods (daily : Bool) (first last : Date) : List Date :=
  if last.stamp < first.stamp then []
  else if daily then
    (List.range (civilDay last - civilDay first + 1)).map (fun n => California.Statute.plusDays n first)
  else
    (List.range (monthNumber last - monthNumber first + 1)).map (Procedure.months first)
def chargeRates (debit daily : Bool) (obs : Observations) (first last : Date) : Option (List Nat) := do
  guard (first.valid && last.valid && first.stamp ≤ last.stamp)
  (includedPeriods daily first last).mapM (modifiedAnnualRate debit obs)
def chargeInterest (principal : Nat) (debit daily : Bool) (obs : Observations) (first last : Date) :=
  (chargeRates debit daily obs first last).map (Insurers.simpleCents principal daily)
-- For non-month-end liabilities, verify the interest period separately.
def monthlyAfterDue (amount : Nat) (obs : Observations) (due paid : Date) : Option Nat := do
  guard (due.valid && paid.valid)
  if paid.stamp ≤ due.stamp || amount == 0 then return 0
  guard (ElectronicExcise.monthEnd due == due)
  chargeInterest amount true false obs (California.Statute.plusDays 1 due) paid

structure ModifiedPeriod where
  taxpayerOwes : Bool
  statuteReferencesMethod : Bool
  observations : Observations
  rateDay : Date
  principalCents : Nat
  firstIncluded : Date
  lastIncluded : Date
  deriving Repr, ToJson, FromJson
def modifiedRateRows (src : String) (p : ModifiedPeriod) : Plan Effect :=
  let debit := p.taxpayerOwes
  let day := p.rateDay
  let july := day.month ≥ 7
  let rate := modifiedAnnualRate debit p.observations day
  let simple := chargeInterest p.principalCents debit false p.observations p.firstIncluded p.lastIncluded
  let special := specialAuction day
  let annual (b : Bool) text := [clause b False (Effect.instruction text),
    clause (b && rate.isSome) False (.rate (rate.getD 0) 1),
    clause (b && rate.isNone) False (.review "Verify the federal rate or Treasury auction, period and published value.")]
  ⟨src,[
    annual debit "Add three percentage points to the adjusted underpayment rate.",
    annual (!debit) "Use the adjusted refund rate.",
    [clause rate.isSome False (.rate (rate.getD 0) 12)],
    directRow debit "Use the §6621 underpayment rate with semiannual determinations.",
    directRow (debit && july) "Use January's rate from July through December.",
    directRow (debit && !july) "Use July's rate from the following January through June.",
    directRow (!debit && !special) "Round the bond-equivalent 13-week Treasury rate to whole percent, with ties up.",
    directRow (!debit && !special && july) "Use the first January auction from July through December.",
    directRow (!debit && !special && !july) "Use the first July auction from the following January through June.",
    directRow (!debit && special) "For July 1991 through June 1992 round the July 1, 1991 auction rate with ties up.",
    [clause p.statuteReferencesMethod False (.instruction "Use simple interest, including for amounts determined by reference to interest."),
     clause (p.statuteReferencesMethod && simple.isSome) False (.cents (simple.getD 0)),
     clause (p.statuteReferencesMethod && simple.isNone) False (.review "Verify every chargeable month and missing observations.")]]⟩
def modifiedExample : ModifiedPeriod :=
  ⟨true,true,ordinaryObservations,⟨2025,7,1⟩,120000,⟨2025,6,30⟩,⟨2025,7,1⟩⟩
theorem special_year_and_uncapped_refund :
    let obs : Observations := ⟨[],[⟨⟨1991,7,1⟩,true,750⟩,⟨⟨1992,1,2⟩,true,510⟩]⟩
    modifiedAnnualRate false obs ⟨1991,7,1⟩ = some 800 ∧
    modifiedAnnualRate false obs ⟨1992,6,30⟩ = some 800 ∧
    modifiedAnnualRate false obs ⟨1992,7,1⟩ = some 500 := by decide +kernel
theorem simple_across_rate_change :
    monthlyAfterDue 120000 ordinaryObservations ⟨2025,5,31⟩ ⟨2025,7,1⟩ = some 2100 ∧
    modifiedAnnualRate true ⟨[(2025,1,120)],[]⟩ ⟨2025,8,1⟩ = none :=
  by decide +kernel
end TaxLaw.StateProcedureLaw
