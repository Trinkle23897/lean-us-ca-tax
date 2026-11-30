import TaxLaw.LocalRoadApportionments

namespace TaxLaw.StateProcedureLaw
open Lean CodeConstructionLaw
open California (Date)
structure BudgetConversion where
  budgetStart : Nat
  dataStart : Nat
  retroactive2011Chosen : Bool
  financeOrderForCollectingOrSpendingAgency : Bool
  cashNetBeforeAccrualsAndAdvances : Int
  jointlyDeterminedOutstandingRevolvingAdvance : Nat
  deriving Repr, ToJson, FromJson
def convertInvestmentBudget (p : BudgetConversion) :=
  let process := p.budgetStart ≥ 2013 && (p.dataStart ≥ 2012 || (p.dataStart == 2011 && p.retroactive2011Chosen))
  let ordered := process && p.financeOrderForCollectingOrSpendingAgency
  [regionalRow ordered "Exclude unliquidated encumbrances, payables and accruals from budget and Controller statements." ++
    measured ordered p.cashNetBeforeAccrualsAndAdvances,
   regionalRow process "Governor's Budget includes outstanding revolving cash as fund resources." ++
    measured ordered (p.cashNetBeforeAccrualsAndAdvances + p.jointlyDeterminedOutstandingRevolvingAdvance : Int),
   regionalRow process "2013–14 budget process onward. May apply to 2011–12 data."]
def investmentBudgetRows (src : String) (p : BudgetConversion) : Plan RegionalEffect :=
  ⟨src,convertInvestmentBudget p⟩
def highwaySuccessionRows (src : String) (deferred : Bool) (accounts : Nat × Nat) : Plan RegionalEffect :=
  ⟨src,[regionalRow true "Successor is State Highway Account of State Transportation Fund.",
    dueOn true (if deferred then ⟨2020,1,1⟩ else ⟨2016,6,30⟩) ++
    regionalRow true "Transfer all assets and liabilities." ++ regionalAmount true accounts.1 ++ regionalAmount true accounts.2]⟩
structure LostPrograms where
  capital : Nat
  cities : Nat
  counties : Nat
  publicTransit : Nat
  deriving Repr, ToJson, FromJson
def programTotal (z : LostPrograms) := z.capital+z.cities+z.counties+z.publicTransit
structure MotorRepayment where
  fiscalStart : Nat
  paidBeforeJuly2007 : Nat
  government63048_65Excluded : Nat
  priorCreditablePrincipal : Nat
  otherCreditablePaymentsThisYear : Nat
  accountInterestOnUnreturnedPrincipalPPM : Nat
  requiredProgramsAsOfJanuary2003 : LostPrograms
  actuallyDistributedWithoutRepayment : LostPrograms
  principalOfThoseProgramsStillOwed : Nat
  publicPrincipalAndInterestStillOwed : Nat
  interestDueOnImmediateSpecialDistribution : Nat
  place : RoadShare
  budget : BudgetConversion
  deriving Repr, ToJson, FromJson
def withheldMotorTax (second : Bool) := if second then 125794600000 else 86756800000
def suspendedProgramShares (x : MotorRepayment) : LostPrograms :=
  let a := x.requiredProgramsAsOfJanuary2003
  let b := x.actuallyDistributedWithoutRepayment
  ⟨a.capital-b.capital,a.cities-b.cities,a.counties-b.counties,a.publicTransit-b.publicTransit⟩
-- §1(f)(1) of former Article XIX B applied the floor to the total due.
-- This is a proportional attribution of that floor to one suspended year.
def suspendedAnnualBase (second : Bool) (p : MotorRepayment) :=
  withheldMotorTax second-p.paidBeforeJuly2007-p.government63048_65Excluded
def motorRepaymentDue (second : Bool) (p : MotorRepayment) : Rat :=
  let total := suspendedAnnualBase second p
  let remaining : Rat := (total-p.priorCreditablePrincipal : Nat)
  let annual := if p.fiscalStart == 2015 then remaining else min remaining ((total : Rat)/10)
  max 0 (annual-p.otherCreditablePaymentsThisYear)
def missedShare (share total : Nat) (interest : Rat) := interest*share/total
def motorRepaymentRows (src : String) (second : Bool) (x : MotorRepayment) : Plan RegionalEffect :=
  let dues := suspendedProgramShares x
  let missed := programTotal dues
  let total := withheldMotorTax second
  let available := if second then 92000000000 else 49500000000
  let unit := if second then 11600000000 else 9600000000
  let atStart := if second then 0 else 28900000000
  let data := (programTotal x.actuallyDistributedWithoutRepayment ≤ atStart) &&
    missed + programTotal x.actuallyDistributedWithoutRepayment == programTotal x.requiredProgramsAsOfJanuary2003 &&
    missed > 0 && missed ≤ total
  let annual := data && x.fiscalStart ≥ 2007 && x.fiscalStart ≤ 2015 &&
    x.paidBeforeJuly2007+x.government63048_65Excluded+x.priorCreditablePrincipal ≤ total &&
    x.principalOfThoseProgramsStillOwed ≤ missed
  let due := motorRepaymentDue second x
  let interest := (x.principalOfThoseProgramsStillOwed : Rat)*x.accountInterestOnUnreturnedPrincipalPPM/1000000
  let payments := regionalRow true "Original transfer and suspension. Repay annually through June 30, 2016 with pooled interest." ++
    regionalAmount true atStart ++ regionalAmount true total ++ dueOn annual ⟨x.fiscalStart+1,6,30⟩ ++
    measured annual due ++ measured annual interest ++
    regionalRow (!second) "Credit prior payments except subdivision (d)." ++
    seek (!annual) "Check as-of-2007 and subsequent credits, suspension period and interest base."
  let continuous := regionalRow true "Continuously appropriated irrespective of fiscal year."
  let first := if second then [payments,continuous] else
    [regionalRow true "Deferred Investment Fund part of Investment Fund except accounting.",payments ++ continuous]
  let priority := annual && !second && x.fiscalStart == 2007
  let levels := [dues.capital,dues.cities,dues.counties,dues.publicTransit]
  let ordinary := [regionalRow data "Restore January 2003 law less actuals. Capital, cities, counties, transit and congestion shortfall." ++
    levels.flatMap (regionalAmount data) ++ regionalAmount data (total-missed) ++
    regionalRow priority "Pay outstanding Public Transportation principal and interest first." ++
    measured priority (min (due+interest) (x.publicPrincipalAndInterestStillOwed : Rat)),
    regionalRow annual "Allocate interest in proportion to loss, excluding congestion." ++
      levels.flatMap (fun n => measured annual (missedShare n missed interest))]
  let cents := x.interestDueOnImmediateSpecialDistribution
  let enough := data && 5*unit+cents ≤ available
  let add := fun share => missedShare share missed cents
  let cities := (unit : Rat)+add dues.cities
  let counties := (unit : Rat)+add dues.counties
  let grant := shareOfRoadGrant false x.place counties cities
  let parts := grant.getD ⟨0,0,0⟩
  let special := [
    regionalRow true "Immediate General Fund payment upon 2005–06 enactment. Priority distribution." ++
      regionalAmount true (if second then 72000000000 else available) ++
      regionalRow second "Add §7102 deferred tranche." ++ regionalAmount second 20000000000 ++
      seek (!enough) "Verify suspended share and immediate interest due.",
    measured enough (2*unit+add dues.capital),
    measured enough (cities+counties),
    measured enough cities ++ measured (enough && grant.isSome) parts.city,
    measured enough counties ++ measured (enough && grant.isSome) (parts.vehicle+parts.distance),
    regionalRow enough "Public Transportation under PUC §99312." ++ measured enough (unit+add dues.publicTransit),
    regionalRow enough "Congestion Relief credited to suspension year." ++ regionalAmount enough (available-5*unit-cents) ++
      regionalRow second "Legislature estimated a $315 million residual."]
  let ending := [regionalRow true "Legislature finds continued investment essential for congestion, development, roads and public transportation."] ++
    convertInvestmentBudget x.budget
  ⟨src,first ++ ordinary ++ special ++ (if second then [] else ending)⟩
def convertedBudget : BudgetConversion := ⟨2013,2011,true,true,1400000,350000⟩
def historicalMotorBudget (second : Bool) : MotorRepayment :=
  let n := if second then 11598920000 else 9571360000
  ⟨2007,if second then 89500000000 else 48500000000,0,0,1000000000,40000,
    ⟨2*n,n,n,n⟩,⟨0,0,0,0⟩,0,0,if second then 2500000000 else 1000000000,countyAndCity,convertedBudget⟩
theorem suspended_year_and_final_balance :
    motorRepaymentDue true (historicalMotorBudget true) = 2629460000 ∧
    motorRepaymentDue true {(historicalMotorBudget true) with fiscalStart := 2015} = 35294600000 := by decide +kernel
end TaxLaw.StateProcedureLaw
