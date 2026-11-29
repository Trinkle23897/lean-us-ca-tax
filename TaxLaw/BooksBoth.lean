import TaxLaw.MinimumForeign

namespace TaxLaw.Alt
open Lean

/-- Domestic, ordinary, calendar-year C corporation. Each amount
    produced here has exactly one source. In particular, 'company'
    may not also supply an independently computed AFSI or credit. -/
structure Accounts where
  company : Corp.Corporation2025
  statement : StatementInput
  foreignTax : ForeignCredit
  state : Allocated
  annualTestAndStateBasesConfirmed : Bool
  deriving Repr, ToJson, FromJson

structure AnnualAccount where
  book : Books
  credit : Credited
  earnings : CAEarnings
  company : Corp.Both
  deriving Repr, ToJson

def sameFraction (x : Accounts) :=
  let a := x.state
  let f := x.company.state.activities.sales
  match x.company.state.apportionment with
  | .allHere => a.numerator == a.denominator
  | .allElsewhere => a.numerator == 0
  | .singleSales => f.total > 0 && f.here*a.denominator == f.total*a.numerator

def inputsFree (x : Corp.Corporation2025) :=
  x.us.adjustedFinancialIncome == 0 && x.us.eligibleBookLoss == 0 && x.us.camtFTC == 0 &&
    x.state.amtAdjustmentAfterSourcing == 0 && x.state.aceDifferenceAfterSourcing == 0 &&
    x.state.priorACEIncrease == 0

def computed (x : Accounts) (b : Books) (f : Credited) (y : CAEarnings) : Corp.Corporation2025 :=
  let c := x.company
  let base := portionCA x.state (c.operatingProfit+c.stateAdjustmentBeforeSourcing) c.nonbusinessHere
  {c with us := {c.us with adjustedFinancialIncome := b.beforeLoss,
                           eligibleBookLoss := fsloss x.statement.fsLosses, camtFTC := f.total},
          state := {c.state with amtAdjustmentAfterSourcing := y.before-base,
                                 aceDifferenceAfterSourcing := y.earnings-y.before,
                                 priorACEIncrease := x.state.priorNetCaliforniaIncrease}}

theorem single_loss (x : Accounts) (f : Credited) (y : CAEarnings) :
    let b := income .liability x.statement
    let u := (computed x b f y).us
    Corp.tentative true u.adjustedFinancialIncome u.eligibleBookLoss u.camtFTC =
      (15*b.afterLoss.toNat+50)/100 - f.total := by
  simp [computed,Corp.tentative,income]

def byStatement (x : Accounts) : Except String AnnualAccount := do
  let c := x.company
  if !x.annualTestAndStateBasesConfirmed || !mayUse x.statement ||
      !allocable x.state || !sameFraction x || !inputsFree c ||
      c.state.solicitation.isSome || c.state.activities.daysInYear != 365 then
    throw "Confirm the 2025 statement, group tests, single California ratio and unique origins of AMT adjustments"
  if !x.foreignTax.domestic || x.foreignTax.old.length != 5 ||
      (x.foreignTax.old.take 3).sum != 0 || (!x.statement.electFTC && c.us.regularFTC != 0) then
    throw "Review §901 election, CFC taxes and calendar-year credit carries, 2023 forward"
  let b := income .liability x.statement
  let f := credit59 (x.statement.electFTC && Corp.applicable c.us.group) b.cfcNow x.foreignTax
  let y := adjusted x.state
  let result ← Corp.calculate (computed x b f y)
  return ⟨b,f,y,result⟩

def pages (newEarnings : Int) (previous : Nat) : Accounts :=
  let c := Cases.largeCo
  { company := {c with us := {c.us with adjustedFinancialIncome := 0}},
    statement := ⟨.gaapSEC,1000000000,
      [.federalTax 50000000,.depreciation168 100000000 190000000,
        .payment48Dor6417 60000000,.drilling263 0 50000000],
      [newEarnings,-20000000],30000000,[⟨2020,100000000⟩],true,true⟩,
    foreignTax := ⟨true,0,1000000,[0,0,0,300000,400000]⟩,
    state := ⟨1,1,400000000,0,300000000,0,previous⟩,
    annualTestAndStateBasesConfirmed := true }

theorem cfc_deficit :
    let a := (pages 45000000 5000000)
    let b := income .liability a.statement
    b.afterLoss = 800000000 ∧ b.cfcNow = 0 ∧ b.cfcNext = 5000000 ∧
    (credit59 true b.cfcNow a.foreignTax).next = [0,0,300000,400000,1000000] := by decide +kernel

end TaxLaw.Alt
