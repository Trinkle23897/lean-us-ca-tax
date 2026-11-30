import TaxLaw.CurrentAndAccumulatedProfits

namespace TaxLaw.CorporateEarningsLaw
open Lean
open California (Date)

-- Supply adjusted bases using E&P adjustments. Recognition limits
-- apply to the E&P gain or loss, independently of the tax-basis
-- gain or loss (Reg. §1.312-7(b)).
structure SaleForProfits where
  proceeds : Nat := 0
  adjustedWithout1913 : Nat := 0
  adjustedForGain : Nat := 0
  recognizedGainLimit : Option Nat := none
  recognizedLossLimit : Option Nat := none
  disallowedWash1091 : Nat := 0
  deriving Repr, FromJson, ToJson
def recognizedOnBasis (s : SaleForProfits) (basis : Nat) : Int :=
  let gain := s.proceeds-basis
  let loss := basis-s.proceeds-s.disallowedWash1091
  (min gain (s.recognizedGainLimit.getD gain) : Nat) -
    (min loss (s.recognizedLossLimit.getD loss) : Int)
def change1913 (s : SaleForProfits) : Int × Nat :=
  let after := recognizedOnBasis s s.adjustedForGain
  if after < 0 then
    let diff := s.adjustedForGain-s.adjustedWithout1913
    (min 0 (after+diff),(after+diff).toNat)
  else (after, (recognizedOnBasis s s.adjustedWithout1913-after).toNat)
theorem historical_loss_reallocation (s : SaleForProfits)
    (loss : recognizedOnBasis s s.adjustedForGain < 0) :
    (change1913 s).1+(change1913 s).2 =
      recognizedOnBasis s s.adjustedForGain + (s.adjustedForGain-s.adjustedWithout1913 : Nat) := by
  simp only [change1913,loss,↓reduceIte]
  omega

structure ExpensedAsset where
  -- Independently allowable amount in this jurisdiction.
  amount : Nat
  yearsAfterDeduction : Nat
  section179D : Bool
  placedOrFinalRetrofitCertificationThisYear : Bool
  deriving Repr, FromJson, ToJson
def ratable (total units elapsed covered : Nat) :=
  DRD.ratio (min units (elapsed+covered)) units total -
    DRD.ratio (min units elapsed) units total
def ratable179 (x : ExpensedAsset) := ratable x.amount 5 x.yearsAfterDeduction 1
def except179D (state reit : Bool) (x : ExpensedAsset) := !state && reit && x.section179D
def expensedYear (state reit : Bool) (x : ExpensedAsset) :=
  if except179D state reit x then
    if x.placedOrFinalRetrofitCertificationThisYear then x.amount else 0
  else ratable179 x
theorem no_reit_exception_in_state (r : Bool) (x : ExpensedAsset) :
    expensedYear true r x = ratable179 x := by simp [expensedYear,except179D]

inductive RecoveryKind where
  | straight | unitOrReasonableNotYears | tangible168
  deriving Repr, FromJson, ToJson, DecidableEq
structure DepreciatingAsset where
  kind : RecoveryKind
  straightLineWithout50c : Nat
  adsWithout50c : Nat
  actualWithout50c : Nat
  deriving Repr, FromJson, ToJson
def appropriateRecovery (smallForeign : Bool) (x : DepreciatingAsset) :=
  match x.kind with
  | .tangible168 => x.adsWithout50c
  | .unitOrReasonableNotYears => x.actualWithout50c
  | .straight => if smallForeign then x.actualWithout50c else x.straightLineWithout50c

-- Use calendar month indices (12*year + month-1). The end bound is
-- exclusive. Each balance is capitalized just once, in its origin year.
structure DrillingOrMine where
  mining616or617 : Bool
  unproductiveWell : Bool
  expenditure : Nat
  incurred : Nat
  productionFrom : Option Nat
  deriving Repr, FromJson, ToJson
def periodStarts (x : DrillingOrMine) :=
  if x.mining616or617 then x.productionFrom.map (max x.incurred) else some x.incurred
def capitalizedWell (x : DrillingOrMine) := x.mining616or617 || !x.unproductiveWell
def currentExpense (first last : Nat) (x : DrillingOrMine) :=
  if first ≤ x.incurred && x.incurred < last then x.expenditure else 0
def mineExpense (first last : Nat) (x : DrillingOrMine) :=
  if !capitalizedWell x then currentExpense first last x
  else match periodStarts x with
    | none => 0
    | some start => ratable x.expenditure (if x.mining616or617 then 120 else 60)
        (first-start) (last-max start first)
theorem production_defers_recovery (x : DrillingOrMine) (a b : Nat)
    (mine : x.mining616or617) (pending : x.productionFrom = none) :
    mineExpense a b x = 0 := by simp [mineExpense,capitalizedWell,periodStarts,mine,pending]

structure Lifo where
  retailValue : Option Nat := none
  cost : Nat := 0
  market : Nat := 0
  lifo472 : Nat := 0
  priorReserve : Nat := 0
  baselineReserve : Nat := 0
  permittedDecreaseBelowBaseline : Nat := 0
  deriving Repr, FromJson, ToJson
def fifoInventory (x : Lifo) := x.retailValue.getD (min x.cost x.market)
def reserve (x : Lifo) := fifoInventory x - x.lifo472
def reserveMovement (x : Lifo) : Int :=
  let decline := x.priorReserve-reserve x
  let permitted := x.priorReserve-x.baselineReserve+x.permittedDecreaseBelowBaseline
  (reserve x - x.priorReserve : Nat) - (min decline permitted : Int)
theorem baseline_reserve_floor (i : Lifo) (natural : i.priorReserve = i.baselineReserve)
    (restricted : i.permittedDecreaseBelowBaseline = 0) : reserveMovement i ≥ 0 := by
  simp [reserveMovement,natural,restricted]
  omega

structure EarningsYear where
  opens : Date
  monthCount : Nat
  foreignIssuer : Bool := false
  grossEverywhere : Nat
  grossUSA : Nat
  reit : Bool := false
  beforeTheseEntries : Int
  sale : SaleForProfits := {}
  receivedNondividend : Nat := 0
  receivedBasisReturn : Nat := 0
  receivedStockWithBasisAllocationOr307b : Nat := 0
  depreciation : List DepreciatingAsset := []
  expenses179 : List ExpensedAsset := []
  debtCancellation : Nat := 0
  dischargeApplied1017 : Nat := 0
  interestDenied163f : Nat := 0
  foreignNotCFCAtIssueWithoutAvoidance : Bool := false
  -- Amounts already confined to the construction period and otherwise
  -- deductible. Capital charges and §§173/248 are omitted from expenses.
  constructionInterest : Nat := 0
  constructionTax : Nat := 0
  constructionOther : Nat := 0
  mines : List DrillingOrMine := []
  lifo : Lifo := {}
  installmentProfitFull : Int := 0
  contractProfitPercentageMethod : Int := 0
  deriving Repr, FromJson, ToJson
def minorUSSource (y : EarningsYear) := y.foreignIssuer && 5*y.grossUSA < y.grossEverywhere
def firstMonth (y : EarningsYear) := 12*y.opens.year + y.opens.month-1
def afterLast (y : EarningsYear) := firstMonth y + y.monthCount
def recovered179 (y : EarningsYear) (state : Bool) :=
  (y.expenses179.map (expensedYear state y.reit)).sum
def recoveredAsset (y : EarningsYear) := (y.depreciation.map (appropriateRecovery (minorUSSource y))).sum
def allowedDebtInterest (y : EarningsYear) :=
  if y.foreignNotCFCAtIssueWithoutAvoidance then y.interestDenied163f else 0
def carryingCharges (y : EarningsYear) := y.constructionInterest+y.constructionTax+y.constructionOther
def nondividendExclusion (y : EarningsYear) := y.receivedBasisReturn+y.receivedStockWithBasisAllocationOr307b
def earningsBeforePayout (y : EarningsYear) (state : Bool) : Int :=
  y.beforeTheseEntries + (change1913 y.sale).1 + y.receivedNondividend - nondividendExclusion y -
    recoveredAsset y - recovered179 y state + y.debtCancellation - y.dischargeApplied1017 -
    allowedDebtInterest y - (y.mines.map (mineExpense (firstMonth y) (afterLast y))).sum +
    reserveMovement y.lifo + y.installmentProfitFull + y.contractProfitPercentageMethod
def validEarningsYear (y : EarningsYear) :=
  y.opens.valid && y.opens.year == 2025 && y.monthCount > 0 && y.monthCount ≤ 12 &&
    y.grossUSA ≤ y.grossEverywhere && y.dischargeApplied1017 ≤ y.debtCancellation &&
    nondividendExclusion y ≤ y.receivedNondividend
end TaxLaw.CorporateEarningsLaw
