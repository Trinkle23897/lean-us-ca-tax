import TaxLaw.InventoryInterruption
import TaxLaw.InventoryIndex
import TaxLaw.SteppedRent
import TaxLaw.ExemptTenant

namespace TaxLaw.IncomeDeductionsLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (Resolution resolve permits prescribed_effect)

inductive TradeLedger where
  | lifo (p : StockPolicy) (yearOfAdoption : Nat) (priorChangeAtAdoption : Option Int)
  | letting (p : ExemptLetting)
  | rent (p : RentAgreement)
  deriving Repr, ToJson, FromJson

/-- Each input addresses one transaction. Operating profit already includes
inventory sales but precedes COGS and all rents and expenses being tested. -/
structure TradingCompany where
  company : Corp.Corporation2025
  transaction : TradeLedger
  applicabilityCostsDatesAndSeparateLimitationsCheckedForBoth : Bool
  deriving Repr, ToJson, FromJson

structure TradeEntries where
  closingStock : Nat
  lifoAdjustment : Int
  totalRentWithInterest : Int
  currentDeduction : Nat
  suspended : Nat
  deriving Repr, DecidableEq, ToJson
def recordTrade : TradeLedger → Option TradeEntries
  | .lifo p y prior => do
    let s := stockPolicy p
    let z ← (Accounts.reportStock s).toOption
    let closing ← z.amountCarried
    let sold ← z.costSold
    let first ← z.revaluationToSpreadOverThree
    guard (y>0 && y≤2025 && s.firstYear == (y==2025) && (!s.firstYear || prior.isNone))
    let revaluation ← if s.firstYear then some first else if y ≥ 2023 then prior else some 0
    guard (revaluation % 3 == 0)
    return ⟨closing,revaluation / 3,0,sold,0⟩
  | .letting p => do
    guard (!p.stateOverride && p.exchange.isNone && !(exemptFacts p).entireRecognizedUnrelatedSale)
    let amounts ← useExpense p
    return ⟨0,0,p.facts.allocableIncome,amounts.1,amounts.2⟩
  | .rent p => do
    guard (validRent p && !p.stateOverride && p.lessorDispositionInTerm.isNone)
    return ⟨0,0,(Accounts.accrued (rentBasis p)).2.2.1,0,0⟩

structure TradingResult where
  entries : TradeEntries
  profitChange : Int
  deductibleStateTax : Nat
  federal : Int
  california : Int
  total : Int
  deriving Repr, DecidableEq, ToJson

def tradingResult (p : TradingCompany) : Option TradingResult := do
  let f := p.company
  let .allHere := f.state.apportionment | none
  guard (p.applicabilityCostsDatesAndSeparateLimitationsCheckedForBoth &&
    f.state.solicitation.isNone && f.us.retained.isNone && f.us.erosion.benefits == 0 &&
    !Corp.applicable f.us.group)
  let z ← recordTrade p.transaction
  let add := z.lifoAdjustment + z.totalRentWithInterest - z.currentDeduction
  let r ← (Corp.calculate {f with operatingProfit := f.operatingProfit+add}).toOption
  return ⟨z,add,r.caTaxDeductibleFederally,r.federal.netTax,r.california.tax,r.netTax⟩

def tradeKey (k : String) : TradeLedger → Bool
  | .lifo .. => k == "US:472" || k == "24701"
  | .letting .. => k == "US:470" || k == "24694"
  | .rent .. => k == "US:467" || k == "24688"

def tradingYearRule (k : String) (p : TradingCompany) : Option (Resolution TradingResult) := do
  guard (tradeKey k p.transaction)
  let z ← tradingResult p
  return .onlyWhen true z z

theorem tradingYear_cases (k : String) (p : TradingCompany) (v : TradingResult) :
    resolve (tradingYearRule k) p = some v ↔ permits (tradingYearRule k) p v :=
  prescribed_effect _ _ _

def businessStock (start : Bool) : TradingCompany :=
  ⟨Cases.company,.lifo (stockFacts start) (if start then 2025 else 2022) none,true⟩
def businessTenant (n : Nat) : TradingCompany :=
  ⟨Cases.company,.letting (exemptLetting n),true⟩
def businessRents (constant : Bool) : TradingCompany :=
  ⟨Cases.company,.rent (rentExample constant),true⟩

theorem lifo_adoption_period :
    (recordTrade (.lifo (stockFacts true) 2025 none)).map TradeEntries.lifoAdjustment = some 500 ∧
    (recordTrade (.lifo (stockFacts false) 2023 (some 1500))).map TradeEntries.lifoAdjustment = some 500 ∧
    (recordTrade (.lifo (stockFacts false) 2022 (some 1500))).map TradeEntries.lifoAdjustment = some 0 ∧
    recordTrade (.lifo (stockFacts false) 2024 none) = none := by decide +kernel

set_option maxRecDepth 30000 in
theorem one_more_lease_month :
    (tradingResult (businessTenant 60)).map TradingResult.total = some 19029 ∧
    (tradingResult (businessTenant 61)).map TradingResult.total = some 27984 := by
  decide +kernel

end TaxLaw.IncomeDeductionsLaw
