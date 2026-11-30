import TaxLaw.TradingYear

namespace TaxLaw.IncomeDeductionsLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)

inductive TradingFacts where
  | rent467 (facts : RentAgreement)
  | tenant470 (facts : ExemptLetting)
  | method471 (facts : AnnualGoods)
  | stock472 (facts : StockPolicy)
  | restore473 (facts : Restoration)
  | index474 (facts : DollarValue)
  | state24688 (facts : RentAgreement)
  | state24694 (facts : ExemptLetting)
  | state24701 (facts : AnnualGoods)
  | state24708 (facts : DollarValue)
  deriving Repr, ToJson, FromJson

def tradingPlan : TradingFacts → Plan Effect
  | .rent467 x => ⟨"US:467",apportionedRent x⟩
  | .tenant470 x => ⟨"US:470",exemptTenantRows x⟩
  | .method471 x => ⟨"US:471",inventoryBasisRows x⟩
  | .stock472 x => ⟨"US:472",lifoRows x⟩
  | .restore473 x => ⟨"US:473",shortageRows x⟩
  | .index474 x => ⟨"US:474",pricePoolRows x⟩
  | .state24688 x => ⟨"24688",caRentRows x⟩
  | .state24694 x => ⟨"24694",caTenantRows x⟩
  | .state24701 x => ⟨"24701",stateInventoryRows x⟩
  | .state24708 x => ⟨"24708",caPoolRows x⟩

def tradingBooksRule := readPlan tradingPlan
theorem tradingBooks_cases (k : String) (x : TradingFacts) (v : Judgments Effect) :
    resolve (tradingBooksRule k) x = some v ↔ permits (tradingBooksRule k) x v :=
  prescribed_effect _ _ _

end TaxLaw.IncomeDeductionsLaw
