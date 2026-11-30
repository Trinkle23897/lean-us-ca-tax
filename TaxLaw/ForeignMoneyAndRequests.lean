import TaxLaw.ForeignCurrencyRemittances
import TaxLaw.OverseasRecordsRequest

namespace TaxLaw.CorporateEarningsLaw
open Lean (ToJson FromJson)
open CodeConstructionLaw (Plan Judgments readPlan)
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)

inductive InternationalAccountFacts where
  | overseas982 (x : ForeignDocuments)
  | currency985 (x : UnitCurrency)
  | translated986 (x : LevyTranslation)
  | remit987 (x : List BranchRemittance)
  | applicable989 (x : ProfitAtRates)
  deriving Repr, FromJson, ToJson

def foreignMoneyPlan : InternationalAccountFacts → Plan Effect
  | .overseas982 x => ⟨"US:982",demand982Rows x⟩
  | .currency985 x => ⟨"US:985",currencyRows x⟩
  | .translated986 x => ⟨"US:986",levyTranslationRows x⟩
  | .remit987 x => ⟨"US:987",branch987Rows x⟩
  | .applicable989 x => ⟨"US:989",applicableCurrencyRates x⟩

abbrev foreignMoneyRule := readPlan foreignMoneyPlan
theorem foreignMoney_cases (k : String) (q : InternationalAccountFacts) (v : Judgments Effect) :
    resolve (foreignMoneyRule k) q = some v ↔ permits (foreignMoneyRule k) q v :=
  prescribed_effect _ _ _
end TaxLaw.CorporateEarningsLaw
