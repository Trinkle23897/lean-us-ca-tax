import TaxLaw.TrustAndRecipientYears

namespace TaxLaw.IncomeDeductionsLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)

inductive TaxOnSeparateTrustsFacts where
  | secUS_641 (facts : EstateReturn)
  | secUS_642 (facts : Estate642)
  | secUS_643 (facts : EstateLedger)
  | secUS_651 (facts : EstateReturn)
  | secUS_652 (facts : EstateReturn)
  | secUS_661 (facts : EstateReturn)
  | secUS_662 (facts : EstateReturn)
  deriving Repr, ToJson, FromJson

def fiduciaryIncomePlan : TaxOnSeparateTrustsFacts → Plan Effect
  | .secUS_641 x => ⟨"US:641",EstateReturn.rows641 x⟩
  | .secUS_642 x => ⟨"US:642",Estate642.lines x⟩
  | .secUS_643 x => ⟨"US:643",EstateLedger.rows643 x⟩
  | .secUS_651 x => ⟨"US:651",EstateReturn.rows651 x⟩
  | .secUS_652 x => ⟨"US:652",EstateReturn.rows652 x⟩
  | .secUS_661 x => ⟨"US:661",EstateReturn.rows661 x⟩
  | .secUS_662 x => ⟨"US:662",EstateReturn.rows662 x⟩

def fiduciaryIncomeRule := readPlan fiduciaryIncomePlan
theorem fiduciaryIncome_cases (k : String) (x : TaxOnSeparateTrustsFacts) (v : Judgments Effect) :
    resolve (fiduciaryIncomeRule k) x = some v ↔ permits (fiduciaryIncomeRule k) x v :=
  prescribed_effect _ _ _

end TaxLaw.IncomeDeductionsLaw
