import TaxLaw.AdjustedEstateTax

namespace TaxLaw.IncomeDeductionsLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)

inductive DeathCredits where
  | earlier2012 (facts : OldEstateGift)
  | deaths2013 (facts : PriorTransfers)
  | country2014 (facts : DeathAbroad)
  | residual2015 (facts : ForeignRemainder)
  | refund2016 (facts : DeathRecovery)
  deriving Repr, ToJson, FromJson

def offsetPlans : DeathCredits → Plan Effect
  | .earlier2012 x => ⟨"US:2012",pre77Rows x⟩
  | .deaths2013 x => ⟨"US:2013",priorEstateRows x⟩
  | .country2014 x => ⟨"US:2014",foreignDeathRows x⟩
  | .residual2015 x => ⟨"US:2015",postponedForeign x⟩
  | .refund2016 x => ⟨"US:2016",recoveryDutyRows x⟩

def deathCreditsRule := readPlan offsetPlans
theorem deathCredits_cases (k : String) (x : DeathCredits) (v : Judgments Effect) :
    resolve (deathCreditsRule k) x = some v ↔ permits (deathCreditsRule k) x v :=
  prescribed_effect _ _ _

end TaxLaw.IncomeDeductionsLaw
