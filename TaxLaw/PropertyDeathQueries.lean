import TaxLaw.DeathPropertyBooks

namespace TaxLaw.IncomeDeductionsLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)

inductive PropertyDeathTest where
  | include2033 (facts : Nat)
  | include2034 (facts : Bool × Nat)
  | include2035 (facts : PriorInterest)
  | include2036 (facts : RetainedInterest)
  | include2037 (facts : RetainedInterest)
  | include2038 (facts : RetainedInterest)
  | include2039 (facts : Succession.Survivor)
  | include2040 (facts : Succession.JointProperty × Bool)
  | include2041 (facts : PowersHeld)
  | include2042 (facts : Succession.LifePolicy)
  | include2043 (facts : DeathConsideration)
  | include2044 (facts : SpouseProperty)
  | include2045 (facts : Nat × Option Bool)
  | include2046 (facts : DisclaimedInterest)
  | include2514 (facts : PowersHeld)
  | include2516 (facts : SettlementValue)
  | include2518 (facts : DisclaimedInterest)
  | include2519 (facts : SpouseProperty)
  deriving Repr, ToJson, FromJson

def propertyDeathPlan : PropertyDeathTest → Plan Effect
  | .include2033 x => ⟨"US:2033",[baseLine true x]⟩
  | .include2034 x => ⟨"US:2034",dowerRows x⟩
  | .include2035 x => ⟨"US:2035",priorInterestRows x⟩
  | .include2036 x => ⟨"US:2036",lifePowerRows x⟩
  | .include2037 x => ⟨"US:2037",reversionRows x⟩
  | .include2038 x => ⟨"US:2038",changePowerRows x⟩
  | .include2039 x => ⟨"US:2039",annuityIncluded x⟩
  | .include2040 x => ⟨"US:2040",coOwnedRows x⟩
  | .include2041 x => ⟨"US:2041",deathAppointmentRows x⟩
  | .include2042 x => ⟨"US:2042",proceedsRows x⟩
  | .include2043 x => ⟨"US:2043",priceRows x⟩
  | .include2044 x => ⟨"US:2044",deathQtipRows x⟩
  | .include2045 x => ⟨"US:2045",timingOverride x⟩
  | .include2046 x => ⟨"US:2046",[baseLine true (Succession.neverReceived (x.refusal,x.amount))]⟩
  | .include2514 x => ⟨"US:2514",giftAppointmentRows x⟩
  | .include2516 x => ⟨"US:2516",divorceRows x⟩
  | .include2518 x => ⟨"US:2518",refusalRows x⟩
  | .include2519 x => ⟨"US:2519",disposeQtipRows x⟩

def estateInterestRule := readPlan propertyDeathPlan
theorem estateInterest_cases (k : String) (x : PropertyDeathTest) (v : Judgments Effect) :
    resolve (estateInterestRule k) x = some v ↔ permits (estateInterestRule k) x v :=
  prescribed_effect _ _ _

end TaxLaw.IncomeDeductionsLaw
