import TaxLaw.TransitionAndOperatingTax

namespace TaxLaw.CorporateEarningsLaw
open Lean (ToJson FromJson)
open CodeConstructionLaw (Plan Judgments readPlan)
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)

inductive TransitionInquiry where
  | deferred965 (x : TaxOnPastProfits)
  deriving Repr, FromJson, ToJson

def historicForeignTransitionPlan : TransitionInquiry → Plan Effect
  | .deferred965 x => ⟨"US:965",inclusionAndCollectionRows x⟩

abbrev historicForeignTransitionRule := readPlan historicForeignTransitionPlan
theorem historicForeignTransition_cases (k : String) (q : TransitionInquiry) (v : Judgments Effect) :
    resolve (historicForeignTransitionRule k) q = some v ↔ permits (historicForeignTransitionRule k) q v :=
  prescribed_effect _ _ _
end TaxLaw.CorporateEarningsLaw
