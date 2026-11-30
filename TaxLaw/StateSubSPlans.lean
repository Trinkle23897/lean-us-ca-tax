import TaxLaw.SpecialStateSTaxes

namespace TaxLaw.CorporateEarningsLaw
open Lean (ToJson FromJson)
open CodeConstructionLaw (Plan Judgments readPlan)
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)

inductive WhichSAccount where
  | tax23800z5 (x : SBranchAndOwners)
  | tax23801 (x : SStatusInState)
  | tax23802 (x : SStateBasis)
  | tax23802z5 (x : StateKOneItem)
  | tax23803 (x : CreditAndSpecialS)
  | tax23806 (x : TaxLaw.SubSLaw.CrossRules)
  | tax23809 (x : SpecialSaleYear)
  | tax23811 (x : ConsentAndAssessment)
  | tax23813 (x : TaxLaw.SubSLaw.Window)
  deriving Repr, FromJson, ToJson

def sStateTaxesPlan : WhichSAccount → Plan Effect
  | .tax23800z5 x => ⟨"23800.5",sChildren x⟩
  | .tax23801 x => ⟨"23801",sInGroup x⟩
  | .tax23802 x => ⟨"23802",ordinarySRows x⟩
  | .tax23802z5 x => ⟨"23802.5",sKOneRows x⟩
  | .tax23803 x => ⟨"23803",stateSThirds x⟩
  | .tax23806 x => ⟨"23806",stateDeemedPurchase x⟩
  | .tax23809 x => ⟨"23809",builtInHere x⟩
  | .tax23811 x => ⟨"23811",earningsForConsent x⟩
  | .tax23813 x => ⟨"23813",stateWindowEvent x⟩

abbrev sStateTaxesRule := readPlan sStateTaxesPlan
theorem sStateTaxes_cases (k : String) (q : WhichSAccount) (v : Judgments Effect) :
    resolve (sStateTaxesRule k) q = some v ↔ permits (sStateTaxesRule k) q v :=
  prescribed_effect _ _ _
end TaxLaw.CorporateEarningsLaw
