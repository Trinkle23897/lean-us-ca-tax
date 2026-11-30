import TaxLaw.SupplementEventAndRoll

namespace TaxLaw.CorporateEarningsLaw
open Lean (ToJson FromJson)
open CodeConstructionLaw (Plan Judgments readPlan)
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)

inductive AdditionalValueAndTaxQuery where
  | tax75 (x : Supp.Subject)
  | tax75z1 (x : Int × Int × Bool)
  | tax75z5 (x : Supp.PropertyKind)
  | tax75z10 (x : California.Date × Supp.EventValue)
  | tax75z11 (x : Supp.Enrollment)
  | tax75z12 (x : Supp.Construction)
  | tax75z15 (x : California.Date × Bool)
  | tax75z40 (x : Supp.Enrollment × Bool)
  | tax75z41 (x : Supp.Enrollment)
  deriving Repr, FromJson, ToJson

def supplementalValuesByRollPlan : AdditionalValueAndTaxQuery → Plan Effect
  | .tax75 x => ⟨"75",intendSupplement x⟩
  | .tax75z1 x => ⟨"75.1",independentRolls x⟩
  | .tax75z5 x => ⟨"75.5",propertyOnSupplement x⟩
  | .tax75z10 x => ⟨"75.10",valueForSuppRoll x⟩
  | .tax75z11 x => ⟨"75.11",additionsPerRoll x⟩
  | .tax75z12 x => ⟨"75.12",assessOnCompletion x⟩
  | .tax75z15 x => ⟨"75.15",oldFixtureMovement x⟩
  | .tax75z40 x => ⟨"75.40",transmitEnrollment x⟩
  | .tax75z41 x => ⟨"75.41",supplementalCharge x⟩

abbrev supplementalValuesByRollRule := readPlan supplementalValuesByRollPlan
theorem supplementalValuesByRoll_cases (k : String) (q : AdditionalValueAndTaxQuery) (v : Judgments Effect) :
    resolve (supplementalValuesByRollRule k) q = some v ↔ permits (supplementalValuesByRollRule k) q v :=
  prescribed_effect _ _ _
end TaxLaw.CorporateEarningsLaw
