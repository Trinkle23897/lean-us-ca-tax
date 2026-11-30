import TaxLaw.ChangesInAreaBase
import TaxLaw.LevyOverBaseRate

namespace TaxLaw.CorporateEarningsLaw
open Lean (ToJson FromJson)
open CodeConstructionLaw (Plan Judgments readPlan)
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)

inductive LocalAuthorityExceptionQuery where
  | tax96z11 (x : NegativeCounty)
  | tax96z15 (x : Bool × Bool × Nat × Nat)
  | tax96z16 (x : Nat × Bool × Bool × Bool)
  | tax96z165 (x : Allot.SecondClass)
  | tax96z18 (x : LibraryShift)
  | tax96z21 (x : LocalRebalance)
  | tax96z22 (x : Nat × Nat × Bool)
  | tax96z23 (x : LocalRebalance)
  | tax96z3 (x : AdditionalPropertyLevy)
  | tax96z31 (x : AdditionalPropertyLevy)
  | tax96z4 (x : RedevelopmentRevenue)
  | tax96z6 (x : RedevelopmentRevenue)
  | tax96z8 (x : California.Date × Nat × Nat × Nat × Bool)
  deriving Repr, FromJson, ToJson

def shiftedDistrictRevenuePlan : LocalAuthorityExceptionQuery → Plan Effect
  | .tax96z11 x => ⟨"96.11",priorNegativeSum x⟩
  | .tax96z15 x => ⟨"96.15",successorDistrictAmount x⟩
  | .tax96z16 x => ⟨"96.16",orangePlanAdjustment x⟩
  | .tax96z165 x => ⟨"96.165",courtInvalidation x⟩
  | .tax96z18 x => ⟨"96.18",sanDiegoLibrary x⟩
  | .tax96z21 x => ⟨"96.21",suisunPayment x⟩
  | .tax96z22 x => ⟨"96.22",zoologicalRevenue x⟩
  | .tax96z23 x => ⟨"96.23",northSanJuanShares x⟩
  | .tax96z3 x => ⟨"96.3",oldLocalRates x⟩
  | .tax96z31 x => ⟨"96.31",cityPensionRate x⟩
  | .tax96z4 x => ⟨"96.4",restoreSchoolDebts x⟩
  | .tax96z6 x => ⟨"96.6",withholdForProject x⟩
  | .tax96z8 x => ⟨"96.8",voluntaryLocalRate x⟩

abbrev shiftedDistrictRevenueRule := readPlan shiftedDistrictRevenuePlan
theorem shiftedDistrictRevenue_cases (k : String) (q : LocalAuthorityExceptionQuery) (v : Judgments Effect) :
    resolve (shiftedDistrictRevenueRule k) q = some v ↔ permits (shiftedDistrictRevenueRule k) q v :=
  prescribed_effect _ _ _
end TaxLaw.CorporateEarningsLaw
