import TaxLaw.TestedIncomeByPeriod

namespace TaxLaw.CorporateEarningsLaw
open Lean (ToJson FromJson)
open CodeConstructionLaw (Plan Judgments readPlan)
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)

inductive ForeignOwnerIssues where
  | shares951 (x : OwnershipYear)
  | tested951A (x : TestedAllocation)
  | future951B (x : AttributionBlocks)
  | controlled957 (x : OwnershipStatus)
  | chain958 (x : AttributionBlocks)
  deriving Repr, FromJson, ToJson

def foreignOwnershipPlan : ForeignOwnerIssues → Plan Effect
  | .shares951 x => ⟨"US:951",yearOfInclusionRows x⟩
  | .tested951A x => ⟨"US:951A",contribution951ARows x⟩
  | .future951B x => ⟨"US:951B",foreign951BRows x⟩
  | .controlled957 x => ⟨"US:957",controlled957Rows x⟩
  | .chain958 x => ⟨"US:958",ownership958Rows x⟩

abbrev foreignOwnershipRule := readPlan foreignOwnershipPlan
theorem foreignOwnership_cases (k : String) (q : ForeignOwnerIssues) (v : Judgments Effect) :
    resolve (foreignOwnershipRule k) q = some v ↔ permits (foreignOwnershipRule k) q v :=
  prescribed_effect _ _ _
end TaxLaw.CorporateEarningsLaw
