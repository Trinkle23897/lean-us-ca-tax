import TaxLaw.FranchiseHomeProceeds
import TaxLaw.FranchiseCollectionReview
namespace TaxLaw.StateProcedureLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)

inductive FranchiseProcessQuestion where
  | ca19179 (facts : ContestedFiling)
  | ca19225 (facts : LienProcedure)
  | ca21015x5 (facts : LevyProcedure)
  deriving Repr, ToJson, FromJson

def franchiseProcessPlan : FranchiseProcessQuestion → Plan Effect
  | .ca19179 x => filingPenaltyRows "19179" x
  | .ca19225 x => lienReviewRows "19225" x
  | .ca21015x5 x => preLevyRows "21015.5" x

abbrev franchiseProcessRule := readPlan franchiseProcessPlan
theorem franchiseProcess_cases (key : String) (x : FranchiseProcessQuestion) (v : Judgments Effect) :
    resolve (franchiseProcessRule key) x = some v ↔ permits (franchiseProcessRule key) x v :=
  prescribed_effect _ _ _

inductive FranchiseResidenceQuestion where
  | ca21015x6 (facts : ResidenceClaim)
  deriving Repr, ToJson, FromJson

def franchiseResidencePlan : FranchiseResidenceQuestion → Plan Effect
  | .ca21015x6 x => residenceRows "21015.6" x

abbrev franchiseResidenceRule := readPlan franchiseResidencePlan
theorem franchiseResidence_cases (key : String) (x : FranchiseResidenceQuestion) (v : Judgments Effect) :
    resolve (franchiseResidenceRule key) x = some v ↔ permits (franchiseResidenceRule key) x v :=
  prescribed_effect _ _ _

end TaxLaw.StateProcedureLaw
