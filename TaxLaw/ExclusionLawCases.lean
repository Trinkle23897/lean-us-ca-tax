import TaxLaw.BenefitsRegister
namespace TaxLaw.ExclusionLawCases
open Lean

inductive Task where
  | wildfireProceeds (facts : Disaster.Settlement)
  | mortgageLedger (facts : Cancellation.Request)
  | tutoring (facts : ExclusionLaw.TuitionClaim)
  | twoBenefits (facts : ExclusionLaw.PlacedAndPaid)
  | textExclusion (facts : ExclusionLaw.Given)
  deriving Repr, ToJson, FromJson

inductive Answer where
  | wildfireProceeds (r : Disaster.ReturnResult)
  | mortgageLedger (r : Cancellation.Total)
  | tutoring (r : Savings.Result)
  | twoBenefits (r : ExclusionLaw.ReportedPlacement)
  | textExclusion (r : ExclusionLaw.Disposition)
  deriving Repr

instance : ToJson Answer where
  toJson
    | .wildfireProceeds q => toJson q
    | .mortgageLedger q => toJson q
    | .tutoring q => toJson q
    | .twoBenefits q => toJson q
    | .textExclusion q => toJson q

def run (ask : Task) : Except String Answer := do
  match ask with
  | .wildfireProceeds x => return .wildfireProceeds (← ExclusionLaw.wildfireReturn x)
  | .mortgageLedger x => return .mortgageLedger (← ExclusionLaw.homeDebt x)
  | .tutoring x => return .tutoring (← ExclusionLaw.classReturn x)
  | .twoBenefits x => return .twoBenefits (← ExclusionLaw.statedPlacement x)
  | .textExclusion x => return .textExclusion (ExclusionLaw.consequence x)
end TaxLaw.ExclusionLawCases
