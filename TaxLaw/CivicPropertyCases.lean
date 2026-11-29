import TaxLaw.DutyProperty
namespace TaxLaw.CivicPropertyCases
open Lean

inductive Task where
  | universityEstate (facts : CivicProperty.Bookstore)
  | parkingRollback (facts : CivicProperty.Parking)
  | loanExhibit (facts : CivicProperty.Museum)
  | vesselValuation (facts : CivicProperty.Vessel)
  deriving Repr, ToJson, FromJson

inductive Answer where
  | universityEstate (r : CivicProperty.BookBill)
  | parkingRollback (r : CivicProperty.Agreement)
  | loanExhibit (r : CivicProperty.Admission)
  | vesselValuation (r : CivicProperty.VesselAssessment)
  deriving Repr

instance : ToJson Answer where
  toJson
    | .universityEstate q => toJson q
    | .parkingRollback q => toJson q
    | .loanExhibit q => toJson q
    | .vesselValuation q => toJson q

def run (ask : Task) : Except String Answer := do
  match ask with
  | .universityEstate x => return .universityEstate (← CivicProperty.incomeAndCeiling x)
  | .parkingRollback x => return .parkingRollback (CivicProperty.park x)
  | .loanExhibit x => return .loanExhibit (CivicProperty.outcome x)
  | .vesselValuation x => return .vesselValuation (← CivicProperty.documented x)
end TaxLaw.CivicPropertyCases
