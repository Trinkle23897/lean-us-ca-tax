import TaxLaw.BusinessCreditsAnnualVehicleLicensesExamples
namespace TaxLaw.BusinessCreditsAnnualVehicleLicensesLawCases
open Lean

inductive Task where
  | textBusinessCreditsAnnualVehicleLicenses (facts : BusinessCreditsAnnualVehicleLicensesLaw.Given)
  deriving Repr, ToJson, FromJson

inductive Answer where
  | textBusinessCreditsAnnualVehicleLicenses (r : BusinessCreditsAnnualVehicleLicensesLaw.Disposition)
  deriving Repr

instance : ToJson Answer where
  toJson
    | .textBusinessCreditsAnnualVehicleLicenses q => toJson q

def run (ask : Task) : Except String Answer := do
  match ask with
  | .textBusinessCreditsAnnualVehicleLicenses x => return .textBusinessCreditsAnnualVehicleLicenses (BusinessCreditsAnnualVehicleLicensesLaw.consequence x)
end TaxLaw.BusinessCreditsAnnualVehicleLicensesLawCases
