import TaxLaw.PairIncome
namespace TaxLaw.FiscalCases
open Lean

inductive Task where
  | averageTax (facts : Elections.Farmer)
  | adjustBar (facts : Elections.Mitigation)
  | investZone (facts : Elections.NewPlace)
  | leaveZone (facts : Elections.EarlyZone)
  | debtEstate (facts : Elections.Proceedings)
  | shipTax (facts : Elections.ShippingInterest)
  | jobZone (facts : Elections.EmployerEZ)
  | groupTaxes (facts : Elections.Businesses)
  deriving Repr, ToJson, FromJson

inductive Answer where
  | averageTax (r : Elections.Averaged)
  | adjustBar (r : Elections.Remedy)
  | investZone (r : Elections.PlaceReport)
  | leaveZone (r : Elections.ExitReport)
  | debtEstate (r : Elections.EstateAssessment)
  | shipTax (r : Elections.OceanTax)
  | jobZone (r : Elections.EmploymentTax)
  | groupTaxes (r : Elections.Consolidation)
  deriving Repr

instance : ToJson Answer where
  toJson
    | .averageTax q => toJson q
    | .adjustBar q => toJson q
    | .investZone q => toJson q
    | .leaveZone q => toJson q
    | .debtEstate q => toJson q
    | .shipTax q => toJson q
    | .jobZone q => toJson q
    | .groupTaxes q => toJson q

def run (ask : Task) : Except String Answer := do
  match ask with
  | .averageTax x => return .averageTax (← Elections.farmReturn x)
  | .adjustBar x => return .adjustBar (← Elections.correction x)
  | .investZone x => return .investZone (← Elections.newPlace x)
  | .leaveZone x => return .leaveZone (← Elections.exitPlace x)
  | .debtEstate x => return .debtEstate (← Elections.assessEstate x)
  | .shipTax x => return .shipTax (← Elections.shippingReturn x)
  | .jobZone x => return .jobZone (← Elections.applyEmployment x)
  | .groupTaxes x => return .groupTaxes (← Elections.filingPair x)
end TaxLaw.FiscalCases
