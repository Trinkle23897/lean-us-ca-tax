import TaxLaw.PlaceOfSaleAndUse
namespace TaxLaw.StateProcedureLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)

inductive PlaceOfTaxableEventQuestion where
  | ca6010x5v19651960 (facts : SaleLocationFacts)
  | ca6010x5v2026236 (facts : SaleLocationFacts)
  | ca6010x5x1 (facts : SaleLocationFacts)
  | ca6054 (facts : SaleLocationFacts)
  | ca7202x1 (facts : SaleLocationFacts)
  | ca7254 (facts : SaleLocationFacts)
  deriving Repr, ToJson, FromJson

def placeOfTaxableEventPlan : PlaceOfTaxableEventQuestion → Plan LocationEffect
  | .ca6010x5v19651960 x => physicalSaleRows "CA:6010.5@RTC6010.5.19651960" x
  | .ca6010x5v2026236 x => newSaleLocationRows "CA:6010.5@RTC6010.5.2026236" x
  | .ca6010x5x1 x => digitalUseRows "6010.5.1" x
  | .ca6054 x => retailerAddressEffortRows "6054" x
  | .ca7202x1 x => localDigitalSaleRows "7202.1" x
  | .ca7254 x => localDigitalSaleRows "7254" x

abbrev placeOfTaxableEventRule := readPlan placeOfTaxableEventPlan
theorem placeOfTaxableEvent_cases (key : String) (x : PlaceOfTaxableEventQuestion) (v : Judgments LocationEffect) :
    resolve (placeOfTaxableEventRule key) x = some v ↔ permits (placeOfTaxableEventRule key) x v :=
  prescribed_effect _ _ _

end TaxLaw.StateProcedureLaw
