import TaxLaw.ExemptGovernmentLeases

namespace TaxLaw.IncomeDeductionsLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)

inductive CountyExemptPropertyFacts where
  | secCA_230_RTC230_20006012 (facts : MuseumVessel)
  | secCA_231_RTC231_200347112 (facts : AgencyLease)
  | secCA_232_RTC232_19741405 (facts : SeaborneContainer)
  | secCA_236_RTC236_198812961 (facts : CharitableLeaseTerm)
  | secCA_236_5_RTC236_5_20016091 (facts : CharitableLeaseTerm)
  | secCA_251_RTC251_198812714 (facts : CharitableLeaseTerm)
  | secCA_241_RTC241_20011611 (facts : CivicProperty.ToolHolding)
  | secCA_242_RTC242_202480119 (facts : FlightProperty)
  | secCA_254_5_RTC254_5_20183756 (facts : PropertyClearance)
  | secCA_254_6_RTC254_6_20183757 (facts : CharityClearance)
  | secCA_261_RTC261_198467816 (facts : ExemptTitle)
  deriving Repr, ToJson, FromJson

def localOrganizationPlan : CountyExemptPropertyFacts → Plan Effect
  | .secCA_230_RTC230_20006012 x => ⟨"CA:230@RTC230.20006012",MuseumVessel.rows x⟩
  | .secCA_231_RTC231_200347112 x => ⟨"CA:231@RTC231.200347112",AgencyLease.rows x⟩
  | .secCA_232_RTC232_19741405 x => ⟨"CA:232@RTC232.19741405",SeaborneContainer.rows x⟩
  | .secCA_236_RTC236_198812961 x => ⟨"CA:236@RTC236.198812961",CharitableLeaseTerm.rentalRows x⟩
  | .secCA_236_5_RTC236_5_20016091 x => ⟨"CA:236.5@RTC236.5.20016091",CharitableLeaseTerm.parkRows x⟩
  | .secCA_251_RTC251_198812714 x => ⟨"CA:251@RTC251.198812714",CharitableLeaseTerm.lessorRows x⟩
  | .secCA_241_RTC241_20011611 x => ⟨"CA:241@RTC241.20011611",employeeToolRows x⟩
  | .secCA_242_RTC242_202480119 x => ⟨"CA:242@RTC242.202480119",FlightProperty.rows x⟩
  | .secCA_254_5_RTC254_5_20183756 x => ⟨"CA:254.5@RTC254.5.20183756",PropertyClearance.rows x⟩
  | .secCA_254_6_RTC254_6_20183757 x => ⟨"CA:254.6@RTC254.6.20183757",CharityClearance.rows x⟩
  | .secCA_261_RTC261_198467816 x => ⟨"CA:261@RTC261.198467816",ExemptTitle.rows x⟩

def localOrganizationRule := readPlan localOrganizationPlan
theorem localOrganization_cases (k : String) (x : CountyExemptPropertyFacts) (v : Judgments Effect) :
    resolve (localOrganizationRule k) x = some v ↔ permits (localOrganizationRule k) x v :=
  prescribed_effect _ _ _

end TaxLaw.IncomeDeductionsLaw
