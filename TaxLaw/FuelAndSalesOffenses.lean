import TaxLaw.FuelEnforcement
import TaxLaw.FranchiseRightsAdministration
namespace TaxLaw.StateProcedureLaw
open CodeConstructionLaw Lean

def fuelMisdemeanorText (sales : Bool) :=
  if sales then
    "Section 7153 misdemeanor. $1,000–$5,000 fine, up to one year in county jail or both at the court's discretion."
    else "Misdemeanor. $1,000–$5,000 fine, up to six months in county jail or both at the court's discretion."
def fuelMisdemeanor (sales applicable : Bool) : List (Norm Effect) :=
  directRow applicable (fuelMisdemeanorText sales)
inductive ShippingEffect where
  | instruction (rule : String)
  | count (shipments : Nat)
  | review (question : String)
  deriving Repr, DecidableEq, ToJson
inductive ShipmentUnit where
  | vessel | railcar | truck | truckAndTrailer | drum | barrel | casePack | can | unspecified
  deriving DecidableEq, Repr, ToJson, FromJson
structure DivertedShipment where
  unit : ShipmentUnit
  obtainedForExport : Bool
  failedOrCausedFailureToExport : Bool
  divertedFromInterstateOrForeignTransitFromCalifornia : Bool
  returnedToCalifornia : Bool
  soldUsedOrCausedSaleOrUseHere : Bool
  compliedWithPart : Bool
  notifiedOriginalSupplier : Bool
  deriving Repr, ToJson, FromJson
def illegalFuelReturn (v : DivertedShipment) :=
  v.returnedToCalifornia && v.soldUsedOrCausedSaleOrUseHere && !v.compliedWithPart && !v.notifiedOriginalSupplier
def divertedOrReturned (v : DivertedShipment) :=
  v.divertedFromInterstateOrForeignTransitFromCalifornia || illegalFuelReturn v
def shipmentEnumerated (src : String) (v : DivertedShipment) :=
  v.unit != .unspecified && (src != "60701" || v.unit != .barrel)
structure FuelShipmentCase where
  everyEntrySeparateUnit : List DivertedShipment
  conspiredWithAnother : Bool
  withholdExportDivertOrReturnForSaleOrUse : Bool
  purposeToAvoidTax : Bool
  deriving Repr, ToJson, FromJson
def conspiracyToAvoid (q : FuelShipmentCase) :=
  q.conspiredWithAnother && q.withholdExportDivertOrReturnForSaleOrUse && q.purposeToAvoidTax
def distinctShipmentCount (src : String) (q : FuelShipmentCase) :=
  if src == "60702" && !conspiracyToAvoid q then 0 else
    (q.everyEntrySeparateUnit.filter (fun v => divertedOrReturned v && shipmentEnumerated src v)).length
def fuelShipmentRows (src : String) (q : FuelShipmentCase) : Plan ShippingEffect :=
  let rule := fun (applies : Bool) (s : String) => [clause applies False (ShippingEffect.instruction s)]
  let ls := q.everyEntrySeparateUnit
  let withheld := ls.any (fun v => v.obtainedForExport && v.failedOrCausedFailureToExport)
  let diverted := ls.any (·.divertedFromInterstateOrForeignTransitFromCalifornia)
  let returned := ls.any illegalFuelReturn
  let actor := withheld || diverted || returned
  let conspiracy := conspiracyToAvoid q
  let violation := if src == "60702" then conspiracy else actor || (src == "8401" && conspiracy)
  let physical := [
    rule actor "The conduct is prohibited for persons, businesses and their officers or agents regardless of means.",
    rule withheld "Failure to export after obtaining fuel for export.",
    rule diverted "Diversion from interstate or foreign transit begun in California.",
    rule returned "Return for in-state use or sale without compliance or notice to the original supplier."]
  let agreement := rule conspiracy "Conspiracy to avoid the tax by withholding, diverting or returning fuel is unlawful."
  let punishment := rule violation (fuelMisdemeanorText false)
  let units := [clause (violation && (diverted || returned)) False (ShippingEffect.instruction "Each illegally diverted or returned shipment is a separate offense."),
    clause (violation && (diverted || returned)) False (.count (distinctShipmentCount src q)),
    clause (violation && ls.any (fun v => divertedOrReturned v && !shipmentEnumerated src v)) False
       (.review "Determine the statutory shipment unit. This entry was omitted from the enumerated count.")]
  ⟨src,if src == "60702" then [agreement,units,punishment] else
      physical ++ (if src == "8401" then [agreement] else []) ++ [punishment,units]⟩
def shipmentCase : FuelShipmentCase :=
  ⟨[⟨.drum,false,false,true,false,false,false,false⟩,⟨.barrel,false,false,false,true,true,false,false⟩],true,true,true⟩
theorem shipment_unit_variation :
    distinctShipmentCount "60701" shipmentCase = 1 ∧
    distinctShipmentCount "60702" shipmentCase = 2 ∧
    distinctShipmentCount "8401" shipmentCase = 2 ∧
    distinctShipmentCount "60702" {shipmentCase with conspiredWithAnother := false} = 0 := by decide +kernel

structure FuelFilingOffense where
  dutyToMakeRenderSignVerifyReturn : Bool
  dutyToMakeRenderSignVerifyReport : Bool
  madeFalseOrFraudulentReturn : Bool
  madeFalseOrFraudulentReport : Bool
  intendedToDefeatDetermination : Bool
  willfullyProcuresAssistsCounselsOrAdvises : Bool
  relatesToDocumentUnderThisPart : Bool
  documentFraudulentOrMateriallyFalse : Bool
  deriving Repr, ToJson, FromJson
def willfulDocumentAssistance (x : FuelFilingOffense) :=
  x.willfullyProcuresAssistsCounselsOrAdvises && x.relatesToDocumentUnderThisPart && x.documentFraudulentOrMateriallyFalse
def falseFuelDeclaration (sales : Bool) (x : FuelFilingOffense) :=
  x.intendedToDefeatDetermination &&
    (x.dutyToMakeRenderSignVerifyReport || (!sales && x.dutyToMakeRenderSignVerifyReturn)) &&
    (x.madeFalseOrFraudulentReturn || (!sales && x.madeFalseOrFraudulentReport))
def filingCrimeRows (src : String) (x : FuelFilingOffense) : Plan Effect :=
  let sales := src == "7152"
  let aids := willfulDocumentAssistance x
  ⟨src,[fuelMisdemeanor sales (falseFuelDeclaration sales x),fuelMisdemeanor sales aids ++
      directRow aids "Presenter knowledge or consent is immaterial to willful assistance liability."]⟩
def falseDeclarationCase : FuelFilingOffense := ⟨false,true,true,false,true,false,true,true⟩
theorem different_filing_duties :
    let q := {falseDeclarationCase with madeFalseOrFraudulentReturn := false, madeFalseOrFraudulentReport := true}
    falseFuelDeclaration false q ∧ !falseFuelDeclaration true q ∧
    willfulDocumentAssistance {q with willfullyProcuresAssistsCounselsOrAdvises := true} := by decide +kernel
structure OrdinaryFuelViolation where
  failedToPayTax : Bool
  requiredStatementMissingLateOrImproper : Bool
  falseStatementOrMaterialConcealment : Bool
  otherViolation : Bool
  anotherLawDeclaresFelony : Bool
  convicted : Bool
  deriving Repr, ToJson, FromJson
def ordinaryFuelGround (q : OrdinaryFuelViolation) :=
  q.failedToPayTax || q.requiredStatementMissingLateOrImproper || q.falseStatementOrMaterialConcealment || q.otherViolation
def ordinaryFuelMisdemeanor (q : OrdinaryFuelViolation) := ordinaryFuelGround q && !q.anotherLawDeclaresFelony
def ordinaryFuelViolationRows (src : String) (q : OrdinaryFuelViolation) : Plan Effect :=
  let m := ordinaryFuelMisdemeanor q
  ⟨src,[directRow (ordinaryFuelGround q) "Violation by a person, business, officer or agent.",
    directRow q.failedToPayTax "Nonpayment.",
    directRow q.requiredStatementMissingLateOrImproper "Failure to file in the required manner or time.",
    directRow q.falseStatementOrMaterialConcealment "False statement or concealed material fact in a prescribed record, report, affidavit or claim.",
    directRow q.otherViolation "Other violation of this part.",
    directRow m "Misdemeanor absent a superseding felony." ++ fuelMisdemeanor false (m && q.convicted)]⟩
theorem state_felony_displaces_misdemeanor (q : OrdinaryFuelViolation) (h : q.anotherLawDeclaresFelony) :
    ordinaryFuelMisdemeanor q = false := by simp [ordinaryFuelMisdemeanor,h]
end TaxLaw.StateProcedureLaw
