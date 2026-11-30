import TaxLaw.FuelRecords
import TaxLaw.FranchiseRightsAdministration

namespace TaxLaw.StateProcedureLaw
open CodeConstructionLaw Lean

inductive FuelRequest where
  | enforcement (foreignMotorFuelTaxOfficialsAsked essentialToEnforcement : Bool)
  | investigation (stateOrFederalAgency motorFuelLaw motorFuelData necessary : Bool)
  | register (interstateUserInformationFromPart stateOrFederalInterstateRegistrationOrLicensing : Bool)
  deriving DecidableEq, Repr, ToJson, FromJson

structure MotorFuelExchange where
  controllerInsteadOfBoard : Bool
  inPossession : Bool
  request : FuelRequest
  usedAfterExchangeForDifferentPurpose : Bool
  deriving Repr, ToJson, FromJson

def exchangeCategory : FuelRequest → Nat
  | .enforcement .. => 0 | .investigation .. => 1 | .register .. => 2
def fuelInformationAccess : FuelRequest → FuelSale.Access
  | .enforcement asked essential => .enforcementOfficialRequest (asked && essential) true
  | .investigation agency law fuel necessary => .stateFederalAgency (agency && law && fuel && necessary)
  | .register obtained authorized => .interstateUserInformation (obtained && authorized)
def fuelInformationAllowed (src : String) (q : MotorFuelExchange) :=
  let office := !q.controllerInsteadOfBoard || (src == "8255" && exchangeCategory q.request == 0)
  office && q.inPossession &&
    FuelSale.exchange (src == "60608" || src == "9255.1") (fuelInformationAccess q.request)
def fuelInformationRows (src : String) (q : MotorFuelExchange) : Plan Effect :=
  let authorize := fun (n : Nat) => exchangeCategory q.request == n && fuelInformationAllowed src q
  let first := directRow (authorize 0) "May furnish essential enforcement information upon request from another government's motor fuel tax officials."
  let limitation := [
    clause (authorize 0) False (Effect.instruction "Use the information only for its furnished purpose."),
    clause (authorize 0 && q.usedAfterExchangeForDifferentPurpose) False
      (.instruction "The subsequent use violates the purpose limitation.")]
  let main := if src == "8255" || src == "60608" then [first,limitation] else [first ++ limitation]
  let agency := directRow (authorize 1) "Board may furnish necessary motor fuel data to the investigating or enforcing state or federal agency."
  let registration := if src == "60608" || src == "9255.1" then
    [directRow (authorize 2) "Board may furnish interstate user data for state or federal enforcement of registration or licensing of interstate users or vehicles."] else []
  ⟨src,main ++ [agency] ++ registration⟩
def fuelRegistrationRequest : MotorFuelExchange := ⟨false,true,.register true true,false⟩
def fuelEnforcementRequest : MotorFuelExchange := ⟨false,true,.enforcement true true,false⟩
theorem interstate_and_controller_limits :
    let requested := {fuelEnforcementRequest with controllerInsteadOfBoard := true}
    fuelInformationAllowed "60608" fuelRegistrationRequest ∧
    fuelInformationAllowed "9255.1" fuelRegistrationRequest ∧
    !fuelInformationAllowed "50162" fuelRegistrationRequest ∧
    !fuelInformationAllowed "8255" fuelRegistrationRequest ∧
    fuelInformationAllowed "8255" requested ∧
    !fuelInformationAllowed "50162" requested ∧
    !fuelInformationAllowed "8255" {requested with request := .investigation true true true true} := by decide +kernel

inductive LiabilityRecipient where
  | predecessor | successor | receiver | trustee | executor | administrator | assignee | guarantor | other
  deriving DecidableEq, Repr, ToJson, FromJson
def unpaidDataMayPass (predecessor : Bool) (who : LiabilityRecipient) (interested onlyAuthorizedItems : Bool) :=
  interested && onlyAuthorizedItems && who != .other && (predecessor || who != .predecessor)
inductive ExaminationRecipient where
  | federal (reciprocity : Bool)
  | mexicanTaxOfficial (nationalAndCaBoardFtbEddFormalAgreement essentialForTaxOnly
      limitedToCaliforniaResidentsAndMexicanNationals subjectMexicanNational : Bool)
  | anotherPerson
  deriving Repr, ToJson, FromJson
def governorRecipient (sales : Bool) : ExaminationRecipient → Bool
  | .federal reciprocal => reciprocal
  | .mexicanTaxOfficial a b c d => !sales || (a && b && c && d)
  | .anotherPerson => true
structure ExecutiveInspection where
  agencyRecordsUnderPart : Bool
  orderCoversExamination : Bool
  recipient : ExaminationRecipient
  madePublicAfterObtainingByOrder : Bool
  extentAndMannerAuthorized : Bool
  deriving Repr, ToJson, FromJson
def governorAccess (sales : Bool) (q : ExecutiveInspection) :=
  q.agencyRecordsUnderPart && q.orderCoversExamination && governorRecipient sales q.recipient
def orderBreached (q : ExecutiveInspection) :=
  q.madePublicAfterObtainingByOrder && !q.extentAndMannerAuthorized
def executiveRows (sales restrictPublication : Bool) (q : ExecutiveInspection) : List (Norm Effect) :=
  [clause (governorAccess sales q) False (.instruction "The Governor's order authorizes examination of these records."),
   clause (restrictPublication && governorAccess sales q) False
     (.instruction "Any public release must stay within the extent and manner authorized by the order."),
   clause (restrictPublication && orderBreached q) False (.instruction "The public release exceeds the Governor's order.")]
end TaxLaw.StateProcedureLaw
