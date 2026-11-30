import TaxLaw.InterstateFuelAuthority
namespace TaxLaw.StateProcedureLaw
open CodeConstructionLaw Lean
structure FuelDecals where
  interstateUser : Bool
  electsCaliforniaLicense : Bool
  tripPermit : Bool
  annualPrescribedSwornApplication : Bool
  includesRequestedInformation : Bool
  reinstatementFeeRequired : Nat
  reinstatementFeePaid : Nat
  decalsIssued : Bool
  displayedBothSidesOfCab : Bool
  transferringBetweenUsers : Bool
  agreementViolation : Bool
  annualLicenseAndPairCents : Nat
  boardTemporaryLicenseFeeCents : Option Nat
  boardReplacementFeeCents : Option Nat
  deriving Repr, ToJson, FromJson
def needsFuelDecals (x : FuelDecals) := x.interstateUser && x.electsCaliforniaLicense && !x.tripPermit
def mayIssueFuelDecals (x : FuelDecals) :=
  needsFuelDecals x && x.annualPrescribedSwornApplication && x.includesRequestedInformation &&
    x.reinstatementFeePaid ≥ x.reinstatementFeeRequired
def fuelDecalsRows (src : String) (x : FuelDecals) : Plan Effect :=
  let must := needsFuelDecals x
  ⟨src,[
    directRow must "Apply each year under oath on the prescribed forms with required information. Secure a license and decals." ++
      directRow (mayIssueFuelDecals x) "Board may issue on receipt and required reinstatement payment.",
    directRow x.decalsIssued "Decals remain state property. Display on both exterior sides of the vehicle cab." ++
      directRow (x.decalsIssued && !x.displayedBothSidesOfCab) "Purchasing a trip permit may be required." ++
      directRow x.transferringBetweenUsers "Transferring decals between interstate users is prohibited." ++
      directRow (x.decalsIssued && x.agreementViolation) "Decals may be recalled.",
    directRow must "Annual license and two decals issued before or in their valid calendar year." ++
      [clause must False (.cents x.annualLicenseAndPairCents),
       clause must False (.instruction "Board may set procedures and fees for 30-day temporary licenses and replacement decals, respectively."),
       clause (must && x.boardTemporaryLicenseFeeCents.isSome) False (.cents (x.boardTemporaryLicenseFeeCents.getD 0)),
       clause (must && x.boardReplacementFeeCents.isSome) False (.cents (x.boardReplacementFeeCents.getD 0))]]⟩
def fuelDecalsCase : FuelDecals :=
  ⟨true,true,false,true,true,10000,10000,true,false,false,true,1200,none,none⟩
theorem reinstatement_fee_condition :
    mayIssueFuelDecals fuelDecalsCase ∧ !mayIssueFuelDecals {fuelDecalsCase with reinstatementFeePaid := 9999} ∧
    !needsFuelDecals {fuelDecalsCase with tripPermit := true} := by decide +kernel
inductive FuelInformationRecipient where
  | member | designee | boardContractor | board | other
  deriving DecidableEq, Repr, ToJson, FromJson
structure FuelInformationRequest where
  obtainedUnderChapter : Bool
  recipient : FuelInformationRecipient
  agreementAllowsRequestedPublication : Bool
  internationalOrInterstateCommerceFuelOrTaxData : Bool
  deriving Repr, ToJson, FromJson
def sharePactInformation (x : FuelInformationRequest) :=
  x.obtainedUnderChapter && [FuelInformationRecipient.member,.designee,.boardContractor].contains x.recipient
def mayDevelopFuelData (x : FuelInformationRequest) :=
  x.obtainedUnderChapter && (x.recipient == .member || x.recipient == .board) &&
    x.internationalOrInterstateCommerceFuelOrTaxData
def sharePactRows (src : String) (x : FuelInformationRequest) : Plan Effect :=
  ⟨src,[directRow (sharePactInformation x) "Board must make the requested chapter information available." ++
    directRow (sharePactInformation x && !x.agreementAllowsRequestedPublication) "Recipient must withhold this information from the public.",
    directRow (mayDevelopFuelData x) "Board or member jurisdiction may develop the specified data."]⟩
theorem pact_data_for_members :
    let x : FuelInformationRequest := ⟨true,.designee,false,true⟩
    sharePactInformation x ∧ !mayDevelopFuelData x ∧
    mayDevelopFuelData {x with recipient := .member} := by decide +kernel
end TaxLaw.StateProcedureLaw
