import TaxLaw.ManufacturedHomeValues

namespace TaxLaw.StateProcedureLaw
open Lean CodeConstructionLaw
open California (Date)
structure RetailNonregistration where
  knowinglyFailedForPurposeOfEvasion : Bool
  validPermitFirstObtained : Option Date
  firstReturnDue : Date
  monthsAsInStateSellerWithoutPermit : Nat
  measureForThatPeriod : Nat
  taxDueForThatPeriod : Nat
  vehicleVesselAircraftTaxSubject6485_1Or6514_1 : Nat
  deriving Repr, ToJson, FromJson
def missingRetailPermit (x : RetailNonregistration) :=
  x.knowinglyFailedForPurposeOfEvasion && x.firstReturnDue.valid &&
    x.validPermitFirstObtained.all (fun t => t.valid && t.stamp ≥ x.firstReturnDue.stamp)
def permitPenaltyBase (x : RetailNonregistration) :=
  if missingRetailPermit x && x.monthsAsInStateSellerWithoutPermit > 0 &&
     x.measureForThatPeriod > 100000*x.monthsAsInStateSellerWithoutPermit
  then x.taxDueForThatPeriod - x.vehicleVesselAircraftTaxSubject6485_1Or6514_1 else 0
def permitPenaltyRows (src : String) (x : RetailNonregistration) : Plan RegionalEffect :=
  let known := x.monthsAsInStateSellerWithoutPermit > 0 && x.firstReturnDue.valid &&
    x.validPermitFirstObtained.all Date.valid && x.vehicleVesselAircraftTaxSubject6485_1Or6514_1 ≤ x.taxDueForThatPeriod
  let base := permitPenaltyBase x
  ⟨src,[measured (known && missingRetailPermit x) ((base : Rat)/2) ++
      seek (!known) "Verify permit date, untaxed period and overlapping penalties.",
    regionalRow (known && x.measureForThatPeriod ≤ 100000*x.monthsAsInStateSellerWithoutPermit)
      "Monthly measure falls under small-sale exception.",
    regionalRow known "Overlapping vehicle, vessel or aircraft tax excluded." ++
      regionalAmount known x.vehicleVesselAircraftTaxSubject6485_1Or6514_1]⟩

inductive RecordConduct where
  | sold | purchased | installed | transferred | possessed | used
  deriving DecidableEq, Repr, ToJson, FromJson
structure SuppressionEvidence where
  inState : Bool
  softwareFalsifiesElectronicRetailRegisterOrPOSRecords : Bool
  registerElectronicallyRecordsOrProcessesRetailTransactions : Bool
  embeddedOptionWithStatutoryRecordManipulationCapability : Bool
  acts : List RecordConduct
  intentToEvadeDetermination : Bool
  commercialGain : Bool
  knowsSolePurposeIsEvasion : Bool
  corporationPossessesSolelyToDevelopCountermeasures : Bool
  quantitySoldInstalledTransferredOrPossessed : Nat
  resultingTaxAdditionsAndInterest : Nat
  deriving Repr, ToJson, FromJson
def embeddedSuppression (p : SuppressionEvidence) :=
  p.registerElectronicallyRecordsOrProcessesRetailTransactions && p.embeddedOptionWithStatutoryRecordManipulationCapability
def suppressionItem (p : SuppressionEvidence) :=
  embeddedSuppression p || p.softwareFalsifiesElectronicRetailRegisterOrPOSRecords
def suppressedMisdemeanor (p : SuppressionEvidence) :=
  suppressionItem p && p.inState && p.intentToEvadeDetermination &&
    p.acts.any (fun a => [RecordConduct.purchased,.installed,.used].contains a)
def commercialSuppression (p : SuppressionEvidence) :=
  suppressionItem p && p.inState && p.commercialGain && p.knowsSolePurposeIsEvasion &&
    p.acts.any (· != .used) && !p.corporationPossessesSolelyToDevelopCountermeasures
def suppressionFine (p : SuppressionEvidence) : Option Nat :=
  if !commercialSuppression p || p.quantitySoldInstalledTransferredOrPossessed == 0 then none
  else some (if p.quantitySoldInstalledTransferredOrPossessed ≤ 3 then 500000 else 1000000)
def retailSuppressionRows (src : String) (p : SuppressionEvidence) : Plan RegionalEffect :=
  let protection := p.corporationPossessesSolelyToDevelopCountermeasures
  let liable := suppressionItem p && p.acts.contains .used && !protection
  let offence := commercialSuppression p
  let fine := suppressionFine p
  let ceiling := fun n => regionalRow (fine == some n) "Fine ceiling." ++ regionalAmount (fine == some n) n
  ⟨src,[regionalRow (suppressedMisdemeanor p) "Misdemeanor.",
    regionalRow offence "Fine or up to one year in county jail, or 16, 24 or 36 months under Penal Code §1170(h), or fine and imprisonment." ++
      regionalRow liable "Liable for resulting taxes, interest and penalties." ++ regionalAmount liable p.resultingTaxAdditionsAndInterest ++
      seek (offence && fine.isNone) "Check §7153.6(b)(2) quantities. Purchase alone is absent from its listed acts.",
    ceiling 500000,ceiling 1000000,regionalRow protection "Corporate anti-evasion development exception to subdivision (b).",
    regionalRow true "Apply statutory item and data definitions.",
    regionalRow p.softwareFalsifiesElectronicRetailRegisterOrPOSRecords "Covered sales suppression device.",
    regionalRow p.registerElectronicallyRecordsOrProcessesRetailTransactions "Electronic cash register.",
    regionalRow (embeddedSuppression p) "Covered embedded option.",
    regionalRow true "Transaction data include items, prices, taxability, segregated tax, tender, change, time, date, vendor and receipt identifiers.",
    regionalRow true "Other prosecution remains available."]⟩
def missingRetailLicense (base : Nat) : RetailNonregistration :=
  ⟨true,some ⟨2025,1,31⟩,⟨2025,1,31⟩,3,base,40000,30000⟩
def salesRecordEvidence (n : Nat) : SuppressionEvidence :=
  ⟨true,true,true,false,[.sold],false,true,true,false,n,0⟩
theorem permit_overlap_and_record_count :
    permitPenaltyBase (missingRetailLicense 300000) = 0 ∧ permitPenaltyBase (missingRetailLicense 300001) = 10000 ∧
    suppressionFine (salesRecordEvidence 3) = some 500000 ∧ suppressionFine (salesRecordEvidence 4) = some 1000000 := by decide +kernel
end TaxLaw.StateProcedureLaw
