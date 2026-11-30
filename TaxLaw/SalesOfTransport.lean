import TaxLaw.DieselAtRetail
import TaxLaw.VehicleFlow
namespace TaxLaw.RetailTransactionsLaw
open Lean
open Transport

inductive LabelAction where
 | installEmissions (authorizedManufacturer : Bool) (manufacturerAuthorizedInstaller : Bool)
 | removeAlterDefaceObscureDestroy (emissionsOrRequiredOnCertifiedVehicle : Bool)
 | other
 deriving Repr, ToJson, FromJson

structure LabelOffense where
 maximumFineDollars : Nat
 maximumCountyJailYears : Nat
 eitherOrBoth : Bool
 deriving Repr, ToJson, DecidableEq

def forbidden : LabelAction → Bool
 | .installEmissions manufacturer authorized => !(manufacturer || authorized)
 | .removeAlterDefaceObscureDestroy specified => specified
 | .other => false

def misdemeanor (act : LabelAction) : Option LabelOffense :=
 if forbidden act then some ⟨5000,1,true⟩ else none

theorem misdemeanor_conditions (act : LabelAction) (v : Option LabelOffense) :
    some (misdemeanor act) = some v ↔ v =
      (match act with
       | .installEmissions false false | .removeAlterDefaceObscureDestroy true => some ⟨5000,1,true⟩
       | _ => none) := by
 cases act with
 | installEmissions a b => cases a <;> cases b <;> simp [misdemeanor, forbidden, eq_comm]
 | removeAlterDefaceObscureDestroy a => cases a <;> simp [misdemeanor, forbidden, eq_comm]
 | other => simp [misdemeanor, forbidden, eq_comm]

deriving instance Repr, ToJson, FromJson for Transport.Scope, Transport.Flight, Transport.LeaseEnd, Transport.Mobile

def governs (f : Transport.Scope) := f.construingChapter && !f.contextOtherwiseRequires

theorem chapter_definitions (x : Transport.Scope) (b : Bool) :
 some (governs x) = some b ↔ (b ↔ x.construingChapter ∧ ¬x.contextOtherwiseRequires) := by
 simp [governs];grind

structure VehicleStatus where
 vehicleCode670 : Bool
 offHighwaySubjectToIdentification : Bool
 deriving Repr, ToJson, FromJson

def isVehicle (v : VehicleStatus) := v.vehicleCode670 || v.offHighwaySubjectToIdentification

theorem vehicle_includes_off_highway (x : VehicleStatus) (v : Bool) :
 some (isVehicle x) = some v ↔ (v ↔ x.vehicleCode670 ∨ x.offHighwaySubjectToIdentification) := by
 simp [isVehicle];grind

def isAircraft (f : Flight) := f.designedForPoweredAirNavigation && !f.rocketOrMissile

theorem flight_scope (x : Flight) (v : Bool) :
 some (isAircraft x) = some v ↔ (v ↔ x.designedForPoweredAirNavigation ∧ ¬ x.rocketOrMissile) := by
 simp [isAircraft];grind

theorem water_class_and_components (x : Watercraft) (v : Bool × Bool) :
 some (waterResult x) = some v ↔
   (v.1 ↔ x.designedForWaterNavigation ∧ ¬x.seaplane ∧ ¬x.permanentlyFixedMechanicallyControlledCourse ∧
    ¬x.oarsOrPaddlesOnlyByDesign ∧ (x.sailType → x.lengthInches > 96)) ∧
   (v.2 ↔ v.1 ∧ x.componentSoldWithIt) := by
 cases v
 simp [waterResult,excepted];grind

def transferRetailer (t : Transaction) : Option Retailer :=
 if t.retail && listed t.asset then some (who t) else none

theorem selling_party (x : Transaction) (v : Option Retailer) :
 some (transferRetailer x) = some v ↔
   (if x.retail ∧ listed x.asset then v = some
     (if land x.asset ∧ ¬x.lease ∧ x.throughLicensedDealerWhoGaveNotice then .dealerMustHoldPermitAndRemit else .seller)
    else v=none) := by
 simp [transferRetailer,who,byDealer];grind

theorem lessee_presumption (x : LeaseEnd) (v : Bool × Bool) :
 some (Transport.resale x) = some v ↔
   (v.1 ↔ x.acquiredFromLessor372AtEnd ∧ x.titleAndRegistrationTransferred ∧
            x.daysToThirdParty ≤ 10 ∧ ¬x.contraryEvidence) ∧ v.2=false := by
 cases v
 simp [Transport.resale,swift];grind

/-- The guide must be approved by Board regulation. This computes the
§6276.1 expression only under a separate finding of §6276 authority. -/
def guideValuation (m : Mobile) : Option Nat :=
 if m.appliesFor6276 && m.separateEscrowIncluded ≤ m.totalContract then
   if m.used18014 then usedPrice m else some (actual m)
 else none

theorem sale_or_guide (x : Mobile) (v : Nat) :
 guideValuation x = some v ↔ x.appliesFor6276 ∧ x.separateEscrowIncluded ≤ x.totalContract ∧
  ((¬x.used18014 ∧ v=actual x) ∨
   (x.used18014 ∧ ∃ guide,
      (x.approvedModelValue=some guide ∨
       (x.approvedModelValue=none ∧ x.approvedHighestAgeSize=some guide)) ∧
      (x.approvedModelValue.isSome → actual x < guide → x.documentedActual) ∧
      v = min guide (actual x))) := by
 cases g : x.approvedModelValue <;> cases f : x.approvedHighestAgeSize <;>
   simp [guideValuation,usedPrice,g,f] <;> grind

def sailCraft (inches : Nat) : Watercraft := ⟨true,false,false,false,true,inches,true⟩

def guideExample : Mobile := ⟨true,true,9500000,50000,none,some 12000000,false⟩

def privateVehicle := (VehicleFlow.car 18).related.sale
def dealerTransfer := {privateVehicle with throughLicensedDealerWhoGaveNotice := true}
end TaxLaw.RetailTransactionsLaw
