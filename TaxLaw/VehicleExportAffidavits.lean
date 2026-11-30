import TaxLaw.TaxableRemainder
import TaxLaw.FleetDelivery
namespace TaxLaw.SaleExemptionsLaw
open Lean
open Shops
inductive DeliveryLaw where
 | plant | interimDealer | successorDealer
 deriving DecidableEq

def currentForm (a : DeliveryLaw) (s : ExportTruck) :=
 match a with
 | .plant => true
 | .interimDealer => 20231008 ≤ s.delivered.stamp && s.delivered.year < 2029
 | .successorDealer => s.delivered.year ≥ 2029

def completeTruck (s : ExportTruck) := s.delivered.valid && s.movedOut.valid &&
   s.movedOut.stamp≥s.delivered.stamp && (!s.permanentTrailerPlate || s.kind == .trailerOrSemi) &&
   (!s.movedFromLocalManufacturerAfterDeliveryThere || s.deliveredHereManufacturerOrDealer)

def dealerPapers (s : ExportTruck) (after : Bool) :=
 s.specifiedDealerAndExclusiveUseAffidavit &&
 ((s.evidenceOutsideRegistration && s.evidenceOutsideLicense) ||
   (s.evidenceDOTOrUnified && s.exclusivelyInterstateOrForeign &&
      (s.permanentTrailerPlate || (!after && s.approvedInternationalRegistration))))

def dealerTruck (s : ExportTruck) (after : Bool) :=
 s.unladenPounds ≥ 6000 && s.deliveredHereManufacturerOrDealer &&
   (if after then s.kind == .trailerOrSemi && !s.usedNotRemanufactured
    else s.kind == .trailerOrSemi || s.kind == .truck)

def recorded (a : DeliveryLaw) (s : ExportTruck) :=
 if a == .plant then atPlant s else approvedExport s (a == .successorDealer)

inductive TruckExclusion where
 | denied | partOne | includingLocalAndDistrict
 deriving Repr,ToJson,DecidableEq

def truckAtDelivery (a : DeliveryLaw) (s : ExportTruck) :=
 if completeTruck s && currentForm a s
 then some (if recorded a s then
             if a == .plant then TruckExclusion.partOne else .includingLocalAndDistrict
            else .denied) else none

theorem manufacturer_or_dealer (a : DeliveryLaw) (s : ExportTruck) :
 recorded a s ↔
 ((a = .plant ∧ s.movedFromLocalManufacturerAfterDeliveryThere ∧ ¬s.usedNotRemanufactured ∧
   (s.kind = .coach ∨ s.kind = .dolly ∨ s.unladenPounds≥6000) ∧
   s.nonresidentOutsideDealerOutsideUseWithAffidavit ∧ s.evidenceOutsideRegistration ∧ outBy 30 s) ∨
  (a≠.plant ∧ dealerTruck s (a == .successorDealer) ∧ dealerPapers s (a == .successorDealer) ∧
   outBy (if s.madeHere then 75 else 30) s)) := by
 cases a <;> simp [recorded,atPlant,approvedExport,dealerTruck,dealerPapers,maximumDays] <;> grind

theorem truck_versions (a : DeliveryLaw) (s : ExportTruck) (r : TruckExclusion) :
 truckAtDelivery a s=some r ↔
 completeTruck s ∧ currentForm a s ∧
    ((r = .denied ∧ ¬recorded a s) ∨
     (recorded a s ∧ ((r = .partOne ∧ a = .plant) ∨ (r = .includingLocalAndDistrict ∧ a≠.plant)))) := by
 simp [truckAtDelivery];grind

def prescribedForm (provision : String) := provision == "6388" || provision == "6388.5"

theorem board_prepares_affidavit (k : String) (v : Bool) :
 some (prescribedForm k)=some v ↔ (v ↔ k="6388" ∨ k="6388.5") := by
 simp [prescribedForm];grind

def oldPlant : ExportTruck :=
 {outgoing true 30 with
   usedNotRemanufactured:=false,
   movedFromLocalManufacturerAfterDeliveryThere:=true,nonresidentOutsideDealerOutsideUseWithAffidavit:=true,
   evidenceOutsideRegistration:=true}

def laterLoad (used : Bool) : ExportTruck :=
 {outgoing true 30 with
    delivered:=⟨2029,1,1⟩,movedOut:=⟨2029,1,31⟩,kind:=.trailerOrSemi,
    usedNotRemanufactured:=used,permanentTrailerPlate:=true,approvedInternationalRegistration:=false}

theorem dealer_succession :
 truckAtDelivery .interimDealer (laterLoad true)=none ∧
 truckAtDelivery .successorDealer (laterLoad true)=some .denied ∧
 truckAtDelivery .successorDealer (laterLoad false)=some .includingLocalAndDistrict := by decide +kernel
end TaxLaw.SaleExemptionsLaw
