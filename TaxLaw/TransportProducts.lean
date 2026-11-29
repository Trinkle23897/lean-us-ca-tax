import TaxLaw.IndustrialProducts

namespace TaxLaw.Products
open Lean SourceReading California

/-- Disjoint aircraft uses. Eligible components/services are after
    the FAA and incorporation rules. Ground station excludes transport.
    Receipts mean annual lessor receipts in a leasing case. -/
inductive AirUse where
  | common (authorized relatedReceiptsExcluded rebutted : Bool) (netAnnual cost : Nat)
  | foreignGovernmentForUseOutside | nonresidentOnlyRemoval | other

def carrierPresumption (annual cost : Nat) := 5*annual ≤ cost && annual ≤ 50000
def usePlane (ground : Bool) : AirUse → Bool
  | .common authorized net shown r price => !ground && authorized && net &&
          (!carrierPresumption r price || shown)
  | .other => false
  | _ => true

structure AirSale where
  coveredAircraftOrIncorporationServices : Bool
  groundControlStation : Bool
  leaseOrForLease : Bool
  use : AirUse

def plane (x : AirSale) :=
  if x.leaseOrForLease then on "6366.1" (x.coveredAircraftOrIncorporationServices &&
      !x.groundControlStation && usePlane false x.use)
  else on "6366" ((x.coveredAircraftOrIncorporationServices || x.groundControlStation) &&
          usePlane x.groundControlStation x.use)

def airSale : Article "CA:6366" := ⟨rule plane "6366"⟩
def airLease : Article "CA:6366.1" := ⟨rule plane "6366.1"⟩

structure WaterSale where
  watercraftOrComponentOrCoveredServices : Bool
  leasedOrForLease : Bool
  interstateForeignForHire : Bool
  yearlyReceipts : Nat
  cost : Nat
  rebutTransport : Bool
  regularCommercialFishingOutsideStateWaters : Bool
  fishingReceipts : Nat
  rebutFishing : Bool
  haulingForHireToOffshoreVesselsPlatformsHours : Nat
  functionalHours : Nat

def water (x : WaterSale) :=
  let regular := !(10*x.yearlyReceipts ≤ x.cost && x.yearlyReceipts ≤ 25000) || x.rebutTransport
  let fish := x.regularCommercialFishingOutsideStateWaters && (x.fishingReceipts ≥ 20000 || x.rebutFishing)
  let offshore := x.functionalHours > 0 && x.haulingForHireToOffshoreVesselsPlatformsHours ≤ x.functionalHours &&
           5*x.haulingForHireToOffshoreVesselsPlatformsHours ≥ 4*x.functionalHours
  on (if x.leasedOrForLease then "6368.1" else "6368") (x.watercraftOrComponentOrCoveredServices &&
       (fish || (regular && x.interstateForeignForHire) || offshore))

def boat : Article "CA:6368" := ⟨rule water "6368"⟩
def leaseBoat : Article "CA:6368.1" := ⟨rule water "6368.1"⟩

theorem rebut_air :
    usePlane false (.common true true false 50000 300000) = false ∧
    usePlane false (.common true true true 50000 300000) = true ∧
    usePlane false (.common true true false 50001 300000) = true ∧
    usePlane true (.common true true true 50000 300000) = false := by decide +kernel

structure ExportedCar where
  newCar : Bool
  foreignResidentArrangedWithForeignAuthorizedDealerBeforeArrival : Bool
  inTransit6700_1 : Bool
  retailerDroveOrShippedToNonUSBeforeExpiry : Bool

def exportCar : Article "CA:6366.2" :=
  ⟨direct ExportedCar.newCar (fun s => s.inTransit6700_1 && s.retailerDroveOrShippedToNonUSBeforeExpiry &&
    s.foreignResidentArrangedWithForeignAuthorizedDealerBeforeArrival)⟩
def clean (year : Nat) (buyerAward grantForVehicle : Bool) :=
  on "6368.2" (2023 ≤ year && year < 2028 && buyerAward && grantForVehicle) (.specifiedRate 39375)
def cleanCars : Article "CA:6368.2" :=
  ⟨direct (fun _ : Nat × Bool × Bool => true) (fun x => clean x.1 x.2.1 x.2.2)⟩

structure Museum where
  significantSpaceFree : Bool
  freeHoursEachOpenMonth : Nat
  freeToSegment : Bool
  governmentOr23701dRegularlyOpen : Bool
def qualifiesMuseum (m : Museum) := m.significantSpaceFree || m.freeHoursEachOpenMonth ≥ 6 || m.freeToSegment

inductive Owner where
  | publicEntity | nonprofitGovernmentContract
  | nonprofit23701d (operatorQualified : Bool) (hours weeks : Nat)
  | donated (deliveredByRetailer writtenTitle eligibleDonee : Bool)
  | leased (bothEligibleNonprofits : Bool) (years : Nat)
def canBuy : Owner → Bool
  | .publicEntity | .nonprofitGovernmentContract => true
  | .nonprofit23701d op h w => op && h ≥ 20 && w ≥ 35
  | .donated a b c => a && b && c
  | .leased a years => a && years ≥ 35

inductive Permanent where
  | museum (m : Museum)
  | nonprofitLoans (qualifiedAndCharterMandatesNonprivateLoans : Bool)
      (valueLoaned collectionValue monthsInCaliforniaMuseumsInFirst36 : Nat)
  | governmentPublicArt (weeklyHours weeksOpen : Nat)

def housed : Permanent → Bool
  | .museum m => qualifiesMuseum m
  | .nonprofitLoans a lent total months =>
      a && total > 0 && lent ≤ total && 100*lent ≥ 85*total && months ≥ 24 && months ≤ 36
  | .governmentPublicArt h w => h ≥ 20 && w ≥ 35

def fineArt : Article "CA:6365" :=
  ⟨direct (fun x : Bool × Owner × Permanent => x.1)
    (fun x => (canBuy x.2.1 && housed x.2.2,"Maintain provenance, display and cost records"))⟩

structure Exhibit where
  site : Museum
  publicArtCollectionFree : Bool
  pieceOnlyForDisplay : Bool
  sanDiegoAirSpaceOrCaliforniaScience : Bool
  replacingPhysicalCalamityLossWithin3Years : Bool
  destroyedValue : Nat
  priorClaims : Nat
  purchase : Nat

def replacementArt (x : Exhibit) :=
  if (x.publicArtCollectionFree || (qualifiesMuseum x.site && x.site.governmentOr23701dRegularlyOpen)) &&
      x.pieceOnlyForDisplay && x.replacingPhysicalCalamityLossWithin3Years
  then min x.purchase (x.destroyedValue-x.priorClaims) else 0

def rebuildingGallery : Article "CA:6366.3" := ⟨direct (fun _ => true) replacementArt⟩
def scienceMuseum : Article "CA:6366.4" :=
  ⟨direct Exhibit.sanDiegoAirSpaceOrCaliforniaScience
     (fun x => qualifiesMuseum x.site && x.site.governmentOr23701dRegularlyOpen && x.pieceOnlyForDisplay)⟩

theorem art_cumulative (s : Exhibit) (withinBudget : s.priorClaims ≤ s.destroyedValue) :
    s.priorClaims + replacementArt s ≤ s.destroyedValue := by unfold replacementArt; split <;> omega

end TaxLaw.Products
