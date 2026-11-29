import TaxLaw.RetailChecks
import TaxLaw.SalesRefund
import TaxLaw.SalesAmendments

namespace TaxLaw.Shops
open SourceReading Lean Retail
def name (which : Nat) (caption : String) := direct (fun n : Nat => n == which) (fun _ => caption)
def statute : Article "CA:6001" := ⟨name 1 "Sales and Use Tax Law"⟩
def salesTerm : Article "CA:6003" := ⟨name 2 "sales tax"⟩
def useTerm : Article "CA:6004" := ⟨name 3 "use tax"⟩
def platformTerm : Article "CA:6040" := ⟨name 6040 "Marketplace Facilitator Act"⟩
def beginning : Article "CA:6049.5" :=
  ⟨direct (fun v : Date × Bool => v.1.stamp ≥ 20191001)
    (fun (_,canOperateDespiteOtherInvalidity) => canOperateDespiteOtherInvalidity)⟩
def marketRole : Article "CA:6041" := ⟨direct (fun _ : Marketplace => true) facilitator⟩
def noPart : Article "CA:6041.1" :=
  ⟨direct Marketplace.merelyAdvertisesAndRefers (fun _ => false)⟩
def pickup : Article "CA:6041.5" := ⟨direct (fun _ : DeliveryNetwork => true) excludedNetwork⟩
structure CarBroker where
  throughControlledOnlineForConsideration : Bool
  passengerVehicleLeaseContinuingSalePurchase : Bool
  registeredPublicRentalBusiness : Bool
  related267 : Bool
def isRentalException (q : CarBroker) :=
  q.throughControlledOnlineForConsideration && q.passengerVehicleLeaseContinuingSalePurchase &&
    q.registeredPublicRentalBusiness && !q.related267
def rentalBroker : Article "CA:6041.6" :=
  ⟨direct isRentalException (fun _ => "not a facilitator for these rentals and optional accessories")⟩

inductive Charge where
  | acidBattery | lumber | electronics | tire | otherPart30 | part21_1 | other
  deriving DecidableEq
def withinFee (t : Charge) := t != .part21_1 && t != .other
def definition : Article "CA:6041.2" :=
  ⟨direct (fun _ : Bool × Charge => true) (fun (federal267b,t) => (federal267b,withinFee t))⟩
def engaged (m : Marketplace) := facilitator m &&
  (m.registeredOrRequiredIndependently || stateNexus m.nexus || m.nexus.registeredVoluntarily)
def testFacilitated : Article "CA:6042" :=
  ⟨direct facilitator (fun m => (m.nexus.stateDeliveries.beforeThisSale.sum,true,"seller, retailer and dealer for registration test"))⟩
def salesByPlatform : Article "CA:6043" :=
  ⟨direct engaged (fun m => marketplaceRetailer m)⟩
def chargeByPlatform : Article "CA:6043.1" :=
  ⟨direct (fun q : Marketplace × Charge × Bool => facilitator q.1 && withinFee q.2.1 && q.2.2)
     (fun q => !relieved q.1)⟩
def volumeTest : Article "CA:6044" :=
  ⟨direct (fun _ : Years => true) (fun y => (y.prior.sum,y.beforeThisSale.sum,reaches y))⟩
def register : Article "CA:6045" :=
  ⟨direct (fun q : Bool × Bool × Bool => q.1 && !q.2.1 && q.2.2)
    (fun _ => "seller registers for own retail sales outside registered platform where required")⟩
def transferDuty : Article "CA:6046" :=
  ⟨direct (fun m => facilitator m && relieved m)
      (fun _ => "facilitator relieved; marketplace seller is retailer")⟩

def percent (d : Date) :=
  if d.stamp < 20191001 then 0 else if d.year ≤ 2020 then 7
  else if d.year == 2021 then 5 else if d.year == 2022 then 3 else 0
structure PlatformError where
  whenMade : Date
  otherUnrelatedSeller : Bool
  satisfactoryGoodFaithNotSourcing : Bool
  eligibleTaxAndFeeCentsAllUnrelated : Nat
  reliefAlreadyGranted : Nat
  uncollectedCents : Nat
  collectedUnremittedCents : Nat
def possible (q : PlatformError) :=
  if q.otherUnrelatedSeller && q.satisfactoryGoodFaithNotSourcing then
    min q.uncollectedCents (percent q.whenMade*q.eligibleTaxAndFeeCentsAllUnrelated/100 - q.reliefAlreadyGranted)
  else 0
def cappedRelief : Article "CA:6047" :=
  ⟨direct (fun t : PlatformError => t.whenMade.valid) (fun q =>
    (possible q,possible q,q.collectedUnremittedCents+q.uncollectedCents-possible q))⟩
theorem expired_relief (p : PlatformError) (ended : p.whenMade.year ≥ 2023) :
    possible p = 0 := by
  have h : percent p.whenMade = 0 := by unfold percent; grind
  simp [possible,h]
theorem not_collected (q : PlatformError) :
    possible q ≤ q.uncollectedCents ∧
    q.collectedUnremittedCents ≤ q.collectedUnremittedCents+q.uncollectedCents-possible q := by
  unfold possible; split <;> omega
end TaxLaw.Shops
