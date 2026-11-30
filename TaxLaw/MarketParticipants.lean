import TaxLaw.BoardAndAccord
import TaxLaw.PlatformAct
namespace TaxLaw.RetailTransactionsLaw
open Lean
deriving instance Repr,ToJson,FromJson for Shops.Charge, Shops.CarBroker
open Retail

/-- Channels and tasks include indirect activity through related persons.
    The development channel is limited to the nexus in §6041(b)(1)(D).
    Election means a valid election accepted and retained under the regulation. -/
structure Platform where
   facts : Marketplace
   tangibleForDeliveryInCA : Bool
   rental : Option Shops.CarBroker
   deriving Repr,ToJson,FromJson

def marketContract (s : Platform) :=
    s.tangibleForDeliveryInCA && s.facts.agreementForConsideration &&
    s.facts.operatedBySelfOrRelated && !s.facts.channels.isEmpty && !s.facts.tasks.isEmpty

def excludedSale (s : Platform) :=
   s.facts.merelyAdvertisesAndRefers || s.facts.delivery.any excludedNetwork ||
      s.rental.any Shops.isRentalException

def coveredPlatform (s : Platform) :=
   s.tangibleForDeliveryInCA && facilitator s.facts && !s.rental.any Shops.isRentalException

theorem market_has_two_activities (s : Platform) (v : Bool) :
   some (coveredPlatform s)=some v ↔
     (v ↔ s.tangibleForDeliveryInCA ∧ s.facts.agreementForConsideration ∧
       s.facts.operatedBySelfOrRelated ∧ s.facts.channels≠[] ∧ s.facts.tasks≠[] ∧
       ¬excludedSale s) := by
   simp [coveredPlatform,excludedSale,facilitator];grind

structure Advertiser where
   advertisesPersonalProperty : Bool
   refersPurchasersForCompletionOfSale : Bool
   participatesFurther : Bool
   deriving Repr,ToJson,FromJson

def onlyReferral (x : Advertiser) :=
   x.advertisesPersonalProperty && x.refersPurchasersForCompletionOfSale && !x.participatesFurther

theorem advertising_alone (x : Advertiser) (v : Bool) :
    some (onlyReferral x)=some v ↔
      (v ↔ x.advertisesPersonalProperty ∧ x.refersPurchasersForCompletionOfSale ∧ ¬x.participatesFurther) := by
    simp [onlyReferral];grind

theorem delivery_radius_and_election (q : DeliveryNetwork) (v : Bool) :
   some (excludedNetwork q)=some v ↔
     (v ↔ q.onlineLocalPickup ∧ q.localUnrelatedMerchant ∧ q.neitherFreightMailNorPosted ∧
       q.distanceFeet≤396000 ∧ ¬q.election) := by simp [excludedNetwork];grind

theorem only_unrelated_rental (q : Shops.CarBroker) (v : Bool) :
   some (Shops.isRentalException q)=some v ↔
     (v ↔ q.throughControlledOnlineForConsideration ∧ q.passengerVehicleLeaseContinuingSalePurchase ∧
       q.registeredPublicRentalBusiness ∧ ¬q.related267) := by
   simp [Shops.isRentalException];grind

/-- Other Part 30 fees require an established statutory basis.
    Use the June 27, 2025 wording for electronic waste charges. -/
structure FeeScope where
   eventDay : California.Date
   fee : Shops.Charge
   relatedUnder267bAndRegulations : Bool
   deriving Repr,ToJson,FromJson

def charges (q : FeeScope) :=
   if q.eventDay.valid2025 && q.eventDay.stamp≥20250627 then
     some (q.relatedUnder267bAndRegulations,Shops.withinFee q.fee)
   else none

theorem cross_reference_and_fees (q : FeeScope) (v : Bool × Bool) :
    charges q=some v ↔ q.eventDay.valid2025 ∧ q.eventDay.stamp≥20250627 ∧
      v.1=q.relatedUnder267bAndRegulations ∧
      (v.2 ↔ q.fee≠.part21_1 ∧ q.fee≠.other) := by
   cases v; simp [charges,Shops.withinFee];grind

def app : Platform := ⟨Cases.market,true,none⟩
def radius (feet : Nat) (elect : Bool) : DeliveryNetwork := ⟨true,true,true,feet,elect⟩

theorem election_only_removes_one_bar (s : Platform) (x : DeliveryNetwork) :
   coveredPlatform {s with facts:={s.facts with delivery:=some {x with election:=true}}} ↔
   marketContract s ∧ ¬s.facts.merelyAdvertisesAndRefers ∧ ¬s.rental.any Shops.isRentalException := by
   simp [coveredPlatform,marketContract,facilitator,excludedNetwork];grind
end TaxLaw.RetailTransactionsLaw
