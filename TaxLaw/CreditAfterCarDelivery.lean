import TaxLaw.ReadingEveryParagraph
import TaxLaw.TractionBatteryStandards
import TaxLaw.TaxProcedureDecisions
namespace TaxLaw.HouseholdCreditsLaw
open TaxLaw.CodeConstructionLaw (Norm clause Judgment judge three_judgments Plan sentence Judgments decidePlan coveredRows readPlan right_section_only claimAt decision_at every_effect_iff every_paragraph_answered Interpretation interpretationOf CoversSource every_answer_on_record)
open Lean
open TaxLaw.ReturnsAndCollectionLaw (resolve permits Resolution casesFor resolve_by_cases prescribed_effect)
open California (Date)

structure PreviousCar where
  vehicle : VehicleSpecifications
  pricing : DealerPrices
  modelYear : Nat
  originalUseBySomeoneElse : Bool
  firstTransferSince20220816Confirmed : Bool
  dependent151 : Bool
  otherSalesWithAllowed25E : List Date
  deriving ToJson,FromJson,Repr

def precedingThreeYears (sale prior : Date) :=
  prior.stamp ≤ sale.stamp && sale.stamp < prior.stamp+30000
def priorSaleBars (q : PreviousCar) (timeOfSale : Date) :=
  q.otherSalesWithAllowed25E.any (precedingThreeYears timeOfSale)
def certifiedSale (seller : SellerInformation) (old : PreviousCar) :=
  licensed seller.license && old.firstTransferSince20220816Confirmed && usedSalePrice old.pricing≤2500000

def eligibleBuyerE (p : VehicleBuyer) (old : PreviousCar) (sale : Date) :=
  p.individual && p.forUseOrForNewCarLease && !p.buyingToResell &&
    !old.dependent151 && !priorSaleBars old sale
def previouslyQualified (s : SellerInformation) (d : PersonalCredit.CarDates) (old : PreviousCar) :=
  let x := old.vehicle
  let eligible := (plugVehicle x || (roadVehicle x && x.ratedPounds<14000 && poweredByCell x))
  eligible && old.modelYear+2 ≤ (acquired d).year && old.originalUseBySomeoneElse && certifiedSale s old

def personalUsedGrant (old : PreviousCar) :=
   min 4000 ((usedSalePrice old.pricing*3+500)/1000)

structure Receipt8936 where
  dates : PersonalCredit.CarDates
  seller : SellerInformation
  owner : VehicleBuyer
  deriving Repr,ToJson,FromJson

def buyerMAGI (x : Receipt8936) (factory : Bool) :=
  incomeYear factory x.owner.current || incomeYear factory x.owner.previous
def vinFiled (q : VehicleBuyer) :=
  q.returnIncludesVIN || q.transfer.any (·.sentVINToSecretary)

def purchaserCredit (s : Receipt8936) (x : VehicleSpecifications)
    (factory : Bool) (tentative : Nat) : Option CarPayment := do
  let d := s.dates
  let p := s.owner
  -- §179 cost apportionment and nonindividual/pass-through limitations
  -- require entity-specific facts beyond this individual return.
  if !carChronology d || x.ratedPounds=0 || p.businessBasisPoints>10000 ||
      p.selected179Expense || (factory && !p.individual) then none
  let next ← disposition8936 d.delivery p.disposition
  let met := acquisitionWindow d && p.forUseOrForNewCarLease && !p.buyingToResell &&
      p.singleClaimForVIN && !p.abroad50b1 && x.compliantEmissionsAndApplicableStateRules &&
      x.compliesWithFederalSafety && reports8936 factory s.seller && vinFiled p
  let grant := if met then tentative else 0
  if p.transfer.isSome && (grant == 0 || (acquired d).year<2024 ||
      !validElection factory grant p s.seller) then none
  return assignCar p factory grant (buyerMAGI s factory) next

def usedGrant (s : Receipt8936) (old : PreviousCar) : Option CarPayment := do
  if old.otherSalesWithAllowed25E.any (!·.valid) ||
    old.pricing.acceptedDealerOrMakerIncentivesCents>old.pricing.negotiatedCents+old.pricing.deliveryAndDealerFeesCents
      then none
  let good := eligibleBuyerE s.owner old s.dates.delivery && previouslyQualified s.seller s.dates old
  purchaserCredit s old.vehicle false (if good then personalUsedGrant old else 0)

def assemblyGrant (s : Receipt8936) (q : FactoryReport) : Option CarPayment := do
  let grant ← newCarGrant s.dates.delivery q
  purchaserCredit s q.factory true grant

def firstUsed : PreviousCar := ⟨batteryVehicle,pricedCar,2023,true,true,false,[]⟩
def handover (transfer : Bool) : Receipt8936 :=
  let person := wageBuyer 100000 75000
  let client := {person with transfer:=if transfer then some (transferToSeller 4000) else none}
  ⟨(PersonalCredit.evExample true).vehicle.dates,dealerSeller false,client⟩

def factoryOrder (delay : Bool) : Receipt8936 :=
   let vehicle := (PersonalCredit.evExample true).vehicle
   let receive : Date := if delay then ⟨2026,1,1⟩ else ⟨2025,12,31⟩
   ⟨{vehicle.dates with delivery:=receive},dealerSeller true,wageBuyer 115000 120000⟩

def soldAgain (returned : Bool) : Receipt8936 :=
  let sale := handover true
  let back : Date := ⟨2025,12,15⟩
  let event : EventFollowingSale := if returned then .returned back else .resold back
  {sale with owner:={sale.owner with disposition:=event}}

theorem distinguish_unwind :
   (usedGrant (soldAgain true) firstUsed).map (fun r => (r.dealerExcessPlusAdditionCents,r.purchaserRecapture))=
     some (400000,0) ∧
   (usedGrant (soldAgain false) firstUsed).map (fun r => (r.dealerExcessPlusAdditionCents,r.purchaserRecapture))=
     some (0,4000) := by decide +kernel

theorem year_controls_supply_chain :
  (assemblyGrant (factoryOrder false) madeAtThreshold).map (·.determinedVehicleCredit) = some 7500 ∧
  (assemblyGrant (factoryOrder true) madeAtThreshold).map (·.determinedVehicleCredit) = some 3750 :=
  by decide +kernel

theorem cents_on_final_contract :
  (usedGrant (handover false) firstUsed).map (·.determinedVehicleCredit) = some 4000 ∧
  (usedGrant (handover false) {firstUsed with pricing:={pricedCar with deliveryAndDealerFeesCents:=10001}}).map
     (·.determinedVehicleCredit) = some 0 := by decide +kernel
end TaxLaw.HouseholdCreditsLaw
