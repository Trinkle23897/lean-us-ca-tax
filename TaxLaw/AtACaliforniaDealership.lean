import TaxLaw.ReadingEveryParagraph
import TaxLaw.AssistanceForVehicleBuyer
import TaxLaw.CleanVehicleGrant
import TaxLaw.TaxProcedureDecisions
namespace TaxLaw.HouseholdCreditsLaw
open TaxLaw.CodeConstructionLaw (Norm clause Judgment judge three_judgments Plan sentence Judgments decidePlan coveredRows readPlan right_section_only claimAt decision_at every_effect_iff every_paragraph_answered Interpretation interpretationOf CoversSource every_answer_on_record)
open Lean
open TaxLaw.ReturnsAndCollectionLaw (resolve permits Resolution casesFor resolve_by_cases prescribed_effect)
open California (ppm)
open SaleExemptionsLaw (CleanOrder cleanBuyer)

-- A single, age-35 wage earner, one private-use vehicle and no other
-- income or credit elections. Date and place apply to an in-state taxable
-- dealer sale. Separately listed governmental fees are excluded. All
-- delivery and dealer charges in this path are taxable for state purposes.
structure CaliforniaAutoSale where
  request : VehicleQuestion
  invoiceForNewVehicle : Option DealerPrices
  thirdPartyReimbursementWithinIncentivesCents : Nat
  verifiedTaxDistrict : California.Sales.Location
  grantToThisPersonCC4A : Bool
  approvalOnThisVehicle : Bool
  taxableLocalDeliveryAndSingleWageHouseholdVerified : Bool
  deriving Repr,ToJson,FromJson

def taxableAutoReceipts (bill : DealerPrices) (assigned : Nat) :=
  usedSalePrice bill + assigned

def stateCarRate (place : California.Sales.Location) (cc : CleanOrder) : Option Nat := do
  let usual ← California.Sales.locationRate cc.date place
  let grant ← cleanBuyer cc
  match grant with
  | .noGrant => some usual
  | .specifiedRate points => some (usual-points)
  | _ => none

structure CarAndIncomeTax where
  contractForFederalLimitCents : Nat
  californiaGrossCents : Nat
  caRatePPM : Nat
  salesTaxCents : Nat
  credit : CarPayment
  usIncomeTax : Int
  caIncomeTax : Int
  incomePlusSalesTaxCents : Int
  deriving Repr,ToJson,DecidableEq

def calculateCar (x : CaliforniaAutoSale) : Option CarAndIncomeTax := do
  let (receipt,price) ← match x.request,x.invoiceForNewVehicle with
    | .drivenPreviously s old,none => some (s,old.pricing)
    | .factorySale s _ _,some invoice => some (s,invoice)
    | _,_ => none
  let date := receipt.dates.delivery
  let base := receipt.owner
  let w := base.current.income.agi
  let rebate := x.thirdPartyReimbursementWithinIncentivesCents
  if !x.taxableLocalDeliveryAndSingleWageHouseholdVerified || base.current.status  !=  .single ||
      w<0 || base.current.income.withExclusions  !=  w || !base.individual || base.disposition  !=  .retained ||
      base.businessBasisPoints  !=  0 || !licensed receipt.seller.license || base.buyingToResell ||
      !base.forUseOrForNewCarLease || base.abroad50b1 || date.year  !=  2025 ||
      price.acceptedDealerOrMakerIncentivesCents > price.negotiatedCents+price.deliveryAndDealerFeesCents ||
      rebate>price.acceptedDealerOrMakerIncentivesCents then none
  let stateRate ← stateCarRate x.verifiedTaxDistrict ⟨date,x.grantToThisPersonCC4A,x.approvalOnThisVehicle⟩
  let t ← (Personal.calculate (PersonalCredit.wageOnly w.toNat)).toOption
  let ready := {receipt with owner:={base with nonrefundableRoom:=t.federal.line.incomeTaxAfterCredits.toNat}}
  let (federalBase,credit) ← match x.request with
    | .drivenPreviously _ car => (usedGrant ready car).map fun q => (usedSalePrice price,q)
    | .factorySale _ model _ => (assemblyGrant ready model).map fun q => (model.stickerCents,q)
  let value := taxableAutoReceipts price rebate
  let tax := ppm value stateRate
  let us := t.federal.line.netTax-credit.nonrefundableApplied+credit.purchaserRecapture
  return ⟨federalBase,value,stateRate,tax,credit,us,t.california.netTax,(us+t.california.netTax)*100+tax⟩

def atClosing (key : String) (s : CaliforniaAutoSale) : Option (Resolution CarAndIncomeTax) :=
  let label := match s.request with | .factorySale .. => "US:30D" | .drivenPreviously .. => "US:25E"
  if key==label then (calculateCar s).map (fun y => .onlyWhen true y y) else none

def receiveRebate (fromManufacturer cc4 : Bool) : CaliforniaAutoSale :=
  let contra := {handover true with owner := {(handover true).owner with current:=⟨.single,⟨39000,0,0,0⟩⟩}}
  let invoice : DealerPrices := ⟨2595000,5000,100000,0,700000⟩
  ⟨.drivenPreviously contra {firstUsed with pricing:=invoice},none,if fromManufacturer then 100000 else 0,
    .verifiedCity "San Francisco" "San Francisco",cc4,cc4,true⟩

def newPrivatePurchase : CaliforniaAutoSale :=
   ⟨.factorySale (factoryOrder false) madeAtThreshold false,
    some ⟨5400000,5000,0,0,0⟩,0,.verifiedCity "San Francisco" "San Francisco",false,false,true⟩

def carComparison (t : CarAndIncomeTax) :=
  (t.contractForFederalLimitCents,t.californiaGrossCents,t.salesTaxCents,
   t.credit.transferredToSeller,t.usIncomeTax,t.caIncomeTax)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 18000000 in
theorem rebate_funding_and_award :
  (calculateCar (receiveRebate true false)).map carComparison=some (2500000,2600000,224250,4000,2555,543) ∧
  (calculateCar (receiveRebate false false)).map carComparison=some (2500000,2500000,215625,4000,2555,543) ∧
  (calculateCar (receiveRebate true true)).map carComparison=some (2500000,2600000,121875,4000,2555,543) :=
  by refine ⟨?_,?_,?_⟩ <;> decide +kernel

theorem closing_credits_exact (k : String) (x : CaliforniaAutoSale) (v : CarAndIncomeTax) :
    resolve (atClosing k) x=some v ↔ permits (atClosing k) x v :=
  prescribed_effect (atClosing k) x v
end TaxLaw.HouseholdCreditsLaw
