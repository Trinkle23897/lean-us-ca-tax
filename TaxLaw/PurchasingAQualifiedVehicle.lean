import TaxLaw.ReadingEveryParagraph
import TaxLaw.EarningsTests
import TaxLaw.BusinessDays
import TaxLaw.CleanCar
import TaxLaw.TaxProcedureDecisions
namespace TaxLaw.HouseholdCreditsLaw
open TaxLaw.CodeConstructionLaw (Norm clause Judgment judge three_judgments Plan sentence Judgments decidePlan coveredRows readPlan right_section_only claimAt decision_at every_effect_iff every_paragraph_answered Interpretation interpretationOf CoversSource every_answer_on_record)
open Lean
open TaxLaw.ReturnsAndCollectionLaw (resolve permits Resolution casesFor resolve_by_cases prescribed_effect)
open TaxCode.Individual (Filing)
open California (Date)

structure DealerPrices where
  negotiatedCents : Nat
  deliveryAndDealerFeesCents : Nat
  acceptedDealerOrMakerIncentivesCents : Nat
  taxAndRequiredFeesStatedSeparatelyCents : Nat
  tradeInCreditCents : Nat
  deriving Repr,ToJson,FromJson

def usedSalePrice (x : DealerPrices) :=
  x.negotiatedCents+x.deliveryAndDealerFeesCents-x.acceptedDealerOrMakerIncentivesCents

theorem trade_in_is_payment (q : DealerPrices) (trade salesTax : Nat) :
    usedSalePrice {q with tradeInCreditCents := trade, taxAndRequiredFeesStatedSeparatelyCents:=salesTax}
       = usedSalePrice q := rfl

structure AutoAnnual where
  status : Filing
  income : ReturnAGI
  deriving Repr,ToJson,FromJson

def autoLimit (newCar : Bool) (s : Filing) : Int :=
  let limit := match s with | .mfj | .qss => 150000 | .hoh => 112500 | _ => 75000
  if newCar then limit*2 else limit

def incomeYear (factory : Bool) (v : AutoAnnual) :=
  decide (v.income.withExclusions ≤ autoLimit factory v.status)

theorem same_filing_uses_lower (factory : Bool) (t p : AutoAnnual) (h : t.status=p.status) :
    (incomeYear factory t || incomeYear factory p) ↔
       min t.income.withExclusions p.income.withExclusions ≤ autoLimit factory t.status := by
  simp [incomeYear,h]
  omega

-- IRS 2025 acquisition rule. A deposit counts as a payment. The credit
-- year and mineral requirements still follow delivery / placement in service.
def acquired (d : PersonalCredit.CarDates) :=
  if d.bindingWrittenContract.stamp < d.firstPayment.stamp then d.firstPayment else d.bindingWrittenContract
def carChronology (d : PersonalCredit.CarDates) :=
  d.bindingWrittenContract.valid && d.firstPayment.valid && d.delivery.valid &&
   (acquired d).stamp ≤ d.delivery.stamp
def acquisitionWindow (d : PersonalCredit.CarDates) :=
  20230101 ≤ (acquired d).stamp && (acquired d).stamp ≤ 20250930

theorem two_actions_by_september30 (d : PersonalCredit.CarDates) :
    (acquired d).stamp ≤ 20250930 ↔
      d.bindingWrittenContract.stamp ≤ 20250930 ∧ d.firstPayment.stamp ≤ 20250930 := by
  unfold acquired
  split <;> omega

inductive License where
 | none | stateDCOrTerritory | tribal (listed5131AtEnactment : Bool) | alaskaNativeCorporation
 deriving Repr,ToJson,FromJson,DecidableEq
def licensed : License → Bool
 | .none => false | .tribal listed => listed | _ => true

structure SellerInformation where
  license : License
  reportToBuyerAndIRSAccepted : Bool
  nameAndTIN : Bool
  vinOrNoAssignmentRule : Bool
  batteryCapacity : Bool
  verifiedOriginalUse : Bool
  maximumCredit : Bool
  dealerBenefitIfAny : Bool
  deriving Repr,ToJson,FromJson

def reports8936 (newCar : Bool) (r : SellerInformation) :=
  r.reportToBuyerAndIRSAccepted && r.nameAndTIN && r.vinOrNoAssignmentRule &&
    r.batteryCapacity && (!newCar || r.verifiedOriginalUse) && r.maximumCredit && r.dealerBenefitIfAny

structure VehicleSpecifications where
  wheels : Nat
  publiclyDrivenNotRail : Bool
  madeByManufacturer : Bool
  epaAgreementAndPeriodicReports : Bool
  vehicleTitleIICleanAir : Bool
  compliantEmissionsAndApplicableStateRules : Bool
  compliesWithFederalSafety : Bool
  ratedPounds : Nat
  significantBatteryDrive : Bool
  usableFromFullChargeWh : Nat
  externallyRechargeable : Bool
  oxygenOnboardHydrogenElectric : Bool
  carOrLightTruck : Bool
  hasQualifyingTierCertificate : Bool
  northAmericanFinalAssembly : Bool
  deriving Repr,ToJson,FromJson

def roadVehicle (x : VehicleSpecifications) := x.wheels≥4 && x.publiclyDrivenNotRail
def maker8936 (x : VehicleSpecifications) := x.madeByManufacturer && x.epaAgreementAndPeriodicReports
def poweredByCell (x : VehicleSpecifications) :=
   x.oxygenOnboardHydrogenElectric && (!x.carOrLightTruck || x.hasQualifyingTierCertificate)
def batteryForEV (x : VehicleSpecifications) :=
   x.significantBatteryDrive && x.usableFromFullChargeWh≥7000 && x.externallyRechargeable
def plugVehicle (x : VehicleSpecifications) :=
   roadVehicle x && maker8936 x && x.vehicleTitleIICleanAir &&
     x.ratedPounds<14000 && batteryForEV x
def deemedCell (x : VehicleSpecifications) :=
   roadVehicle x && x.madeByManufacturer && poweredByCell x && !batteryForEV x

theorem fuel_or_plugin (s : VehicleSpecifications) (special : deemedCell s) : ¬plugVehicle s := by
   simp [deemedCell] at special
   simp [plugVehicle,special.2]

def pricedCar : DealerPrices := ⟨2490000,10000,0,185000,700000⟩
def dealerSeller (original : Bool) : SellerInformation :=
   ⟨.stateDCOrTerritory,true,true,true,true,original,true,true⟩
def batteryVehicle : VehicleSpecifications :=
   ⟨4,true,true,true,true,true,true,4200,true,61000,true,false,true,true,true⟩
end TaxLaw.HouseholdCreditsLaw
