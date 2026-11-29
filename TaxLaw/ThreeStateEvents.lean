import TaxLaw.CompensationAndEstate
import TaxLaw.RecoveryGrants
namespace TaxLaw.ProtectedLaw
open Lean
open TaxLaw.Recovery
deriving instance Repr,ToJson,FromJson for Purpose, Carousel
inductive Duty
 | ftbListAnnualNamesAddressesDatesAndAmounts
 | ftbPrescribedPaymentDocumentation
 deriving Repr,ToJson,DecidableEq
def shellClaim (company : Bool) (x : Carousel × Bool) : Option (Nat × Option Duty) :=
 let y:=x.1
 if inCarousel company y && y.recoveryOfDeductedCosts≤y.amount
 then some (carousel y,if x.2 then some .ftbListAnnualNamesAddressesDatesAndAmounts else none) else none
theorem owner_or_resident (company : Bool) (x : Carousel × Bool) (v : Nat × Option Duty) :
 shellClaim company x=some v ↔ let y:=x.1
 y.orderR420110046 ∧ (y.currentOrFormerOwner ∨ (¬company ∧ y.currentOrFormerResident)) ∧
 (y.purpose=.shellRemedialAccommodation ∨ y.purpose=.optionalRealEstate20140919 ∨ y.purpose=.kastTankFarmSettlement) ∧
 v.1+y.recoveryOfDeductedCosts=y.amount ∧
 v.2=(if x.2 then some .ftbListAnnualNamesAddressesDatesAndAmounts else none) := by
 cases h : x.1.purpose <;> simp [shellClaim,carousel,inCarousel,h] <;> grind
def kast (owned : Bool) : Carousel × Bool :=
 (⟨owned,true,true,.kastTankFarmSettlement,29000,1800⟩,true)

inductive CanyonReason
 | loss | damages | expense | relocation | suffering | propertyValue | closingIncludingCommission
 | inconvenienceIncludingAccess | other
 deriving DecidableEq,Repr,ToJson,FromJson
inductive CanyonSource
 | government | wasteConnections | subsidiary | insurer | agent | related | other
 deriving DecidableEq,Repr,ToJson,FromJson
structure CanyonFacts where
 year : Nat
 received : Date
 from20220501ElevatedTemperatureEvent : Bool
 reason : CanyonReason
 source : CanyonSource
 amount : Nat
 ftbRequest : Bool
 deriving Repr,ToJson,FromJson
def countyEvent (x : CanyonFacts) : Option (Nat × Option Duty × Nat) :=
 let ev : Chiquita := ⟨x.year,x.received,x.from20220501ElevatedTemperatureEvent,
    x.reason != .other,x.source == .government,x.source != .government && x.source != .other,x.amount⟩
 if canyon ev then some (x.amount,if x.ftbRequest then some .ftbPrescribedPaymentDocumentation else none,20291201)
 else none
theorem year_day_and_repeal (x : CanyonFacts) (v : Nat × Option Duty × Nat) :
 countyEvent x=some v ↔ 2024≤x.year ∧ x.year≤2028 ∧ x.received.valid ∧ x.received.stamp≥20240301 ∧
 x.reason≠.other ∧ x.source≠.other ∧ x.from20220501ElevatedTemperatureEvent ∧
 v.1=x.amount ∧ v.2.2=20291201 ∧
 v.2.1=(if x.ftbRequest then some .ftbPrescribedPaymentDocumentation else none) := by
 simp [countyEvent,canyon];grind
def eventFromInsurer (d : Date) : CanyonFacts :=
 ⟨2024,d,true,.closingIncludingCommission,.insurer,6000,true⟩
def blast (x : Bool × Date) : Option Nat :=
 if x.1 && x.2.valid && x.2.stamp≥20100909 then some 139 else none
theorem qualifies_as_disaster (x : Bool × Date) (v : Nat) :
 blast x=some v ↔ x.1 ∧ x.2.valid ∧ x.2.stamp≥20100909 ∧ v=139 := by
 simp [blast];grind

structure LossOfUse where
 ownPrincipalHome : Bool
 casualtyDamageOrDestruction : Bool
 denialOfAccessByGovernmentForCasualtyOrThreat : Bool
 insuranceReimbursesHouseholdLivingCostFromInterruptedUse : Bool
 receipts : Nat
 actualForPeriod : Nat
 normalForPeriod : Nat
 deriving Repr,ToJson,FromJson
def periodCost (x : LossOfUse) :=
 if x.ownPrincipalHome && x.insuranceReimbursesHouseholdLivingCostFromInterruptedUse &&
    (x.casualtyDamageOrDestruction || x.denialOfAccessByGovernmentForCasualtyOrThreat)
 then some (living ⟨true,x.receipts,x.actualForPeriod,x.normalForPeriod⟩) else none
theorem additional_living (x : LossOfUse) (v : Nat) :
 periodCost x=some v ↔ x.ownPrincipalHome ∧
 (x.denialOfAccessByGovernmentForCasualtyOrThreat ∨ x.casualtyDamageOrDestruction) ∧
 x.insuranceReimbursesHouseholdLivingCostFromInterruptedUse ∧
 v+x.normalForPeriod=max x.normalForPeriod (min x.actualForPeriod (x.receipts+x.normalForPeriod)) := by
 simp [periodCost,living];grind
end TaxLaw.ProtectedLaw
