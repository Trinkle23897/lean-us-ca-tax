import TaxLaw.TaxableRemainder
namespace TaxLaw.SaleExemptionsLaw
open Lean
open California
structure CleanOrder where
 date : Date
 approvedIndividualUnderCleanCars4All : Bool
 letterForThisVehicleToSameBuyer : Bool
 deriving Repr,ToJson,FromJson

def awardPeriod (x : CleanOrder) := 2023≤x.date.year && x.date.year<2028
def documentedCar (x : CleanOrder) := x.approvedIndividualUnderCleanCars4All &&
    x.letterForThisVehicleToSameBuyer
def cleanBuyer (x : CleanOrder) :=
 if x.date.valid then some (Products.clean x.date.year x.approvedIndividualUnderCleanCars4All
    x.letterForThisVehicleToSameBuyer).effect else none

theorem clean_program (x : CleanOrder) (v : Products.Effect) :
 cleanBuyer x=some v ↔ x.date.valid ∧
 v=(if awardPeriod x ∧ documentedCar x then .specifiedRate 39375 else .noGrant) := by
 simp [cleanBuyer,Products.clean,Products.on,documentedCar,awardPeriod];grind

theorem protected_local_levies (other : Nat) :
 72500+other-39375=33125+other := by omega

def approvedCar (year : Nat) : CleanOrder := ⟨⟨year,1,1⟩,true,true⟩
def cleanerCarSale := Products.buy (.clean true true) 4000000

theorem car_base_and_rate :
 (Products.priceBill cleanerCarSale).toOption.map Products.PriceResult.excludedCents=some 0 ∧
 (Products.priceBill cleanerCarSale).toOption.map Products.PriceResult.taxCents=some 202500 ∧
 cleanBuyer (approvedCar 2028)=some .noGrant := by decide +kernel

structure CleanFindings where
 reportingYear : Nat
 submitted : Date
 toLegislatureComplying9795 : Bool
 taxpayersUsingExemptionAnalyzed : Bool
 dollarsExemptedAnalyzed : Bool
 qualifiedBuyersInEachBracketAnalyzed : Bool
 deriving Repr,ToJson,FromJson

def mandatedAnnual (x : CleanFindings) :=
 x.submitted.valid && 2024≤x.reportingYear && x.reportingYear<2028
def measuresParticipation (x : CleanFindings) :=
 x.taxpayersUsingExemptionAnalyzed && x.dollarsExemptedAnalyzed && x.qualifiedBuyersInEachBracketAnalyzed
def cleanReport (x : CleanFindings) :=
 if mandatedAnnual x then
  some (x.toLegislatureComplying9795 && measuresParticipation x && x.submitted.stamp≤x.reportingYear*10000+301)
 else none

theorem participation_report (x : CleanFindings) (v : Bool) :
 cleanReport x=some v ↔ mandatedAnnual x ∧ (v ↔
  x.submitted.stamp≤x.reportingYear*10000+301 ∧ measuresParticipation x ∧ x.toLegislatureComplying9795) := by
 simp [cleanReport];grind
end TaxLaw.SaleExemptionsLaw
