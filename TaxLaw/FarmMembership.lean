import TaxLaw.AnnualBusinessLimits
namespace TaxLaw.CarryLaw
open Lean
-- §464(e) incorporates animal husbandry. The commodity route
-- does not cover raising or harvesting a tree without fruit or nuts.
structure Farming where
 cultivatesLand : Bool
 raisesOrHarvestsFarmCommodityIncludingAnimalCare : Bool
 commodityIsTree : Bool
 bearsFruitsOrNuts : Bool
 deriving ToJson,FromJson,Repr
def farmer464 (x : Farming) :=
 x.cultivatesLand || (x.raisesOrHarvestsFarmCommodityIncludingAnimalCare &&
                      (!x.commodityIsTree || x.bearsFruitsOrNuts))
theorem fruit_tree (x : Farming) (a : Bool) :
 some (farmer464 x)=some a ↔ (a ↔ x.cultivatesLand ∨
  (x.raisesOrHarvestsFarmCommodityIncludingAnimalCare ∧ (x.commodityIsTree → x.bearsFruitsOrNuts))) := by
 simp [farmer464];grind
-- One disjoint allocable loss block in the period being tested.
-- Participation includes additions and substitutions of farms.
structure Partner where
 limitedPartner : Bool
 otherInterestsNotActiveManagement : Bool
 combinedYearsManagingFarms : Nat
 attributableToParticipation : Bool
 principalResidenceOnThisFarm : Bool
 activeOrOtherwiseADescribedOrBDescribedIndividual : Bool
 furtherProcessingLivestockRaisedThere : Bool
 activeManagementPrincipalBusinessAndOtherFarmInterest : Bool
 qualifyingGrandparentFamilyOrSpouseInterestTiedToParticipation : Bool
 loss : Nat
 deriving Repr,ToJson,FromJson
def protectedInterest (x : Partner) :=
 let a:=x.combinedYearsManagingFarms≥5 && x.attributableToParticipation
 a || x.principalResidenceOnThisFarm ||
 (x.activeOrOtherwiseADescribedOrBDescribedIndividual && x.furtherProcessingLivestockRaisedThere) ||
 x.activeManagementPrincipalBusinessAndOtherFarmInterest ||
 x.qualifyingGrandparentFamilyOrSpouseInterestTiedToParticipation
def limitedShare (x : Partner) :=
 if (x.limitedPartner || x.otherInterestsNotActiveManagement) && !protectedInterest x then x.loss else 0
def Limited (x : Partner) :=
 (x.limitedPartner ∨ x.otherInterestsNotActiveManagement) ∧
 (x.combinedYearsManagingFarms<5 ∨ ¬x.attributableToParticipation) ∧
 ¬x.principalResidenceOnThisFarm ∧ (¬x.activeOrOtherwiseADescribedOrBDescribedIndividual ∨ ¬x.furtherProcessingLivestockRaisedThere) ∧
 ¬x.activeManagementPrincipalBusinessAndOtherFarmInterest ∧
 ¬x.qualifyingGrandparentFamilyOrSpouseInterestTiedToParticipation
theorem allocation_exclusions (x : Partner) (a : Nat) :
 some (limitedShare x)=some a ↔ (Limited x → a=x.loss) ∧ (¬Limited x → a=0) := by
 simp [limitedShare,protectedInterest,Limited];grind
structure Activity where
 trade464 : Farming
 notC : Bool
 registrableAtAnyTime : Bool
 syndicate1256e3B : Bool
 taxShelter6662 : Bool
 periods : List (List Partner)
 deriving Repr,ToJson,FromJson
abbrev highPeriod (p : List Partner) :=
 100*(p.map limitedShare).sum>35*(p.map Partner.loss).sum
def farmSyndicate (x : Activity) :=
 farmer464 x.trade464 && x.notC && (x.registrableAtAnyTime || x.periods.any fun p=>decide (highPeriod p))
def shelter (x : Activity) :=
 let farm:=farmSyndicate x
 (farm,x.taxShelter6662 || (if farmer464 x.trade464 then farm
                       else (x.notC && x.registrableAtAnyTime) || x.syndicate1256e3B))
theorem syndicate_limit (x : Activity) (v : Bool × Bool) :
 some (shelter x)=some v ↔
 (v.1 ↔ farmer464 x.trade464 ∧ x.notC ∧ (x.registrableAtAnyTime ∨
  ∃ p ∈ x.periods, 100*(p.map limitedShare).sum>35*(p.map Partner.loss).sum)) ∧
 (v.2 ↔ x.taxShelter6662 ∨ v.1 ∨
        (¬farmer464 x.trade464 ∧ ((x.notC ∧ x.registrableAtAnyTime) ∨ x.syndicate1256e3B))) := by
 have h:farmSyndicate x=true ↔ farmer464 x.trade464 ∧ x.notC ∧ (x.registrableAtAnyTime ∨
    ∃ p ∈ x.periods, 100*(p.map limitedShare).sum>35*(p.map Partner.loss).sum) :=by
     simp [farmSyndicate,highPeriod,List.any_eq_true,and_assoc]
 have y:farmSyndicate x→farmer464 x.trade464 :=fun e=>(h.mp e).1
 rw [←h];cases v; simp [shelter];grind
def inactiveFarmer (n : Nat) : Partner := ⟨true,false,4,true,false,false,false,false,false,n⟩
def syndicate (n : Nat) : Activity :=
 ⟨⟨true,true,false,false⟩,true,false,true,false,
   [[inactiveFarmer n,{inactiveFarmer (100-n) with combinedYearsManagingFarms:=5}]]⟩
structure Drilling where
 shelterActivity : Activity
 drillingBeforeEndOfDayAfterYear : Nat
 paidThisYearForOilOrGasDrilling : Nat
 adjustedBasis : Nat
 partnershipLiabilities : Nat
 distinctDisallowedBorrowingArrangedRelatedOrSecured : Nat
 partnership : Bool
 verifiedRegulatoryLimitIfOther : Option Nat
 deriving ToJson,FromJson,Repr
def cashCap (x : Drilling) :=
 if x.partnership then some (x.adjustedBasis-x.partnershipLiabilities-x.distinctDisallowedBorrowingArrangedRelatedOrSecured)
 else x.verifiedRegulatoryLimitIfOther
def deemedCost (x : Drilling) :=
 if (shelter x.shelterActivity).2 && x.drillingBeforeEndOfDayAfterYear≤90
 then (cashCap x).map (min x.paidThisYearForOilOrGasDrilling) else some 0
theorem timely_commencement (x : Drilling) (n : Nat) :
 deemedCost x=some n ↔
 ((¬(shelter x.shelterActivity).2 ∨ x.drillingBeforeEndOfDayAfterYear>90) ∧ n=0) ∨
 ((shelter x.shelterActivity).2 ∧ x.drillingBeforeEndOfDayAfterYear≤90 ∧
   ∃ room, cashCap x=some room ∧ n=min x.paidThisYearForOilOrGasDrilling room) := by
 cases h:cashCap x <;>simp [deemedCost,h] <;>grind
def drilling (day : Nat) : Drilling :=
 ⟨⟨⟨false,false,false,false⟩,true,true,false,false,[]⟩,day,4000,5000,900,1000,true,none⟩
end TaxLaw.CarryLaw
