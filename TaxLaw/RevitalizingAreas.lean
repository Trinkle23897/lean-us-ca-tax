import TaxLaw.PrivateUseClasses
namespace TaxLaw.BondLaw
open Lean
structure ShareAtDesignation where
 valueHere : Nat
 jurisdictionValueThen : Nat
 debtOutstandingNowOrFuture : Bool
 deriving Repr,FromJson,ToJson
-- The denominator changes over time. Use exact rational
-- shares dated at each designation, not today's percentages.
def priorRatios (a : List ShareAtDesignation) :=
 (a.filter ShareAtDesignation.debtOutstandingNowOrFuture).foldl
 (fun (r : Nat × Nat) s=>(r.1*s.jurisdictionValueThen+s.valueHere*r.2,r.2*s.jurisdictionValueThen))
 (0,1)
structure District where
 designatedByLocalGovernmentOnSubstantialBlight : Bool
 contiguousAndCompact : Bool
 acresInThousandths : Nat
 financedArea : Nat
 mostToRelatedGroupExceptTemporaryDeveloper : Nat
 value : Nat
 jurisdiction : Nat
 earlier : List ShareAtDesignation
 deriving Repr,FromJson,ToJson
def sumTooLarge (x : District) :=
 let (p,q):=priorRatios x.earlier
 decide (5*(x.value*q+p*x.jurisdiction)>x.jurisdiction*q)
def isDistrict (x : District) : Option Bool :=
 if x.jurisdiction=0 ∨ (priorRatios x.earlier).2=0 ∨ x.financedArea=0 then none
 else some (x.designatedByLocalGovernmentOnSubstantialBlight && x.contiguousAndCompact && !sumTooLarge x &&
   x.acresInThousandths ≥ if 4*x.mostToRelatedGroupExceptTemporaryDeveloper≤x.financedArea then 10000 else 100000)
theorem compact_aggregate_area (x : District) (v : Bool) :
 isDistrict x=some v ↔ x.jurisdiction>0 ∧ (priorRatios x.earlier).2>0 ∧ x.financedArea>0 ∧
 (v ↔ x.contiguousAndCompact ∧ x.designatedByLocalGovernmentOnSubstantialBlight ∧
   5*(x.value*(priorRatios x.earlier).2+(priorRatios x.earlier).1*x.jurisdiction)≤x.jurisdiction*(priorRatios x.earlier).2 ∧
   x.acresInThousandths≥10000 ∧
   (x.acresInThousandths<100000 → 100*x.mostToRelatedGroupExceptTemporaryDeveloper≤25*x.financedArea)) := by
 simp [isDistrict,sumTooLarge,ExclusionLaw.sameAnswer v];grind
structure Revitalization where
 district : District
 net : Nat
 eligibleGovernmentEminentDomainAcquisition : Nat
 clearancePreparationOfThatLand : Nat
 rehabOnlyNoEnlargementOrNewBuilding : Nat
 relocationOfOccupants : Nat
 stateLawAndPlanBeforeIssue : Bool
 primarilySecuredByGeneralTaxes : Bool
 exclusivelyReservedAssessmentIncreases : Nat
 resultingRealPropertyTaxIncrease : Nat
 debtService : Nat
 allPrivateTransfersFromGovernmentAtFairValue : Bool
 comparableFeesSameTypeSameJurisdictionWhileOutstanding : Bool
 samePropertyAssessmentMethodsAndRatesWhileOutstanding : Bool
 services144or147 : Nat
 absolutelyProhibitedAreaUse : Bool
 deriving Repr,FromJson,ToJson
def redevelopmentCosts (x : Revitalization) :=
 x.eligibleGovernmentEminentDomainAcquisition+x.clearancePreparationOfThatLand+
 x.rehabOnlyNoEnlargementOrNewBuilding+x.relocationOfOccupants
def approvedArea (x : Revitalization) (d : Bool) :=
 Issue.creditPurpose x.net (.redevelopment (redevelopmentCosts x) x.services144or147
    x.absolutelyProhibitedAreaUse (d&&x.stateLawAndPlanBeforeIssue) x.primarilySecuredByGeneralTaxes
    (x.exclusivelyReservedAssessmentIncreases≥min x.resultingRealPropertyTaxIncrease x.debtService)
    x.allPrivateTransfersFromGovernmentAtFairValue
    (x.comparableFeesSameTypeSameJurisdictionWhileOutstanding && x.samePropertyAssessmentMethodsAndRatesWhileOutstanding))
 == .redevelopment
def areaWorks (x : Revitalization) := (isDistrict x.district).map (approvedArea x)
theorem comparable_charges (x : Revitalization) (v : Bool) :
 areaWorks x=some v ↔ (isDistrict x.district).isSome ∧
 (v ↔ isDistrict x.district=some true ∧ x.stateLawAndPlanBeforeIssue ∧
  (x.primarilySecuredByGeneralTaxes ∨ x.exclusivelyReservedAssessmentIncreases≥x.resultingRealPropertyTaxIncrease ∨
    x.exclusivelyReservedAssessmentIncreases≥x.debtService) ∧
  x.allPrivateTransfersFromGovernmentAtFairValue ∧ x.comparableFeesSameTypeSameJurisdictionWhileOutstanding ∧
  x.samePropertyAssessmentMethodsAndRatesWhileOutstanding ∧
  Issue.percentAtLeast 95 (redevelopmentCosts x) x.net ∧ 4*x.services144or147≤x.net ∧ ¬x.absolutelyProhibitedAreaUse) := by
 unfold areaWorks
 cases isDistrict x.district <;> simp [approvedArea,Issue.creditPurpose,ExclusionLaw.sameAnswer v] <;> grind
def inner (extra : Nat) : District :=
 ⟨true,true,10000,4000,1000,15,100,[⟨extra,200,true⟩,⟨36,200,false⟩]⟩
def comparable (assessment : Bool) : Revitalization :=
 ⟨inner 10,10000000,4500000,2000000,2700000,300000,true,false,60,80,60,true,true,assessment,1000000,false⟩
end TaxLaw.BondLaw
