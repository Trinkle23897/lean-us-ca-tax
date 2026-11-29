import TaxLaw.GrossOrPurchase
namespace TaxLaw.GoodsLaw
open Lean
open California (Date)
inductive Purpose where
  | forLaterTransportSolelyOutside | incorporatedOrProcessedIntoGoodsForSoleUseOutside
  | elseWhere
  deriving Repr,DecidableEq,ToJson,FromJson
inductive Label where
  | mark2320 | counterfeit2318 | illicit2318 | other
  deriving Repr,DecidableEq,ToJson,FromJson
structure Allegations where
    onGoodsOrConnected : Label
    sellerConvictedOfQualifyingOffense : Option Date
    purchaserConvictedOfQualifyingOffense : Option Date
    deriving Repr,ToJson,FromJson
structure Utilization where
    purpose : Purpose
    purchasedFromRetailer : Bool
    retainedHere : Bool
    ownerActsOnRightHere : Bool
    lesseeHasPossessionOrExercisesRightHere : Bool
    forSaleRegularCourse : Bool
    actualSaleInRegularCourse : Bool
    deriving Repr,ToJson,FromJson
structure DispositionFacts where
   day : Date
   tangibleSoldForConsideration : Bool
   deliveryToConsumerOrForRedeliveryByOwnerFormerOwnerFactorOrAgent : Bool
   sellingRetailerNotEngagedHere : Bool
   consumerPrice : Nat
   forResaleAsTangibleInOrdinaryTrade : Bool
   federalContractorOrSubOnRealImprovementHere : Bool
   claims : Allegations
   activities : Utilization
   deriving Repr,ToJson,FromJson
def possible (x : DispositionFacts) := x.day.valid &&
   x.claims.sellerConvictedOfQualifyingOffense.all Date.valid &&
   x.claims.purchaserConvictedOfQualifyingOffense.all Date.valid
def who (purchaser : Bool) (x : DispositionFacts) :=
   if purchaser then x.claims.purchaserConvictedOfQualifyingOffense else x.claims.sellerConvictedOfQualifyingOffense
def proved (purchaser : Bool) (x : DispositionFacts) :=
   (who purchaser x).filter (x.day.stamp ≤ ·.stamp)
def enhanced (b : Bool) (x : DispositionFacts) :=
   x.tangibleSoldForConsideration && x.claims.onGoodsOrConnected != .other && (proved b x).isSome
def SpecialCase (b : Bool) (x : DispositionFacts) :=
   x.tangibleSoldForConsideration ∧ x.claims.onGoodsOrConnected ≠ .other ∧
    ∃ d, who b x = some d ∧ x.day.stamp ≤ d.stamp
theorem same_day_or_later (b : Bool) (x : DispositionFacts) : enhanced b x ↔ SpecialCase b x := by
   cases e : who b x <;> simp [enhanced,proved,SpecialCase,e,Option.filter,and_assoc]
def retail (x : DispositionFacts) :=
   x.tangibleSoldForConsideration && (!x.forResaleAsTangibleInOrdinaryTrade ||
      x.federalContractorOrSubOnRealImprovementHere || enhanced false x)
def outside (x : Utilization) := x.purpose != .elseWhere
def storing (x : DispositionFacts) :=
   let u := x.activities
   enhanced true x || (u.purchasedFromRetailer && u.retainedHere && !u.forSaleRegularCourse && !outside u)
def usingHere (x : DispositionFacts) :=
   let u := x.activities
   enhanced true x || ((u.ownerActsOnRightHere || u.lesseeHasPossessionOrExercisesRightHere) &&
                         !u.actualSaleInRegularCourse && !outside u)
def Exported (u : Utilization) :=
  u.purpose = .forLaterTransportSolelyOutside ∨ u.purpose = .incorporatedOrProcessedIntoGoodsForSoleUseOutside
def RetailSale (x : DispositionFacts) := SpecialCase false x ∨
   (x.tangibleSoldForConsideration ∧ (x.federalContractorOrSubOnRealImprovementHere ∨ ¬x.forResaleAsTangibleInOrdinaryTrade))
def Store (x : DispositionFacts) :=
   let a := x.activities
   SpecialCase true x ∨ (a.purchasedFromRetailer ∧ a.retainedHere ∧ ¬a.forSaleRegularCourse ∧ ¬Exported a)
def Used (x : DispositionFacts) :=
   let a := x.activities
   SpecialCase true x ∨ (¬Exported a ∧ ¬a.actualSaleInRegularCourse ∧
                      (a.ownerActsOnRightHere ∨ a.lesseeHasPossessionOrExercisesRightHere))
theorem consumer_or_compulsory_retail (x : DispositionFacts) : retail x ↔ RetailSale x := by
   simp only [retail,RetailSale,←same_day_or_later]
   have r : enhanced false x → x.tangibleSoldForConsideration := fun h => ((same_day_or_later _ _).1 h).1
   grind
theorem retention_distinct_from_use (x : DispositionFacts) : (storing x ↔ Store x) ∧ (usingHere x ↔ Used x) := by
   have a : outside x.activities ↔ Exported x.activities := by
     cases k : x.activities.purpose <;> simp [outside,Exported,k]
   simp [storing,usingHere,Store,Used,←same_day_or_later,←a,and_assoc];grind
end TaxLaw.GoodsLaw
