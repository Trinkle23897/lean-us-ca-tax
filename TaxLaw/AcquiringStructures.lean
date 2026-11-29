import TaxLaw.TermsOfLoan
namespace TaxLaw.BondLaw
open Lean
structure CapitalRehab where
 byBuyerSuccessorOrSellerUnderContract : Bool
 buildingOrEquipmentWithinPriorIntegratedOperation : Bool
 capitalAndNot47c2B : Bool
 replacesEquipmentWithDifferentFunction : Bool
 incurred : California.Date
 cost : Nat
 deriving Repr,FromJson,ToJson
structure Work where
 acquisition : California.Date
 issue : California.Date
 buildingsFinancedIncludingEquipment : List Nat
 costs : List CapitalRehab
 otherStructure : Bool
 deriving Repr,FromJson,ToJson
def lastAccepted (t : Work) :=
 ISO.afterMonths (if t.issue.stamp<t.acquisition.stamp then t.acquisition else t.issue) 24
def rehabAmount (x : Work × CapitalRehab) :=
 let t:=x.2
 if t.byBuyerSuccessorOrSellerUnderContract && t.buildingOrEquipmentWithinPriorIntegratedOperation &&
    t.capitalAndNot47c2B && !t.replacesEquipmentWithDifferentFunction && t.incurred.stamp ≤ (lastAccepted x.1).stamp
 then t.cost else 0
theorem timely_rehab (x : Work × CapitalRehab) (v : Nat) :
 some (rehabAmount x)=some v ↔
 if x.2.incurred.stamp>(lastAccepted x.1).stamp ∨ ¬x.2.byBuyerSuccessorOrSellerUnderContract ∨
   ¬x.2.buildingOrEquipmentWithinPriorIntegratedOperation ∨ ¬x.2.capitalAndNot47c2B ∨
   x.2.replacesEquipmentWithDifferentFunction then v=0 else v=x.2.cost := by
 simp [rehabAmount];grind
def workSum (x : Work) := (x.costs.map (fun t=>rehabAmount (x,t))).sum
def oneBuilding (x : Work) : Issue.Building :=
 ⟨x.buildingsFinancedIncludingEquipment.sum,workSum x,x.otherStructure⟩
def priorProperty (x : Work) := Issue.rehabilitated (oneBuilding x)
theorem project_in_aggregate (x : Work) (v : Bool) :
 some (priorProperty x)=some v ↔
 if x.otherStructure then (v ↔ x.buildingsFinancedIncludingEquipment.sum≤workSum x)
 else (v ↔ 3*x.buildingsFinancedIncludingEquipment.sum≤20*workSum x) := by
 simp [priorProperty,Issue.rehabilitated,oneBuilding,ExclusionLaw.sameAnswer v];grind
structure Holder where
 substantialUser : Bool
 commonWithSubstantialUser : Principal
 partnerOrSShareholderOrSpouseOrMinorChild : Bool
 deriving Repr,FromJson,ToJson
def barredDuringHolding (x : Holder) :=
 x.substantialUser || x.partnerOrSShareholderOrSpouseOrMinorChild || (relatedPrincipal x.commonWithSubstantialUser).1
theorem extended_family (x : Holder) (v : Bool) :
 some (barredDuringHolding x)=some v ↔
 (v ↔ x.substantialUser ∨ x.commonWithSubstantialUser.lossDisallowed267 ∨
 x.commonWithSubstantialUser.lossDisallowed707b ∨ x.commonWithSubstantialUser.controlled1563SubstitutingStrictMajority ∨
 x.partnerOrSShareholderOrSpouseOrMinorChild) := by
 simp [barredDuringHolding,relatedPrincipal,ExclusionLaw.sameAnswer v];grind
def projectWorks (day : Nat) : Work :=
 ⟨⟨2023,3,25⟩,⟨2023,4,2⟩,[300000,700000],[⟨true,true,true,false,⟨2025,4,day⟩,150000⟩],false⟩
end TaxLaw.BondLaw
