import TaxLaw.RedeemedAmounts
namespace TaxLaw.BondLaw
open Lean
structure Border where
 inState : Bool
 exemptFacilityNumber : Nat
 isOutput : Bool
 capAssigned141b5 : Bool
 useOrPrivateBusinessUseInState : Nat
 useOrPrivateBusinessUseTotal : Nat
 privateBondsOrAllocatedCapInState : Nat
 privateBondsOrAllocatedCapTotal : Nat
 issuerEstablishedShares : Bool
 deriving Repr,FromJson,ToJson
-- With a §141(b)(5) assignment compare private business
-- use with cap allocated. Otherwise compare use with bonds.
def outsideLimit (x : Border) :=
 [4,5,6,10].contains x.exemptFacilityNumber || (x.capAssigned141b5 && x.isOutput)
def sharesEnough (x : Border) :=
 x.issuerEstablishedShares && x.useOrPrivateBusinessUseTotal>0 &&
 x.privateBondsOrAllocatedCapTotal>0 &&
 x.useOrPrivateBusinessUseInState*x.privateBondsOrAllocatedCapTotal≥
    x.privateBondsOrAllocatedCapInState*x.useOrPrivateBusinessUseTotal
def mayFinance (x : Border) := x.inState || (outsideLimit x && sharesEnough x)
theorem state_use_must_support (x : Border) (v : Bool) :
 some (mayFinance x)=some v ↔
 (v ↔ x.inState ∨ (sharesEnough x ∧
 (x.exemptFacilityNumber∈[4,5,6,10] ∨ (x.isOutput ∧ x.capAssigned141b5)))) := by
 simp [mayFinance,outsideLimit,ExclusionLaw.sameAnswer v];grind

structure VolumeClass where
 category : Alt.Purpose
 facilityNumber : Nat
 ownedUnder142Or146 : Bool
 deriving Repr,FromJson,ToJson
def fourths (x : VolumeClass) := Issue.countsFourths x.category x.facilityNumber x.ownedUnder142Or146
theorem partial_categories (x : VolumeClass) (v : Nat) :
 some (fourths x)=some v ↔
 if x.category=.charity501c3 ∨ x.category=.veteranMortgage then v=0
 else if let .exemptFacility _ := x.category then
 (if x.facilityNumber∈[1,2,12,13,14,15] ∨ (x.facilityNumber∈[11,16,6] ∧ x.ownedUnder142Or146)
 then v=0 else if x.facilityNumber∈[11,16,17] then v=1 else v=4)
 else v=4 := by
 unfold fourths
 cases x.category <;>simp [Issue.countsFourths] <;> grind
def consumes (x : Issue.Volume × VolumeClass) := Issue.cap x.1 (fourths x.2)
theorem charged_amount (x : Issue.Volume × VolumeClass) (v : Bool) :
 some (consumes x)=some v ↔
 let r:=x.1
 let f:=fourths x.2
 (v ↔ f=0 ∨ (r.meetsGeographicLimit ∧ r.allocatedThisYear≤Issue.ceiling r.population ∧
 r.usedOrReducedThisYear≤r.allocatedThisYear ∧
 f*r.amount146+4*r.usedOrReducedThisYear≤4*(r.allocatedThisYear+r.eligibleCarry))) := by
 simp [consumes,Issue.cap,Issue.available,ExclusionLaw.sameAnswer v];grind
structure Taken where
 alreadyIssued : Nat
 assigned141b5 : Nat
 advanceWouldConsume141b5 : Nat
 advanceReliefBySecretary : Nat
 forgoneForCertificates : Nat
 certificateExcess25f : Nat
 deriving Repr,FromJson,ToJson
def reducesCap (x : Taken) :=
 x.alreadyIssued+x.assigned141b5+(x.advanceWouldConsume141b5-x.advanceReliefBySecretary)+
 x.forgoneForCertificates+x.certificateExcess25f
theorem after_certificate_exchange (x : Taken) (v : Nat) :
 some (reducesCap x)=some v ↔
 v+min x.advanceWouldConsume141b5 x.advanceReliefBySecretary =
   x.assigned141b5+x.alreadyIssued+x.forgoneForCertificates+x.certificateExcess25f+x.advanceWouldConsume141b5 := by
 simp only [reducesCap,Option.some.injEq];omega
end TaxLaw.BondLaw
