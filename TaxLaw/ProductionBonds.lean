import TaxLaw.CapitalOutlay
namespace TaxLaw.BondLaw
open Lean
structure Factory where
 issued : California.Date
 net : Nat
 tangibleManufacturingOrProcessing : Nat
 creatingIntangibles197d1Ciii : Nat
 sameSiteDirectAncillary : Nat
 sameSiteFunctionalSubordinate : Nat
 beginningFarmer147c2 : Nat
 excludedFacility142b2 : Nat
 deriving Repr,FromJson,ToJson
-- Alternative definitions of secondary facilities refer to
-- the same costs. Never add both definitions.
def production (x : Factory) :=
 let temporary:=x.issued.stamp>20090217 && x.issued.stamp<20110101
 let secondary:=if temporary then x.creatingIntangibles197d1Ciii+x.sameSiteFunctionalSubordinate
   else if 4*x.sameSiteDirectAncillary≤x.net then x.sameSiteDirectAncillary else 0
 (x.tangibleManufacturingOrProcessing+secondary-x.excludedFacility142b2)+x.beginningFarmer147c2
theorem changed_definition (x : Factory) (v : Nat) :
 some (production x)=some v ↔
 let main:=x.tangibleManufacturingOrProcessing
 let measure:=if x.issued.stamp≤20090217 ∨ x.issued.stamp≥20110101
   then if 100*x.sameSiteDirectAncillary>25*x.net then main else main+x.sameSiteDirectAncillary
   else main+x.creatingIntangibles197d1Ciii+x.sameSiteFunctionalSubordinate
 v+min measure x.excludedFacility142b2=measure+x.beginningFarmer147c2 := by
 simp [production];grind
structure OldSmall where
 issuedBy1986 : Bool
 refundsOriginalBy1986 : Bool
 refinancedIncludingSeries : Bool
 averageMaturityNoLater147b : Bool
 amount : Nat
 outstandingRefunded : Nat
 daysToPayOff : Nat
 deriving Repr,FromJson,ToJson
def earlyIssue (x : OldSmall) :=
 if x.refinancedIncludingSeries && x.refundsOriginalBy1986 then
  x.averageMaturityNoLater147b && x.amount≤x.outstandingRefunded && x.daysToPayOff≤90
 else x.issuedBy1986
theorem vintage_continues (x : OldSmall) (v : Bool) :
 some (earlyIssue x)=some v ↔
 if x.refinancedIncludingSeries ∧ x.refundsOriginalBy1986 then
 (v ↔ x.averageMaturityNoLater147b ∧ x.daysToPayOff≤90 ∧ x.outstandingRefunded≥x.amount)
 else v=x.issuedBy1986 := by
 simp [earlyIssue,ExclusionLaw.sameAnswer v];grind
structure Producer where
 totalFaceAfterAggregation : Nat
 costs : Window
 electedLarger : Bool
 status : OldSmall
 allRefundedQualifyAndWouldContinueIncludingExpenses : Bool
 facilityIncludingPermittedPriorRedemptions : Nat
 productionIncludingEligibleFarmers : Nat
 familyResidence : Nat
 depreciableFarmPropertyForOneUserIncludingPrior : Nat
 serviceCost : Nat
 anyAbsoluteProhibition : Bool
 oneBeneficiaryOver40m : Bool
 otherExclusionSameIssue : Bool
 deriving Repr,FromJson,ToJson
def faceAmount (x : Producer) :=
 if x.electedLarger then
   if x.status.refinancedIncludingSeries then
     x.allRefundedQualifyAndWouldContinueIncludingExpenses && x.totalFaceAfterAggregation≤10000000
   else decide (x.totalFaceAfterAggregation + capitalAccount x.costs≤10000000)
 else !x.otherExclusionSameIssue && x.totalFaceAfterAggregation≤1000000
def smallBond (x : Producer) :=
 let n:=x.costs.net
 faceAmount x && Issue.percentAtLeast 95 x.facilityIncludingPermittedPriorRedemptions n &&
 (earlyIssue x.status || Issue.percentAtLeast 95 x.productionIncludingEligibleFarmers n) &&
 20*x.familyResidence<n && x.depreciableFarmPropertyForOneUserIncludingPrior≤250000 &&
 4*x.serviceCost≤n && !x.anyAbsoluteProhibition && !x.oneBeneficiaryOver40m
theorem election_or_basic (x : Producer) (v : Bool) :
 some (faceAmount x)=some v ↔ (v ↔
 (x.electedLarger ∧ x.totalFaceAfterAggregation≤10000000 ∧
    (if x.status.refinancedIncludingSeries then x.allRefundedQualifyAndWouldContinueIncludingExpenses=true
     else capitalAccount x.costs≤10000000-x.totalFaceAfterAggregation)) ∨
 (¬x.electedLarger ∧ ¬x.otherExclusionSameIssue ∧ x.totalFaceAfterAggregation≤1000000)) := by
 simp [faceAmount,ExclusionLaw.sameAnswer v];grind
theorem limits_and_prohibitions (x : Producer) (v : Bool) :
 some (smallBond x)=some v ↔
 let n:=x.costs.net
 (v ↔ faceAmount x ∧ 20*x.facilityIncludingPermittedPriorRedemptions≥19*n ∧ x.facilityIncludingPermittedPriorRedemptions≤n ∧
  (earlyIssue x.status ∨ (x.productionIncludingEligibleFarmers≤n ∧ 20*x.productionIncludingEligibleFarmers≥19*n)) ∧
  100*x.familyResidence<5*n ∧ 100*x.serviceCost≤25*n ∧ x.depreciableFarmPropertyForOneUserIncludingPrior≤250000 ∧
  ¬x.anyAbsoluteProhibition ∧ ¬x.oneBeneficiaryOver40m) := by
 simp [ExclusionLaw.sameAnswer v,smallBond,Issue.percentAtLeast];grind
def lightPlant (added day : Nat) : Producer :=
 ⟨10000000,projectDay added day,true,⟨false,false,false,false,10000000,0,0⟩,
 false,9500000,9500000,0,0,0,false,false,false⟩
end TaxLaw.BondLaw
