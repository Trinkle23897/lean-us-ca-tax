import TaxLaw.HearingAndVote
namespace TaxLaw.BondLaw
open Lean
open Alt (Purpose)
open Issue
structure SharedTests where
 assessed : General
 classKind : Purpose
 number142 : Nat
 proceeds : Nat
 net : Nat
 deriving Repr,FromJson,ToJson
-- §144(c)(8) removes the 25% land limit but leaves the farm
-- prohibition and first-time farmer exception in place. It does
-- not remove land from the separate economic-life test.
def assignedGeneral (x : SharedTests) :=
 if x.classKind==.redevelopment then {x.assessed with countedAcquisitionLand:=0} else x.assessed
def facilityNo (x : SharedTests) :=
 if let .exemptFacility _:=x.classKind then x.number142 else 0
def tests (x : SharedTests) :=
 x.net>0 && shared (assignedGeneral x) x.classKind (facilityNo x) x.proceeds x.net
def noFirstFour (p : Purpose) :=
 p==.mortgage || p==.veteranMortgage || p==.studentLoan
def GeneralRule (x : SharedTests) : Prop :=
 let g:=x.assessed
 let p:=x.classKind
 x.net>0 ∧ ¬g.otherProhibitedFacilities ∧ g.issuerAndHostPublicApproval ∧
 (p=.charity501c3 ∨ ¬g.healthClub) ∧
 (if (p=.mortgage ∨ p=.veteranMortgage) ∧ x.proceeds≤20000000
    then 200*g.costsFinanced≤7*x.proceeds else 50*g.costsFinanced≤x.proceeds) ∧
 (noFirstFour p ∨
  ((averaged (g,x.net) ∨ g.maturityException) ∧ (p=.charity501c3 ∨
   (¬g.substantialUserOrRelated ∧ ¬g.existingPersonalPropertyNotExcepted ∧ (∀ b∈g.existingBuildings, rehabilitated b) ∧
    (facilityNo x=13 ∨ (¬g.nonexceptedFarmland ∧ (p=.redevelopment ∨ 4*g.countedAcquisitionLand<x.net)))))))
theorem selective_waivers (x : SharedTests) (v : Bool) :
 some (tests x)=some v ↔ (v ↔ GeneralRule x) := by
 by_cases h:x.classKind=.redevelopment <;>
 simp [tests,shared,assignedGeneral,GeneralRule,averaged,ages,noFirstFour,ExclusionLaw.sameAnswer v,h] <;>grind
def landDistrict : SharedTests :=
 let a:={(rent 180000).general with countedAcquisitionLand:=4500000,financedLand:=4500000,landLifeWeight:=4500000, nonLandAssetTerms:=[⟨300,5000000⟩]}
 ⟨a,.redevelopment,0,10000000,10000000⟩
theorem farm_rule_survives :
 tests landDistrict ∧ ¬tests {landDistrict with classKind:=.smallIssue} ∧
 ¬tests {landDistrict with assessed:={landDistrict.assessed with nonexceptedFarmland:=true}} := by decide +kernel
theorem ordinary_and_waste (x : FinancingLaw.GovernmentLease) :
 FinancingLaw.treatAsOwner true x ↔ FinancingLaw.treatAsOwner false x ∨
 (x.bindingIrrevocableNoCreditOrDepreciation ∧ x.purchaseOnlyAtFMVWhenExercised ∧ x.termMonths≤240) := by
 simp [FinancingLaw.treatAsOwner,ownedLease];grind
end TaxLaw.BondLaw
