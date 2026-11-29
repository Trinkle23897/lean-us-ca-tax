import TaxLaw.ChurchAccounts
namespace TaxLaw.ProtectedLaw
open Lean
open Fringe
deriving instance Repr,ToJson,FromJson for ForeignOfficial
-- OfficialServices means compensation in the specified capacity as
-- employee. Inquiry under California §17146 is confined to countries.
def foreignPay (ca : Bool) (x : ForeignOfficial) :=
 if (!ca || x.foreignGovernment) && diplomatic x then some x.compensation else none
theorem reciprocity_and_citizenship (ca : Bool) (x : ForeignOfficial) (v : Nat) :
 foreignPay ca x=some v ↔
 x.officialServices ∧ ¬x.controlledCommercialEntity ∧ (x.usCitizen → x.philippinesCitizen) ∧
 ((x.foreignGovernment ∧ x.comparableAndReciprocal ∧ ¬x.primarilyCommercialActivity) ∨
  (¬ca ∧ ¬x.foreignGovernment ∧ x.internationalOrganization)) ∧ v=x.compensation := by
 simp [foreignPay,diplomatic];grind

-- State Department certificate to Treasury for one country
-- and the US official services performed in it.
def stateToTreasury (x : Bool × String × String) :=
 if x.1 then some x.2 else none
theorem counterpart (x : Bool × String × String) (v : String × String) :
 stateToTreasury x=some v ↔ x.1=true ∧ v.1=x.2.1 ∧ v.2=x.2.2 := by
 simp [stateToTreasury];grind

structure LandStatus where
 inCalifornia : Bool
 country18USC1151 : Bool
 unitedStatesTrustOrRestrictedForTribes : Bool
 deriving Repr,ToJson,FromJson
def region (p : LandStatus) := p.inCalifornia && (p.country18USC1151 || p.unitedStatesTrustOrRestrictedForTribes)
structure MemberPay where
 year : Nat
 memberOfFederallyRecognizedCATribe : Bool
 whereLives : LandStatus
 sourceOfPortion : LandStatus
 otherwiseIncludibleEarned32c2 : Nat
 deriving Repr,ToJson,FromJson
def tribePay (x : MemberPay) :=
 if x.year≥2018 && x.memberOfFederallyRecognizedCATribe && region x.whereLives && region x.sourceOfPortion
 then some x.otherwiseIncludibleEarned32c2 else none
theorem two_places (x : MemberPay) (v : Nat) :
 tribePay x=some v ↔
 x.year>2017 ∧ x.memberOfFederallyRecognizedCATribe ∧
 (∀ p ∈ [x.whereLives,x.sourceOfPortion], p.inCalifornia ∧
     (p.country18USC1151 ∨ p.unitedStatesTrustOrRestrictedForTribes)) ∧ v=x.otherwiseIncludibleEarned32c2 := by
 simp [tribePay,region];grind

-- Special agent of a federal or state taxing agency, automobile use.
-- Routed to officer rules under §§132 and 274 without a dollar conclusion.
def equivalentOfficer (x : Bool × Bool × Bool) : Option (Nat × Nat) :=
 if x.1 && (x.2.1 || x.2.2) then some (132,274) else none
theorem same_officer_rules (x : Bool × Bool × Bool) (v : Nat × Nat) :
 equivalentOfficer x=some v ↔ x.1 ∧ (x.2.1 ∨ x.2.2) ∧ v=(132,274) := by
 simp [equivalentOfficer];grind

structure Hotline where
 governmentAuthorized : Bool
 establishedByGovernment : Bool
 establishedByPrivateExempt23701dNonprofit : Bool
 directReportCrimeToFounderOrDesignatedGovernment : Bool
 employedByCreator : Bool
 employedByOperator : Bool
 employedByRewardContributor : Bool
 rewardReceived : Nat
 deriving Repr,ToJson,FromJson
def callReward (x : Hotline) :=
 if x.governmentAuthorized && x.directReportCrimeToFounderOrDesignatedGovernment &&
   (x.establishedByGovernment || x.establishedByPrivateExempt23701dNonprofit) &&
   !(x.employedByCreator || x.employedByOperator || x.employedByRewardContributor)
 then some x.rewardReceived else none
theorem employer_test (x : Hotline) (v : Nat) :
 callReward x=some v ↔ x.governmentAuthorized ∧ x.directReportCrimeToFounderOrDesignatedGovernment ∧
   (x.establishedByGovernment ∨ x.establishedByPrivateExempt23701dNonprofit) ∧
   ¬x.employedByCreator ∧ ¬x.employedByOperator ∧ ¬x.employedByRewardContributor ∧ v=x.rewardReceived := by
 simp [callReward];grind

def dualCitizen (philippines : Bool) : ForeignOfficial :=
 ⟨true,true,false,true,philippines,true,false,false,62000⟩
def whereEarned (here : Bool) : MemberPay :=
 ⟨2025,true,⟨true,true,false⟩,⟨here,false,true⟩,5000⟩
def rewardClaim (employee : Bool) : Hotline :=
 ⟨true,false,true,true,false,false,employee,5000⟩
end TaxLaw.ProtectedLaw
