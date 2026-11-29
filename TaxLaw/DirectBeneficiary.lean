import TaxLaw.ResidentialCharities
namespace TaxLaw.BondLaw
open Lean
inductive DebtOfFacility where
 | exemptFacility | small | redevelopment | charity | qualifiedHospital
 | oldIndustrialBefore141 | wouldBeIndustrialIfNotCharity (coveredByFormer4to6 : Bool) | other
 deriving DecidableEq,Repr,FromJson,ToJson
structure PriorTaxFree where
 category : DebtOfFacility
 takenUnder103b2BeforeReformAndNot141a : Bool
 outstandingAllocatedAmountToRelatedGroup : Nat
 redeemedFromLaterNetProceeds : Bool
 advanceRefunding : Bool
 net : Nat
 hospitalUse : Nat
 allocatedForNonhospital : Nat
 deriving Repr,FromJson,ToJson
def kept (x : PriorTaxFree) := !x.redeemedFromLaterNetProceeds || x.advanceRefunding
def countsSmall (x : PriorTaxFree) :=
 [.exemptFacility,.small,.redevelopment].contains x.category || x.takenUnder103b2BeforeReformAndNot141a
def countsCharity (x : PriorTaxFree) :=
 x.category==.charity || (x.category==.wouldBeIndustrialIfNotCharity false && 10*x.hospitalUse < 9*x.net)
def earlierBalance (c : Bool) (x : PriorTaxFree) :=
 if !kept x then 0 else
 if c then if countsCharity x then x.allocatedForNonhospital else 0 else
 if countsSmall x then x.outstandingAllocatedAmountToRelatedGroup else 0
theorem outstanding_group (c : Bool) (x : PriorTaxFree) (v : Nat) :
 some (earlierBalance c x)=some v ↔
 if x.redeemedFromLaterNetProceeds ∧ ¬x.advanceRefunding then v=0 else
 if c then
   if x.category=.charity ∨ (x.category=.wouldBeIndustrialIfNotCharity false ∧ 100*x.hospitalUse<90*x.net)
   then v=x.allocatedForNonhospital else v=0
 else if x.takenUnder103b2BeforeReformAndNot141a ∨ x.category=.exemptFacility ∨ x.category=.small ∨ x.category=.redevelopment
   then v=x.outstandingAllocatedAmountToRelatedGroup else v=0 := by
 simp [earlierBalance,kept,countsSmall,countsCharity];grind
-- Default allocation for the related group as one person.
-- Use owner fraction if owner, even where also a principal user.
structure Recipient where
 issued : California.Date
 service : California.Date
 firstDay : California.Date
 lastDay : California.Date
 ownerFraction? : Option Nat
 principalUserFraction? : Option Nat
 whole : Nat
 face : Nat
 prior : List PriorTaxFree
 deriving Repr,FromJson,ToJson
def starts (x : Recipient) :=
 if x.issued.stamp ≥ x.service.stamp then x.issued else x.service
def inWindow (x : Recipient) :=
 x.firstDay.stamp < (ISO.afterMonths (starts x) 36).stamp && x.lastDay.stamp ≥ (starts x).stamp
def stake (x : Recipient) := x.ownerFraction?.orElse (fun _ => x.principalUserFraction?)
def ceilingFor (c : Bool) := if c then 150000000 else 40000000
def oldBalances (c : Bool) (x : Recipient) := (x.prior.map (earlierBalance c)).sum
def tooLarge (c : Bool) (x : Recipient) :=
 inWindow x && (stake x).any (fun p=> p*x.face+x.whole*oldBalances c x> x.whole*ceilingFor c)
theorem ownership_controls (c : Bool) (x : Recipient) (v : Bool) :
 some (tooLarge c x)=some v ↔ (v ↔
 x.lastDay.stamp ≥ max x.service.stamp x.issued.stamp ∧
 x.firstDay.stamp < (ISO.afterMonths (starts x) 36).stamp ∧
 ∃ p, (x.ownerFraction?=some p ∨ (x.ownerFraction?=none ∧ x.principalUserFraction?=some p)) ∧
       p*x.face+x.whole*oldBalances c x> x.whole*ceilingFor c) := by
 have h:(starts x).stamp=max x.service.stamp x.issued.stamp:=by unfold starts;split <;>omega
 unfold tooLarge inWindow stake
 cases x.ownerFraction? <;> cases x.principalUserFraction? <;>
   simp [h,ExclusionLaw.sameAnswer v] <;> grind
def timesAndFraction (x : Recipient) :=
 [x.firstDay,x.lastDay,x.issued,x.service].all California.Date.valid &&
 x.firstDay.stamp ≤ x.lastDay.stamp && x.whole>0 &&
 x.ownerFraction?.all (· ≤ x.whole) && x.principalUserFraction?.all (· ≤ x.whole)
def overMaximum (c : Bool) (x : Recipient) :=
 if timesAndFraction x then some (tooLarge c x) else none
theorem maximum_or_missing (c : Bool) (x : Recipient) (v : Bool) :
 overMaximum c x=some v ↔ timesAndFraction x ∧
 (v ↔ inWindow x ∧ ∃ p, stake x=some p ∧ x.whole*ceilingFor c<p*x.face+x.whole*oldBalances c x) := by
 unfold overMaximum tooLarge
 cases stake x <;> simp [ExclusionLaw.sameAnswer v]
def beneficiary (owner : Nat) : Recipient :=
 ⟨⟨2022,3,2⟩,⟨2023,4,5⟩,⟨2026,4,4⟩,⟨2026,12,30⟩,some owner,some 100,100,10000000,
 [⟨.small,false,36000000,true,true,39000000,0,36000000⟩]⟩
end TaxLaw.BondLaw
