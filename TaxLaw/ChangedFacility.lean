import TaxLaw.OccupancyLapse
namespace TaxLaw.BondLaw
open Lean
-- One overlapping portion, person and accrual period. Count
-- the same interest only once when multiple triggers apply.
-- Cases other than absent require a separately substantiated
-- remedial action recognized under the applicable regulation.
inductive Remedy where
 | absent
 | other
 | redeemed (delay : Nat)
 | alternativeFacilityUse
 | allDispositionProceedsSpentOnQualifyingPurpose (delay : Nat)
 deriving DecidableEq,Repr,FromJson,ToJson
def cured (x : Remedy × Nat × Bool) :=
 match x.1 with
 | .redeemed n=> n≤90 && x.2.1≤n
 | .allDispositionProceedsSpentOnQualifyingPurpose n=> n≤90 || x.2.1>n
 | .alternativeFacilityUse=>!x.2.2
 | _=>false
theorem differing_cures (x : Remedy × Nat × Bool) (v : Bool) :
 some (cured x)=some v ↔
 (v ↔ match x.1 with
     | .redeemed n=>x.2.1≤n ∧ n<91
     | .allDispositionProceedsSpentOnQualifyingPurpose n=>n<x.2.1 ∨ n<91
     | .alternativeFacilityUse=>¬x.2.2
     | _=>False) := by
 cases h:x.1 <;>simp [cured,h,ExclusionLaw.sameAnswer v] <;>grind
structure ChangeOfUse where
 requiredPart : Bool
 remedyForThisAction : Remedy
 daysAfterAction : Nat
 purportedPrivateExemptCharityAndUsedInOutsideBusiness : Bool
 stillCharitablyOwned : Bool
 purportedPrivateExemptFacilityNotHousingOrSmallAndNotAuthorizedUse : Bool
 purportedPrivateExemptWithRequiredOwnershipLost : Bool
 purportedSmallNoLongerQualified : Bool
 attributableIncome : Nat
 marketRent : Nat
 -- First amount determined under the applicable allocation
 -- rule. Add the incremental common areas only absent remedy.
 interestOnAffectedPortion : Nat
 otherCommonAreaInterestOfAffectedUser : Nat
 amountsPayableForUseInstead? : Option Nat
 deriving Repr,FromJson,ToJson
def lost3 (x : ChangeOfUse) :=
 x.purportedPrivateExemptCharityAndUsedInOutsideBusiness && !cured (x.remedyForThisAction,x.daysAfterAction,false)
def lost4 (x : ChangeOfUse) :=
 x.purportedPrivateExemptFacilityNotHousingOrSmallAndNotAuthorizedUse && !cured (x.remedyForThisAction,x.daysAfterAction,true)
def lost5 (x : ChangeOfUse) :=
 x.purportedPrivateExemptWithRequiredOwnershipLost && !cured (x.remedyForThisAction,x.daysAfterAction,false)
def barByUse (x : ChangeOfUse) :=
 x.requiredPart && (lost3 x || lost4 x || lost5 x)
def useInterest (x : ChangeOfUse) :=
 let a:=x.interestOnAffectedPortion+(if barByUse x && x.remedyForThisAction == .absent then x.otherCommonAreaInterestOfAffectedUser else 0)
 min a (x.amountsPayableForUseInstead?.getD a)
def changedUse (x : ChangeOfUse) :=
 (if barByUse x || x.purportedSmallNoLongerQualified then useInterest x else 0,
  if x.requiredPart && lost3 x && x.stillCharitablyOwned then some (max x.marketRent x.attributableIncome) else none)
theorem one_portion_one_charge (x : ChangeOfUse) (v : Nat × Option Nat) :
 some (changedUse x)=some v ↔
 (v.1=if x.purportedSmallNoLongerQualified ∨ ((lost3 x ∨ lost4 x ∨ lost5 x) ∧ x.requiredPart)
       then useInterest x else 0) ∧
 (if x.stillCharitablyOwned ∧ lost3 x ∧ x.requiredPart
  then v.2=some (max x.attributableIncome x.marketRent)
  else v.2=none) := by
 rcases v with ⟨a,b⟩;simp [changedUse,barByUse];grind
theorem substituted_rent (x : ChangeOfUse) (n : Nat) (r : x.amountsPayableForUseInstead?=some n) :
 (changedUse x).1≤n ∧ (changedUse x).1≤x.interestOnAffectedPortion+x.otherCommonAreaInterestOfAffectedUser := by
 simp [changedUse,useInterest,r];grind
def lab (r : Remedy) : ChangeOfUse :=
 ⟨true,r,60,true,true,false,false,false,820,1200,700,320,some 820⟩
theorem ninety_days :
 changedUse (lab (.allDispositionProceedsSpentOnQualifyingPurpose 90))=(0,none) ∧
 changedUse (lab (.allDispositionProceedsSpentOnQualifyingPurpose 91))=(700,some 1200) ∧
 changedUse (lab .absent)=(820,some 1200) := by decide +kernel
end TaxLaw.BondLaw
