import TaxLaw.StateScholarships
namespace TaxLaw.ProtectedLaw
open Lean
open PersonalCredit (unspent fifo)
-- One US individual, one organization. Check any designations,
-- same-state exclusive funding, documents, and carried attributes.
-- Dollar example and ordering under proposed Reg. 1.25F-2.
structure SchoolDonor where
 year : Nat
 usCitizenOrResident : Bool
 calendarYearListedStateAndQualifyingCashConditionsVerified : Bool
 treasuryProposedOrderSelected : Bool
 qualified : Nat
 samePoolNonqualified : Nat
 samePoolStateCredit : Nat
 section26a : Nat
 otherSubpartCreditsNot23Or25D : Nat
 openingOldestToNewest : List Nat
 deriving Repr,ToJson,FromJson
structure UnusedCredit where
 newCreditAlsoBarredUnder170 : Nat
 usedIncludingOldYears : Nat
 expires : Nat
 closingOldestToNewest : List Nat
 deriving Repr,ToJson,DecidableEq
def currentSGO (x : SchoolDonor) :=
 min 1700 (x.qualified-(x.samePoolStateCredit-x.samePoolNonqualified))
def usableSGO (x : SchoolDonor) :=
 x.year≥2027 && x.usCitizenOrResident && x.calendarYearListedStateAndQualifyingCashConditionsVerified &&
 x.treasuryProposedOrderSelected && x.openingOldestToNewest.length==5 &&
 (x.openingOldestToNewest.take (2032-x.year)).sum==0 &&
 x.samePoolStateCredit≤x.qualified+x.samePoolNonqualified
def vintages25F (x : SchoolDonor) := x.openingOldestToNewest++[currentSGO x]
def room25F (x : SchoolDonor) := x.section26a-x.otherSubpartCreditsNot23Or25D
def donor25F (x : SchoolDonor) : Option UnusedCredit :=
 if usableSGO x then
   let left:=unspent (room25F x) (vintages25F x)
   some ⟨currentSGO x,min (vintages25F x).sum (room25F x),left.headD 0,left.tail⟩
 else none
theorem forward_five (x : SchoolDonor) (v : UnusedCredit) :
 donor25F x=some v ↔
 usableSGO x ∧ v.closingOldestToNewest.length=5 ∧
 v.newCreditAlsoBarredUnder170=min 1700 (x.qualified-(x.samePoolStateCredit-x.samePoolNonqualified)) ∧
 v.expires::v.closingOldestToNewest=unspent (room25F x) (vintages25F x) ∧
 v.usedIncludingOldYears+v.expires+v.closingOldestToNewest.sum=(vintages25F x).sum := by
 obtain ⟨total,span⟩:=fifo (vintages25F x) (room25F x)
 cases v
 simp only [donor25F]
 cases h : usableSGO x
 · simp
 · have n : (vintages25F x).length=6 := by
     simp [usableSGO] at h
     simp [vintages25F];grind
   cases e : unspent (room25F x) (vintages25F x) with
   | nil => simp [n,e] at span
   | cons a b =>
      simp [n,e] at span total
      simp [currentSGO];grind
def coordinated (also state : Nat) : SchoolDonor :=
 ⟨2027,true,true,true,2000,also,state,10000,0,[0,0,0,0,0]⟩
def manyYears : SchoolDonor :=
 ⟨2032,true,true,true,2000,0,0,0,0,[100,1000,1000,1500,1500]⟩
def afterExpiry := {manyYears with year:=2033,section26a:=4500,openingOldestToNewest:=[1000,1000,1500,1500,1700]}
theorem proposed_examples :
 donor25F (coordinated 0 400) = some ⟨1600,1600,0,[0,0,0,0,0]⟩ ∧
 donor25F {coordinated 2300 400 with qualified:=1700} = some ⟨1700,1700,0,[0,0,0,0,0]⟩ ∧
 donor25F manyYears = some ⟨1700,0,100,afterExpiry.openingOldestToNewest⟩ ∧
 donor25F afterExpiry = some ⟨1700,4500,0,[0,0,500,1700,1700]⟩ := by decide +kernel
end TaxLaw.ProtectedLaw
