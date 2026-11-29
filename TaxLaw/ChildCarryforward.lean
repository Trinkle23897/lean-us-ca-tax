import TaxLaw.AdoptionDollars
namespace TaxLaw.ExclusionLaw
open Lean
open PersonalCredit
structure DecadeAmounts where
 year : Nat
 increaseFrom2001bp : Nat
 increaseFrom2024bp : Nat
 deriving Repr,ToJson,FromJson
def childLimits (x : DecadeAmounts) : Option (Nat × Nat × Nat) :=
 if x.year<2025 then none else some
 (Norms.indexedTen 10000 x.increaseFrom2001bp,
  Norms.indexedTen 150000 x.increaseFrom2001bp,Norms.refundLimit x.year x.increaseFrom2024bp)
theorem two_index_years (x : DecadeAmounts) (v : Nat × Nat × Nat) :
 childLimits x=some v ↔ x.year≥2025 ∧
   v.1=Norms.indexedTen 10000 x.increaseFrom2001bp ∧
   v.2.1=Norms.indexedTen 150000 x.increaseFrom2001bp ∧
   (if x.year≥2026 then v.2.2=Norms.indexedTen 5000 x.increaseFrom2024bp
    else v.2.2=5000) := by
 rcases v with ⟨a,b,c⟩;simp [childLimits,Norms.refundLimit];grind
-- Oldest nonrefundable credit first. In 2025, applications
-- are taken first from 2020. Its unused portion then expires.
def carriedChild (x : List Nat × Nat) : Option (Nat × List Nat) :=
 if x.1.length=6 then
  let left:=unspent x.2 x.1
  some (left.headD 0,left.tail)
 else none
theorem expired_and_live (x : List Nat × Nat) (v : Nat × List Nat) :
 carriedChild x=some v ↔ v.2.length=5 ∧
 unspent x.2 x.1=v.1::v.2 ∧ v.1+v.2.sum=x.1.sum-x.2 := by
 have h:=fifo x.1 x.2
 rcases v with ⟨e,b⟩
 cases l:unspent x.2 x.1 <;> simp [carriedChild,l] at * <;> grind

-- §17052.25 with expenses already matched per minor
-- and the statewide custody and decree tests verified.
def localAdoption (x : Adoption) := adoptionCA x
theorem state_decree (x : Adoption) (v : Nat) :
 some (localAdoption x)=some v ↔
 (if x.domestic ∧ x.californiaPublicCustodyAndDecree8612 ∧ x.minorCitizenOrLegalResident ∧
       x.finalYear=some 2025 then
    v=min 2500 ((((x.costs.filter (fun c => c.year≤2025 && c.kind != .other)).map atOwnCost).sum+1)/2)
  else v=0) := by
 have h (n : Nat) : (California.adoption [n]).toNat=min 2500 ((n+1)/2) := by
   simp only [California.adoption,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
                 California.percent,California.nearest];omega
 simp [localAdoption,adoptionCA,h,stateCost];grind

structure ClaimPeriod where
 allowed : Nat
 deductibleOfSameCosts : Nat
 deductibleOther : Nat
 availableNetTaxes : List Nat
 deriving Repr, ToJson, FromJson
def toLaterState (x : ClaimPeriod) :=
 (Norms.outstanding x.allowed x.availableNetTaxes,
  Norms.stateDeduction23 x.deductibleOfSameCosts x.deductibleOther x.allowed)
theorem no_state_expiration (x : ClaimPeriod) (v : Nat × Nat) :
 some (toLaterState x)=some v ↔
 v.1+min x.allowed x.availableNetTaxes.sum=x.allowed ∧
 v.2+min x.deductibleOfSameCosts x.allowed=x.deductibleOfSameCosts+x.deductibleOther := by
 have r:=Norms.claiming_across_years x.allowed x.deductibleOfSameCosts x.deductibleOther x.availableNetTaxes
 cases v;simp [toLaterState];grind
end TaxLaw.ExclusionLaw
