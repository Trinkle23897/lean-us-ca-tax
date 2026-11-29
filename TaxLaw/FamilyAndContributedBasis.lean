import TaxLaw.PartnerBookAndCost
namespace TaxLaw.MembersLaw
open Lean
open FirmPartner
open California (Date)

structure InsideLoss where
  contributedBasis : Nat
  contributionFMV : Nat
  contributorOrSuccessor : Bool
  otherBasisByRegulation : Option Nat
  cashMethodPayableOrAccruedUnpaid : Bool
  deriving Repr,ToJson,FromJson

def markVariation (x : InsideLoss) :=
  let loss := x.contributedBasis-x.contributionFMV
  let cost := if loss == 0 || x.contributorOrSuccessor then x.contributedBasis
    else x.otherBasisByRegulation.getD x.contributionFMV
  ((x.contributionFMV:Int)-x.contributedBasis,if x.contributorOrSuccessor then loss else 0,
   cost,x.cashMethodPayableOrAccruedUnpaid)

theorem distinguish_owner (x : InsideLoss) (v : Int × Nat × Nat × Bool) :
    some (markVariation x) = some v ↔ v.1 + x.contributedBasis = x.contributionFMV ∧
    v.2.1 = (if x.contributorOrSuccessor then (-v.1).toNat else 0) ∧
    v.2.2.1 = (if v.1 < 0 ∧ ¬x.contributorOrSuccessor then
         x.otherBasisByRegulation.getD x.contributionFMV else x.contributedBasis) ∧
    v.2.2.2 = x.cashMethodPayableOrAccruedUnpaid := by
  rcases v with ⟨_,_,_,_⟩;simp [markVariation];grind

def distributedOK (q : Mixing) :=
  q.transfer.valid && q.distributed.valid && q.distributed.stamp ≥ q.transfer.stamp &&
    (ISO.afterMonths q.transfer 84).valid && q.distributed.stamp != (ISO.afterMonths q.transfer 84).stamp &&
    q.dueWithExtension.valid && q.qualifiedReplacement.all (·.valid) &&
    q.qualifyingExemptAmount ≤ q.gainLossAssignedAtFairValue.natAbs

def deemedResult (q : Mixing) :=
  let v := precontribution q
  if distributedOK q then some (v,v != 0) else none

def timelyInKind (q : Mixing) :=
  ∃ d, q.qualifiedReplacement = some d ∧ q.distributed.stamp ≤ d.stamp ∧
     d.stamp ≤ q.dueWithExtension.stamp ∧ civilDay d ≤ civilDay q.distributed+180
theorem replacement_deadline (q : Mixing) : replaceable q ↔ timelyInKind q := by
  unfold replaceable timelyInKind
  cases q.qualifiedReplacement <;> simp [and_assoc]

theorem recognition_and_adjustment (q : Mixing) (v : Int × Bool) :
    deemedResult q = some v ↔ distributedOK q ∧
      ((q.sameOwner ∨ ¬before q.distributed q.transfer 7) → v.1 = 0) ∧
      (¬q.sameOwner → before q.distributed q.transfer 7 →
        (¬timelyInKind q → v.1 = q.gainLossAssignedAtFairValue) ∧
        (timelyInKind q → v.1 = q.gainLossAssignedAtFairValue +
           (if q.gainLossAssignedAtFairValue < 0 then (q.qualifyingExemptAmount : Int)
             else -(q.qualifyingExemptAmount : Int)))) ∧
      (v.2 ↔ v.1 ≠ 0) := by
  rw [←replacement_deadline]
  rcases v with ⟨a,b⟩
  by_cases h : distributedOK q
  · have limit : q.qualifyingExemptAmount ≤ q.gainLossAssignedAtFairValue.natAbs := by
      simp only [distributedOK,Bool.and_eq_true,decide_eq_true_eq] at h
      exact h.2
    simp only [deemedResult,h,↓reduceIte,true_and,Option.some.injEq,Prod.mk.injEq,precontribution]
    grind
  · simp [deemedResult,h]

inductive Relative where | spouse | ancestor | descendant | trustPrimarilyForThem | other
  deriving Repr,ToJson,FromJson,DecidableEq
structure FamilySale where
  purchasedFrom : Option Relative
  otherwiseGift : Bool
  valueOfInterest : Nat
  doneeAllocation : Nat
  unallowedDonorCompensationShift : Nat
  disproportionateCapitalShareAfterCompensation : Nat
  absentForMilitaryService : Bool
  deriving Repr,ToJson,FromJson

def giftOfInterest (q : FamilySale) :=
  q.otherwiseGift || q.purchasedFrom.any (· != .other)
def shareGiven (q : FamilySale) :=
  let excess := q.unallowedDonorCompensationShift+q.disproportionateCapitalShareAfterCompensation
  if !giftOfInterest q || excess > q.doneeAllocation then none else
    some (q.valueOfInterest,q.doneeAllocation-excess,q.absentForMilitaryService)

theorem two_reallocations (q : FamilySale) (v : Nat × Nat × Bool) :
    shareGiven q = some v ↔
    (q.otherwiseGift ∨ ∃ f, q.purchasedFrom=some f ∧ f≠.other) ∧
    v.1=q.valueOfInterest ∧
    v.2.1+q.unallowedDonorCompensationShift+q.disproportionateCapitalShareAfterCompensation=q.doneeAllocation ∧
    v.2.2=q.absentForMilitaryService := by
  rcases v with ⟨_,_,_⟩
  cases h : q.purchasedFrom <;> simp [shareGiven,giftOfInterest,h] <;> grind

def replacementCase (d : Nat) : Mixing :=
  ⟨⟨2020,4,30⟩,⟨2025,1,1⟩,false,-8200,some (California.Statute.plusDays d ⟨2025,1,1⟩),⟨2026,4,15⟩,3600⟩
end TaxLaw.MembersLaw
