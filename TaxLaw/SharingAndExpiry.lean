import TaxLaw.CompanyCreditOrder
namespace TaxLaw.ConstructionLaw
open Lean
structure CommonProject where
  override : Bool
  credit : Nat
  costs : List Nat
  taxpayer : Nat
  deriving Repr,ToJson,FromJson
def sharedCosts (x : CommonProject) : Option (Nat × Nat) := do
  let c ← x.costs[x.taxpayer]?
  if !x.override && x.costs.length≥2 && x.costs.sum>0 then
    some (Conform.sharedCost x.credit c x.costs.sum)
  else none
theorem each_in_proportion (x : CommonProject) (v : Nat × Nat) :
   sharedCosts x=some v ↔ ¬x.override ∧ x.costs.length≥2 ∧ x.costs.sum>0 ∧
   ∃ q, x.costs[x.taxpayer]?=some q ∧ v.1=x.credit*q ∧ v.2=x.costs.sum := by
  cases v; simp [sharedCosts,Conform.sharedCost];grind
theorem exact_whole (costs : List Nat) (credit : Nat) :
   (costs.map (fun q => (Conform.sharedCost credit q costs.sum).1)).sum=credit*costs.sum := by
  simp only [Conform.sharedCost]
  induction costs with
  | nil => simp
  | cons a as ih => simp [Nat.mul_add,ih]

structure EntityRoom where
  otherwiseAllowedIncludingCarry : Nat
  regularWithEntity : Nat
  regularWithoutEntity : Nat
  attributableAndDirectOrIndirectDisregardedOwner : Bool
  carryAvailableUnderDEF : Bool
  deriving Repr,ToJson,FromJson
def independentlyLimited (x : EntityRoom) : Option (Nat × Nat) :=
 if !x.attributableAndDirectOrIndirectDisregardedOwner then none
 else
   let k:=Conform.disregardedCap x.otherwiseAllowedIncludingCarry x.regularWithEntity x.regularWithoutEntity
   some (k,if x.carryAvailableUnderDEF then x.otherwiseAllowedIncludingCarry-k else 0)
theorem cap_per_entity (x : EntityRoom) (v : Nat × Nat) :
 independentlyLimited x=some v ↔ x.attributableAndDirectOrIndirectDisregardedOwner ∧
  v.1≤x.otherwiseAllowedIncludingCarry ∧
  (v.1=0 ∨ v.1+x.regularWithoutEntity≤x.regularWithEntity) ∧
  (v.1=x.otherwiseAllowedIncludingCarry ∨ v.1+x.regularWithoutEntity≥x.regularWithEntity) ∧
  (x.carryAvailableUnderDEF → v.1+v.2=x.otherwiseAllowedIncludingCarry) ∧
  (¬x.carryAvailableUnderDEF → v.2=0) := by
  cases v; simp [independentlyLimited,Conform.disregardedCap];grind

inductive Remaining where
 | nonoperative (override earlierLawAllowsRemainder : Bool)
 | passThrough (override fiscalPartnershipOrS lastOperativeOrigin entitled
      firstOwnerYearOnOrAfter sunsetAfterEnactment : Bool)
 | sEligible (override : Bool)
 deriving Repr,ToJson,FromJson
inductive Survives where
 | underLastProvisions | firstTaxableYearOnly | computeAtSCorpLimitBoth
 deriving Repr,ToJson,DecidableEq
def retainedAuthority : Remaining → Option Survives
 | .nonoperative o c => if !o && c then some .underLastProvisions else none
 | .passThrough o f l e a w => if Conform.passedFinalYear o f l e a && w then
     some .firstTaxableYearOnly else none
 | .sEligible o => if !o then some .computeAtSCorpLimitBoth else none
theorem each_limit (x : Remaining) (v : Survives) :
 retainedAuthority x=some v ↔
 (x=.nonoperative false true ∧ v=.underLastProvisions) ∨
 (x=.passThrough false true true true true true ∧ v=.firstTaxableYearOnly) ∨
 (x=.sEligible false ∧ v=.computeAtSCorpLimitBoth) := by
 cases x <;> simp [retainedAuthority,Conform.passedFinalYear] <;> grind
end TaxLaw.ConstructionLaw
