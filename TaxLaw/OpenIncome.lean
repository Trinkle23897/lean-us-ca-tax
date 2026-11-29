import TaxLaw.EnumeratedBase
namespace TaxLaw.OrdinaryBase
open Lean
open Lists Definitions
deriving instance Repr, ToJson, FromJson for Source
def item61 : Source → Nat
  | .compensation => 1
  | .business => 2
  | .propertyGain => 3
  | .interest => 4
  | .rents => 5
  | .royalties => 6
  | .dividends => 7
  | .annuities => 8
  | .insuranceEndowment => 9
  | .pensions => 10
  | .discharge => 11
  | .partnership => 12
  | .decedent => 13
  | .estateTrust => 14
  | .other => 0
def incomeMembers := codes 1 14

theorem named_categories (s : Source) :
    Lists.read (.logic .includeAny) incomeMembers
      (matchedFacts incomeMembers (· == item61 s)) =
      if s = .other then .review else .resolved (.test .included) := by
  rw [all_tests _ _ _ (by decide)]
  cases s <;> decide +kernel

structure Portion where
  number : Nat
  source : Source
  incomeBeforeSeparateExclusions : Nat
  amountEstablishedIncome : Option Bool
  federalPartIIIorOtherExclusion : Option Nat
  stateExclusionAfterIndependentReview : Option Nat
  deriving Repr,ToJson,FromJson

def considered (x : Portion) :=
  x.amountEstablishedIncome.orElse (fun _ => if x.source == .other then none else some true)
def exclusion (ca : Bool) (x : Portion) :=
  if ca then x.stateExclusionAfterIndependentReview else x.federalPartIIIorOtherExclusion
def netAmount (ca : Bool) (x : Portion) : Option Nat :=
  if considered x == some true then
    (exclusion ca x).bind (fun n => if n ≤ x.incomeBeforeSeparateExclusions then
      some (included ⟨true,x.source,x.incomeBeforeSeparateExclusions,n⟩) else none)
  else if considered x == some false && x.source == .other then some 0 else none

theorem unknown_not_exempt (ca : Bool) (x : Portion) (unnamed : x.source = .other)
    (need : x.amountEstablishedIncome = none) : netAmount ca x = none := by
  simp [netAmount,considered,unnamed,need]
theorem inclusion_overridden (ca : Bool) (x : Portion) (n : Nat)
    (income : considered x = some true) :
    netAmount ca x = some n ↔ ∃ v, exclusion ca x = some v ∧
       n+v = x.incomeBeforeSeparateExclusions := by
  cases k : exclusion ca x <;> simp [netAmount,income,included,k] <;> grind
theorem common_law (x : Portion)
    (conforming : x.federalPartIIIorOtherExclusion = x.stateExclusionAfterIndependentReview) :
    netAmount false x = netAmount true x := by
  simp [netAmount,exclusion,conforming]

def receiptBook (xs : List Portion) (ca : Bool) :=
  if (xs.map Portion.number).Nodup then
    (xs.mapM (netAmount ca)).map List.sum else none
theorem individual_revenue (xs : List Portion) (ca : Bool) (n : Nat) :
    receiptBook xs ca = some n ↔ (xs.map Portion.number).Nodup ∧
      ∃ ys, xs.mapM (netAmount ca) = some ys ∧ ys.sum=n := by
  cases h : xs.mapM (netAmount ca) <;> simp [receiptBook,h]
end TaxLaw.OrdinaryBase
