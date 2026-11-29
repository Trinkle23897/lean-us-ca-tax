import TaxLaw.FirstYearsOfTrust
namespace TaxLaw.FiduciaryLaw
open Lean
open TrustIncome (Allocated Increase qualifyCount)
deriving instance Repr, ToJson, FromJson for Increase

/-- Ordinary US beneficiary, no pre-death or special treaty
    adjustments or exempt interest. Supply the five earlier years,
    and tax increases actually recomputed on the stated addition,
    after credits under §667(d). Use whole-dollar Form 4970 lines. -/
structure Refigured where
  amounts : List Allocated
  additionUsedInRecomputations : Nat
  fiveReturns : List Increase
  eligibilityYearsCreditsAndTiesConfirmed : Bool
  deriving Repr, ToJson, FromJson

structure PartialTax where
  trustYears : Nat
  incomeAddedToEach : Nat
  increaseTimesYears : Nat
  usCreditOnly : Nat
  additional : Nat
  deriving DecidableEq, Repr, ToJson

def recomputationsFit (q : Refigured) :=
  q.eligibilityYearsCreditsAndTiesConfirmed &&
    qualifyCount q.amounts>0 && q.fiveReturns.length==5 &&
    q.additionUsedInRecomputations==TrustIncome.taxableShare q.amounts

def increaseTotal (x : Refigured) :=
  ((TrustIncome.middle x.fiveReturns).map Increase.verifiedAdditionalAfterCredits).sum

def inThreeYears (x : Refigured) : Option PartialTax :=
  if !recomputationsFit x then none else
    let n := qualifyCount x.amounts
    some ⟨n,TrustIncome.taxableShare x.amounts,DRD.ratio 1 3 (increaseTotal x)*n,
       (x.amounts.map Allocated.usTaxes).sum,TrustIncome.added x.amounts x.fiveReturns⟩

theorem average_of_middle_three (x : Refigured) (v : PartialTax) :
    inThreeYears x=some v ↔
    x.eligibilityYearsCreditsAndTiesConfirmed ∧ x.fiveReturns.length=5 ∧
    v.trustYears=qualifyCount x.amounts ∧ 0<v.trustYears ∧
    v.incomeAddedToEach=TrustIncome.taxableShare x.amounts ∧
    v.incomeAddedToEach=x.additionUsedInRecomputations ∧
    v.increaseTimesYears=((increaseTotal x+1)/3)*v.trustYears ∧
    v.usCreditOnly=(x.amounts.map Allocated.usTaxes).sum ∧
    v.additional+min v.usCreditOnly v.increaseTimesYears=v.increaseTimesYears := by
  have factor (m : Nat) : DRD.ratio 1 3 m = (m+1)/3 := by simp [DRD.ratio]
  cases v
  simp [inThreeYears,recomputationsFit,TrustIncome.added, factor,increaseTotal]
  grind

def fiveYears : Refigured :=
  ⟨[⟨4,100,10,0⟩,⟨2,700,90,0⟩],450,
    [⟨45000,54⟩,⟨110000,108⟩,⟨60000,99⟩,⟨0,0⟩,⟨65000,99⟩],true⟩

theorem exactly_one_quarter_counts :
    inThreeYears fiveYears=some ⟨2,450,168,100,68⟩ ∧
    inThreeYears {fiveYears with amounts:=[⟨4,99,10,0⟩,⟨2,701,90,0⟩]}=none ∧
    qualifyCount [⟨4,99,10,0⟩,⟨2,701,90,0⟩]=1 := by decide +kernel
end TaxLaw.FiduciaryLaw
