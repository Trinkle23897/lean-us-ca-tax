import TaxLaw.SharesOfPooledIncome
namespace TaxLaw.FiduciaryLaw
open Lean
/-- §584(h). Holdings reported after §1563 group aggregation
    and required look-through. Report the two maxima excluding
    government securities, but include them in the denominator. -/
structure Reorganization584 where
  fund : Pool
  substantiallyAllToRICsStockOnlyIgnoringAssumptions : Bool
  distributeSolelyInExchangeForFundInterests : Bool
  denominatorExGovernment : Nat
  governmentSecurities : Nat
  maximumSingleIssuer : Nat
  maximumUpToFive : Nat
  aggregateBasisGivenUp : Nat
  liabilities357d : Nat
  participantBasisAfterPreExchangeGainAdjustment : Nat
  deriving Repr, ToJson, FromJson

def total584 (q : Reorganization584) := q.denominatorExGovernment+q.governmentSecurities
def exchange584 (q : Reorganization584) :=
    common584 q.fund && q.substantiallyAllToRICsStockOnlyIgnoringAssumptions &&
    q.distributeSolelyInExchangeForFundInterests && total584 q>0 &&
    q.maximumSingleIssuer≤q.maximumUpToFive && q.maximumUpToFive≤q.denominatorExGovernment &&
    4*q.maximumSingleIssuer ≤ total584 q && 2*q.maximumUpToFive ≤ total584 q

structure Carries584 where
  fundGain : Nat
  acquiredAssetsBasis : Nat
  participantExchangeGainLoss : Int
  basisStock : Nat
  deriving Repr, ToJson, DecidableEq

def amounts584 (q : Reorganization584) : Option Carries584 :=
  if !exchange584 q then none else
    let g := q.liabilities357d - q.aggregateBasisGivenUp
    some ⟨g,q.aggregateBasisGivenUp+g,0,q.participantBasisAfterPreExchangeGainAdjustment⟩

theorem excess_liabilities (q : Reorganization584) (v : Carries584) :
   amounts584 q=some v ↔ exchange584 q ∧ v.participantExchangeGainLoss=0 ∧
     v.acquiredAssetsBasis=max q.aggregateBasisGivenUp q.liabilities357d ∧
     v.fundGain+q.aggregateBasisGivenUp=v.acquiredAssetsBasis ∧
     v.basisStock=q.participantBasisAfterPreExchangeGainAdjustment := by
  cases v
  simp [amounts584];grind

/-- Asset basis *increase* uses the relative FMVs of assets
    received by each company. The participant's stock basis
    uses the relative FMVs of the shares received. Return
    exact numerators and their common denominator. -/
def perCompany (q : Nat × List Nat) : Option (List Nat × Nat) :=
   if q.2.sum=0 then none else some (q.2.map (fun a => q.1*a),q.2.sum)

theorem relative_values (q : Nat × List Nat) (v : List Nat × Nat) :
   perCompany q = some v ↔
     v.2=q.2.sum ∧ v.2>0 ∧ v.1=q.2.map (fun a => q.1*a) ∧ v.1.sum=q.1*v.2 := by
  have distrib (n : Nat) (a : List Nat) : (a.map (n * ·)).sum=n*a.sum := by
    induction a with
    | nil => simp
    | cons b l h => simp [h,Nat.mul_add]
  cases v
  simp [perCompany];grind

def pooledShares (government : Nat) : Reorganization584 :=
   ⟨pooledFund true,true,true,600,government,250,500,300,405,190⟩
theorem include_government_assets :
    amounts584 (pooledShares 400)=some ⟨105,405,0,190⟩ ∧ amounts584 (pooledShares 399)=none ∧
    perCompany (105,[4,2,1])=some ([420,210,105],7) := by decide +kernel
end TaxLaw.FiduciaryLaw
