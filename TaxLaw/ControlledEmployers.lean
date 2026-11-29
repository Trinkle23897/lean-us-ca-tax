import TaxLaw.LegacyTargetWages
namespace TaxLaw.StateCreditLaw
open Lean
/-- Parent-subsidiary limb only. Percentages are basis points on adjusted
    denominators after the cross-holding exclusions and applicable attribution.
    The parent must also qualify in its own right for one affiliate. -/
structure ShareTest where
  affiliateVote : Nat
  affiliateValue : Nat
  parentVote : Nat
  parentValue : Nat
  deriving Repr,ToJson,FromJson

structure Companies where
  stockAndChainVerified : Bool
  nonParent : List ShareTest
  deriving Repr,ToJson,FromJson

def validShares (x : ShareTest) :=
  max (max x.affiliateVote x.affiliateValue) (max x.parentVote x.parentValue) ≤ 10000
  deriving Decidable

def stockGate (employment : Bool) (votes value : Nat) :=
  decide (max votes value≥ if employment then 5001 else 8000)

def parentChain (employment : Bool) (x : Companies) : Option Bool :=
  if x.stockAndChainVerified && x.nonParent.all (fun c => decide (validShares c)) then
   some (x.nonParent.all (fun c => stockGate employment c.affiliateVote c.affiliateValue) &&
         x.nonParent.any (fun c => stockGate employment c.parentVote c.parentValue))
  else none

def requiredShares (employment : Bool) (vote value : Nat) : Prop :=
  if employment then vote>5000 ∨ value>5000 else vote≥8000 ∨ value≥8000

theorem parent_test (employment : Bool) (x : Companies) (v : Bool) :
    parentChain employment x=some v ↔ x.stockAndChainVerified ∧
     (∀ c ∈ x.nonParent, validShares c) ∧
     (v ↔ (∀ c ∈ x.nonParent, requiredShares employment c.affiliateVote c.affiliateValue) ∧
          (∃ c ∈ x.nonParent, requiredShares employment c.parentVote c.parentValue)) := by
  have gate (a b : Nat) : stockGate employment a b ↔ requiredShares employment a b := by
    cases employment <;> simp [stockGate,requiredShares] <;> omega
  cases v <;> simp [parentChain,gate,and_assoc] <;> grind

structure Siblings where
   matchingIndividualEstateOrTrustOwners : Nat
   minimumCoveredVoteOrValue : Nat
   identicalVotingPower : Nat
   identicalValue : Nat
   twoOrMoreAndAttributionReviewed : Bool
   deriving Repr,ToJson,FromJson

def relatedBusinesses (outsidePart : Bool) (x : Siblings) : Option Bool :=
  if !x.twoOrMoreAndAttributionReviewed ||
     max x.identicalVotingPower x.identicalValue > x.minimumCoveredVoteOrValue ||
     x.minimumCoveredVoteOrValue>10000 then none
  else some (x.matchingIndividualEstateOrTrustOwners>0 && x.matchingIndividualEstateOrTrustOwners≤5 &&
      max x.identicalVotingPower x.identicalValue>5000 &&
      (!outsidePart || x.minimumCoveredVoteOrValue≥8000))

theorem identical_owners (outsidePart : Bool) (x : Siblings) (v : Bool) :
    relatedBusinesses outsidePart x=some v ↔
    x.twoOrMoreAndAttributionReviewed ∧ x.minimumCoveredVoteOrValue≤10000 ∧
    x.identicalVotingPower≤x.minimumCoveredVoteOrValue ∧ x.identicalValue≤x.minimumCoveredVoteOrValue ∧
    (v ↔ (0<x.matchingIndividualEstateOrTrustOwners ∧ x.matchingIndividualEstateOrTrustOwners≤5) ∧
        (x.identicalVotingPower>5000 ∨ x.identicalValue>5000) ∧
        (outsidePart → x.minimumCoveredVoteOrValue≥8000)) := by
  cases v <;> simp [relatedBusinesses] <;> grind

inductive AllocationBasis where
 | integratedPayroll | fiduciaryIncome | exemptNo521 | special46Rule
 deriving DecidableEq,Repr,ToJson,FromJson

structure GroupClaim where
  basis : AllocationBasis
  amountCents : Nat
  total : Nat
  member : Nat
  exemptVeteranPayrollTest : Bool
  deriving Repr,ToJson,FromJson

/-- Exact numerator, denominator, and referral to 3111(e). An income
    tax allocation precedes the claimant's own section 38 limitations. -/
def workShare (x : GroupClaim) : Option (Nat × Nat × Bool) :=
  match x.basis with
  | .exemptNo521 => some (0,1,x.exemptVeteranPayrollTest)
  | .special46Rule => none
  | _ => if x.total>0 && x.member≤x.total then some (x.amountCents*x.member,x.total,false) else none

theorem allocate_or_refer (x : GroupClaim) (v : Nat × Nat × Bool) :
    workShare x=some v ↔
    (x.basis=.exemptNo521 ∧ v=(0,1,x.exemptVeteranPayrollTest)) ∨
    ((x.basis=.integratedPayroll ∨ x.basis=.fiduciaryIncome) ∧ x.total>0 ∧ x.member≤x.total ∧
     v.1=x.member*x.amountCents ∧ v.2.1=x.total ∧ ¬v.2.2) := by
  obtain ⟨a,b,c⟩ := v
  cases h : x.basis <;> simp [workShare,h,Nat.mul_comm] <;> grind

def twoCompanies (vote : Nat) : Companies := ⟨true,[⟨vote,0,vote,0⟩]⟩
end TaxLaw.StateCreditLaw
