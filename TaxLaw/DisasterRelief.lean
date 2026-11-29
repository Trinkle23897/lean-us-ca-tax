import TaxLaw.AdditionalReasons
namespace TaxLaw.ReceiptsLaw
open Lean
open California
-- One fully taxable distribution, no other disaster uses, no
-- repayments modeled here. Includes all earlier uses for this
-- disaster, not just the current plan or year. The plan protection
-- separately counts the §414(b,c,m,o) group.
structure RecoveryFacts where
  eligible402c8B : Bool
  major401Stafford : Bool
  notSolely2020section301 : Bool
  homeInAreaDuringFEMAIncident : Bool
  economicLoss : Bool
  firstIncident : Date
  declaration : Date
  paid : Date
  claimed : Nat
  earlierSameDisaster : Nat
  earlierSameEmployerGroup : Nat
  electCurrent : Bool
  deriving Repr,ToJson,FromJson
def finalDay180 (x : RecoveryFacts) :=
 let later := if x.firstIncident.stamp>x.declaration.stamp then x.firstIncident else x.declaration
 Statute.plusDays 180 (if later.stamp < 20221229 then ⟨2022,12,29⟩ else later)
def affected (x : RecoveryFacts) :=
  x.major401Stafford && x.notSolely2020section301 && x.declaration.stamp>20201227 &&
  x.homeInAreaDuringFEMAIncident && x.economicLoss && x.eligible402c8B &&
  x.paid.stamp ≥ x.firstIncident.stamp && x.paid.stamp < (finalDay180 x).stamp
structure DisasterTax where
  reliefFromAdditionalTax : Nat
  planSafeHarborForThisClaim : Bool
  currentIncomeThirds : Nat
  eachOfNextTwoThirds : Nat
  deriving Repr,ToJson,DecidableEq
def disaster (x : RecoveryFacts) : Option DisasterTax :=
 if !x.firstIncident.valid || !x.declaration.valid || !x.paid.valid2025 then none else
 let e := if affected x then min (22000-x.earlierSameDisaster) x.claimed else 0
 let n := if x.electCurrent then 0 else e
 some ⟨e,affected x && x.claimed+x.earlierSameEmployerGroup≤22000,3*x.claimed-2*n,n⟩
def Relief11 (x : RecoveryFacts) (v : DisasterTax) : Prop :=
 x.firstIncident.valid ∧ x.declaration.valid ∧ x.paid.valid2025 ∧
 (v.planSafeHarborForThisClaim = true ↔ affected x ∧ x.earlierSameEmployerGroup+x.claimed≤22000) ∧
 (if affected x ∧ x.earlierSameDisaster<22000 then
    v.reliefFromAdditionalTax+x.earlierSameDisaster = min (x.claimed+x.earlierSameDisaster) 22000
   else v.reliefFromAdditionalTax=0) ∧
 (if x.electCurrent then v.eachOfNextTwoThirds=0 else v.eachOfNextTwoThirds=v.reliefFromAdditionalTax) ∧
 v.currentIncomeThirds + 2*v.eachOfNextTwoThirds=3*x.claimed
theorem allocated_once (x : RecoveryFacts) (v : DisasterTax) :
 disaster x = some v ↔ Relief11 x v := by
 cases v; cases a : affected x <;> cases b : x.electCurrent <;> simp [disaster,Relief11,a,b] <;> grind (splits := 15)
def fire (days : Nat) : RecoveryFacts :=
 ⟨true,true,true,true,true,⟨2025,1,5⟩,⟨2025,1,8⟩,Statute.plusDays days ⟨2025,1,8⟩,18500,5700,2000,false⟩

-- Paid in 2025. Qualified recovery paid back from the next
-- day through the third anniversary. Direct transfer fiction
-- within 60 days under §402 or §408(d)(3). No claim for the
-- separate home purchase recontribution of §72(t)(8).
structure Repay11 where
  paid : Date
  contributionsThrough : Date
  eligibleBeneficiaryAndRolloverPlan : Bool
  individuallyQualified : Nat
  previouslyRepaid : Nat
  current : Nat
  fromIRA : Bool
  deriving Repr,ToJson,FromJson
def repaid (x : Repay11) : Option (Nat × Nat) :=
 let limit := ISO.afterMonths x.paid 36
 if x.paid.valid2025 && limit.valid && x.contributionsThrough.valid &&
   x.paid.stamp < x.contributionsThrough.stamp && x.contributionsThrough.stamp ≤ limit.stamp &&
   x.eligibleBeneficiaryAndRolloverPlan && x.previouslyRepaid+x.current ≤ x.individuallyQualified then
    some (x.current,if x.fromIRA then 408 else 402)
 else none
theorem direct_within_sixty (x : Repay11) (v : Nat × Nat) :
 repaid x = some v ↔
   x.paid.valid2025 ∧ (ISO.afterMonths x.paid 36).valid ∧ x.contributionsThrough.valid ∧
   x.paid.stamp < x.contributionsThrough.stamp ∧ x.contributionsThrough.stamp ≤ (ISO.afterMonths x.paid 36).stamp ∧
   x.eligibleBeneficiaryAndRolloverPlan ∧ x.previouslyRepaid+v.1 ≤ x.individuallyQualified ∧
   v.1=x.current ∧ (if x.fromIRA then v.2=408 else v.2=402) := by
 cases v;simp [repaid];grind
end TaxLaw.ReceiptsLaw
