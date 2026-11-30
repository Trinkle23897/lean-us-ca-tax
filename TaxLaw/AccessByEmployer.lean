import TaxLaw.ProjectCreditTerms
import TaxLaw.AccessCredit

namespace TaxLaw.BusinessCreditsLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)

/-- Include predecessors and all §52 employers. For each worker count
    calendar weeks meeting the 30-hour test in the prior taxable year. -/
structure AccessYear where
  federalElection : Bool
  stateElection : Bool
  receipts : Nat
  returnsAndAllowances : Nat
  qualifyingWeeks : List Nat
  shortPriorYear : Bool
  adjustedPriorTests : Option (Nat × Nat)
  costs : List Incentives.AccessExpense
  groupCreditShareBps : Nat
  passthroughRemainingCreditLimit : Nat
  capitalCredit : Nat
  groupAndCostAllocationVerified : Bool
  deriving Repr, ToJson, FromJson

def actualFirmSize (x : AccessYear) :=
  (x.receipts-x.returnsAndAllowances, (x.qualifyingWeeks.filter (Incentives.fullTime 30)).length)
def accessFacts (x : AccessYear) : Incentives.Access :=
  let prior := if x.shortPriorYear then x.adjustedPriorTests.getD (actualFirmSize x) else actualFirmSize x
  ⟨x.federalElection,x.stateElection,prior.1,prior.2,x.costs,x.groupAndCostAllocationVerified⟩
def shareOfAccess (x : AccessYear) :=
  min x.passthroughRemainingCreditLimit
    (DRD.ratio x.groupCreditShareBps 10000 (Incentives.earnedAccess false (accessFacts x)))
def accessKnown (x : AccessYear) :=
  x.groupAndCostAllocationVerified && x.groupCreditShareBps ≤ 10000 &&
    x.passthroughRemainingCreditLimit ≤ 5000 && x.capitalCredit ≤ shareOfAccess x &&
    x.qualifyingWeeks.all (· ≤ 53) && (!x.shortPriorYear || x.adjustedPriorTests.isSome) &&
    x.costs.all (fun c => match c.kind with
     | .barrier d => d.valid && d.year ≤ 2025
     | _ => true)

def accessClass : Incentives.AccessKind → Nat
  | .barrier _ => 1
  | .interpreterOrAuralMeans => 2
  | .readerBrailleOrVisualMeans => 3
  | .adaptiveEquipment => 4
  | .similarServiceModificationMaterialOrEquipment => 5
  | .other => 0
def acceptedFor (x : AccessYear) (category : Nat) :=
  let expenses := x.costs.filter (fun e => Incentives.accepted e && accessClass e.kind == category)
  (expenses.map Incentives.AccessExpense.cost).sum

theorem access_member_ceiling (x : AccessYear) (ok : accessKnown x) : shareOfAccess x ≤ 5000 := by
  simp only [accessKnown,Bool.and_eq_true,decide_eq_true_eq] at ok
  unfold shareOfAccess
  omega

def communityStudio (weeks : Nat) : AccessYear :=
  ⟨true,true,1100000,99999,weeks :: List.replicate 30 20,false,none,
    (Incentives.accessibleOffice 5 30).plan.annualCosts,10000,5000,0,true⟩

theorem small_firm_elections :
    shareOfAccess (communityStudio 19) = 5000 ∧ shareOfAccess (communityStudio 20) = 0 ∧
    shareOfAccess {(communityStudio 20) with returnsAndAllowances := 100000} = 5000 ∧
    Incentives.earnedAccess true (accessFacts (communityStudio 19)) = 125 := by decide +kernel

def businessAccessRows (x : AccessYear) : CreditRows :=
  let z := accessFacts x
  let k := accessKnown x
  let a := k && Incentives.small z && x.federalElection
  let n := shareOfAccess x
  let total := Incentives.total z
  let classCost := fun i => [money a (acceptedFor x i)]
  [[money k n,rateWhen a 5000,money a (Incentives.accessAmounts total).1,
    requireReview (!k) "Verify prior-year group data, control, aggregated costs, allocation and capital share."],
   [note a "Electing eligible business."],
   [note (k && Incentives.small z) "Meets at least one prior-year size test."],
   [money (k && z.previousNetGroupReceipts ≤ 1000000) z.previousNetGroupReceipts],
   [countWhen (k && z.previousNetGroupReceipts > 1000000 && z.previousGroupFullTimeCount ≤ 30)
       z.previousGroupFullTimeCount],
   [note x.federalElection "Form 8826 election."],
   [countWhen k (actualFirmSize x).2],
   [note a "Apply federal access expense definition."],
   [money a total],[money a total],
   classCost 1,classCost 2,classCost 3,classCost 4,classCost 5,
   [note a "Include only reasonable and necessary expenditures."],
   [money a (acceptedFor x 1),note a "For barrier removal, require service by November 5, 1990."],
   [note a "Establish required accessibility standards."],
   [note k "Apply aggregation and allocation rules."],
   [note k "Use disability definition under the 1990 ADA at enactment."],
   [money k (Incentives.earnedAccess false z)],
   [rateWhen k x.groupCreditShareBps],
   [money k x.passthroughRemainingCreditLimit],
   [requireReview (x.shortPriorYear && x.adjustedPriorTests.isNone) "Obtain prescribed short-year adjustments."],
   [money k (actualFirmSize x).1],
   [note k "Include predecessor receipts and employees."],
   [money a n],
   [money a (n-x.capitalCredit),note a "Disallow overlapping credits."],
   [money a x.capitalCredit],
   [note k "Treasury implements apportionment and eligibility."]]

inductive AccessCostIssue where
  | accessGroup (q : AccessYear)
  deriving Repr, ToJson, FromJson
def accessibleFirmPlan : AccessCostIssue → Plan CreditEffect
  | .accessGroup x => ⟨"US:44",businessAccessRows x⟩
abbrev accessFirmsRule := readPlan accessibleFirmPlan
theorem accessFirms_cases (k : String) (x : AccessCostIssue) (v : Judgments CreditEffect) :
    resolve (accessFirmsRule k) x = some v ↔ permits (accessFirmsRule k) x v :=
  prescribed_effect _ _ _
end TaxLaw.BusinessCreditsLaw
