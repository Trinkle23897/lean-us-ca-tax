import TaxLaw.WhoFundsThePlan
namespace TaxLaw.RetirementLaw
open Lean
/-- §412(c)(1),(4)-(6), ordinary DB plans. Inputs include
    determination of hardship under the appropriate standard and
    all procedural conditions. Prior waiver years are those within
    the preceding fourteen years. This computes eligibility and a
    ceiling only. The Secretary decides whether to grant relief. -/
inductive FundingDB where
  | company | collective | cooperative
  deriving Repr, DecidableEq, ToJson, FromJson

structure WaiverRequest where
  kind : FundingDB
  contributingEmployers : Nat
  qualifyingHardshipEmployers : Nat
  adverseToParticipantsInAggregate : Bool
  noticesSecurityOpportunityAndComments : Bool
  timelyFifteenthThirdMonthAndGroupTest : Bool
  yearsWaivedOfPriorFourteen : Nat
  minimum : Nat
  amountFromPriorWaiver : Nat
  deriving Repr, ToJson, FromJson

def allowsWaiver (p : WaiverRequest) :=
  let n := p.contributingEmployers
  let k := p.qualifyingHardshipEmployers
  p.adverseToParticipantsInAggregate && p.noticesSecurityOpportunityAndComments &&
    (p.kind == .collective || p.timelyFifteenthThirdMonthAndGroupTest) &&
    p.yearsWaivedOfPriorFourteen < (if p.kind == .collective then 5 else 3) &&
    (if p.kind == .company then k>0 else 10*k ≥ n)

def waiverCeiling (p : WaiverRequest) : Option Nat :=
  if p.amountFromPriorWaiver > p.minimum || p.contributingEmployers=0 ||
    p.qualifyingHardshipEmployers > p.contributingEmployers || p.yearsWaivedOfPriorFourteen>14 then none
  else some (if allowsWaiver p then p.minimum-p.amountFromPriorWaiver else 0)

def MayWaive (x : WaiverRequest) :=
  x.adverseToParticipantsInAggregate ∧ x.noticesSecurityOpportunityAndComments ∧
  (x.kind=.collective ∨ x.timelyFifteenthThirdMonthAndGroupTest) ∧
  ((x.kind=.collective ∧ x.yearsWaivedOfPriorFourteen + 1 ≤ 5) ∨
    (x.kind≠.collective ∧ x.yearsWaivedOfPriorFourteen + 1 ≤ 3)) ∧
  (x.kind=.company → 0 < x.qualifyingHardshipEmployers) ∧
  (x.kind≠.company → 100*x.qualifyingHardshipEmployers ≥ 10*x.contributingEmployers)

theorem no_renewal_of_waived_amount (p : WaiverRequest) (v : Nat) :
    waiverCeiling p = some v ↔
      p.amountFromPriorWaiver ≤ p.minimum ∧ 0 < p.contributingEmployers ∧
      p.qualifyingHardshipEmployers ≤ p.contributingEmployers ∧ p.yearsWaivedOfPriorFourteen ≤ 14 ∧
      ((MayWaive p ∧ v+p.amountFromPriorWaiver=p.minimum) ∨ (¬MayWaive p ∧ v=0)) := by
  have granted : allowsWaiver p ↔ MayWaive p := by
    cases h:p.kind <;> simp [allowsWaiver,MayWaive,h,and_assoc] <;> grind
  simp [waiverCeiling,←granted];grind

/-- Include the increment if all pending requests were granted.
    The million-dollar exception is strict. -/
def underSecurityMinimum (x : Nat × Nat × Nat) :=
  decide (x.1+x.2.1+x.2.2<1000000)

theorem outstanding_installments (q : Nat × Nat × Nat) (v : Bool) :
    some (underSecurityMinimum q)=some v ↔
     (v=false ↔ 1000000 ≤ q.1+q.2.1+q.2.2) := by
  cases v <;> simp [underSecurityMinimum]

/-- A covered amendment to benefits, accrual or vesting. Window
    membership for the most recent §412(d)(2) reduction includes
    any applicable calendar conventions. -/
structure IncreaseDuringWaiver where
  increasesLiabilityAsSpecified : Bool
  waiverOr431d433dInForce : Bool
  multiemployer : Bool
  reductionWithinPrevious12Months : Bool
  reductionOver12Within24Months : Bool
  reasonableDeMinimisAsDetermined : Bool
  onlyRepeals412d2 : Bool
  requiredForQualification : Bool
  deriving Repr, ToJson, FromJson

def restrictedIncrease (a : IncreaseDuringWaiver) :=
  a.increasesLiabilityAsSpecified && (a.waiverOr431d433dInForce || a.reductionWithinPrevious12Months ||
   (a.multiemployer && a.reductionOver12Within24Months)) && !a.reasonableDeMinimisAsDetermined &&
      !a.onlyRepeals412d2 && !a.requiredForQualification

theorem void_from_year_of_adoption (x : IncreaseDuringWaiver) (v : Bool) :
    some (restrictedIncrease x) = some v ↔
      (v ↔ x.increasesLiabilityAsSpecified ∧
        (x.waiverOr431d433dInForce ∨ x.reductionWithinPrevious12Months ∨
         (x.multiemployer ∧ x.reductionOver12Within24Months)) ∧
        ¬(x.reasonableDeMinimisAsDetermined ∨ x.onlyRepeals412d2 ∨ x.requiredForQualification)) := by
  cases v <;> simp [restrictedIncrease,and_assoc,or_assoc] <;> grind

def groupDifficulty (prior : Nat) : WaiverRequest :=
  ⟨.collective,50,5,true,true,false,prior,800000,65000⟩
end TaxLaw.RetirementLaw
