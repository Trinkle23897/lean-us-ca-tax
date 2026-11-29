import TaxLaw.RetirementContributionLimit
namespace TaxLaw.RetirementLaw
open Lean
inductive ContributionClass where
  | cashToOwnPlan | endowment (insurancePortion : Nat)
  | plan501c18 (includibleCompensation415 : Nat)
  | inKind | employerSEP | simple | rollover | inherited | roth
  deriving Repr, DecidableEq, ToJson, FromJson

/-- Maximum eligible for further testing, not an allowance. For
    (b)(3) the contribution and compensation are the year's totals. -/
def eligible219 (q : ContributionClass × Nat) : Option Nat :=
  let cash := q.2
  match q.1 with
  | .cashToOwnPlan => some cash
  | .endowment life => if life ≤ cash then some (cash-life) else none
  | .plan501c18 w => some (min cash (min 7000 (w/4)))
  | _ => some 0

def PossibleDeduction (q : ContributionClass × Nat) (n : Nat) :=
  match q.1 with
  | .cashToOwnPlan => n = q.2
  | .endowment life => life+n = q.2
  | .plan501c18 w => n ≤ q.2 ∧ n ≤ 7000 ∧ n*4 ≤ w ∧
                        (n = q.2 ∨ n=7000 ∨ w < (n+1)*4)
  | _ => n = 0

theorem exempt_classes_and_insurance (q : ContributionClass × Nat) (n : Nat) :
    eligible219 q = some n ↔ PossibleDeduction q n := by
  cases k:q.1 <;> simp [PossibleDeduction,eligible219,k] <;> omega

structure UnusedRoom where
  annualMaximumDeduction : Nat
  contributedBeforeDeemingWithoutRollover : Nat
  excess4973b2IgnoringC : Nat
  excessiveDeductionInClosedYear : Nat
  deriving Repr, ToJson, FromJson

def useEarlier (x : UnusedRoom) :=
  let applied := min (x.annualMaximumDeduction-x.contributedBeforeDeemingWithoutRollover)
                 x.excess4973b2IgnoringC
  (applied,applied-x.excessiveDeductionInClosedYear)

theorem closed_year_limits_deduction (x : UnusedRoom) (v : Nat × Nat) :
    some (useEarlier x) = some v ↔
    let unused := x.annualMaximumDeduction-x.contributedBeforeDeemingWithoutRollover
    v.1 ≤ unused ∧ v.1 ≤ x.excess4973b2IgnoringC ∧
    (v.1 = unused ∨ v.1 = x.excess4973b2IgnoringC) ∧
    v.2+min x.excessiveDeductionInClosedYear v.1 = v.1 := by
  cases v; simp [useEarlier]; omega

/-- Amounts under §219 with and without subsection (g), immediately
    BEFORE an election to forego otherwise deductible contributions. -/
structure DesignationLimit where
  withoutPhaseout : Nat
  withPhaseout : Nat
  otherwiseDeductibleGivenUp : Nat
  indexed219b : Nat
  includibleCompensation : Nat
  qualifiedDifficultyOfCareExcluded131 : Nat
  electCareIncrease : Bool
  deriving Repr, ToJson, FromJson

def careIncrease (q : DesignationLimit) :=
  if q.electCareIncrease then
    min q.qualifiedDifficultyOfCareExcluded131 (q.indexed219b-q.includibleCompensation) else 0

def nondeductibleLimit (q : DesignationLimit) : Option Nat :=
  if q.otherwiseDeductibleGivenUp > q.withPhaseout || q.withPhaseout > q.withoutPhaseout ||
     q.withoutPhaseout > q.indexed219b then none
  else some (q.withoutPhaseout-q.withPhaseout+q.otherwiseDeductibleGivenUp+careIncrease q)

theorem care_requires_shortfall (q : DesignationLimit) (n : Nat) :
    nondeductibleLimit q = some n ↔
      q.otherwiseDeductibleGivenUp ≤ q.withPhaseout ∧
      q.withPhaseout ≤ q.withoutPhaseout ∧ q.withoutPhaseout ≤ q.indexed219b ∧
      n+(q.withPhaseout-q.otherwiseDeductibleGivenUp) = q.withoutPhaseout +
        if q.electCareIncrease ∧ q.includibleCompensation < q.indexed219b
        then min (q.indexed219b-q.includibleCompensation) q.qualifiedDifficultyOfCareExcluded131
        else 0 := by
  simp [nondeductibleLimit,careIncrease]; grind

def careProvider : DesignationLimit := ⟨2000,2000,500,7000,2000,5600,true⟩
end TaxLaw.RetirementLaw
