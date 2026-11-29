import TaxLaw.PublicServiceCredits
namespace TaxLaw.RetirementLaw
open Lean
/-- Size includes the predecessor, group members and all employees
    counted under the eligibility rule. Benefit accruals are covered
    by the three-year test. §408(p)(2)(E)(i) says (iii); IRS Notice
    2024-02, Q&A E-1 n.3 identifies the description at (iv).
    Validity of the SIMPLE and filing of the election are supplied. -/
structure SimpleEmployer where
  eligibleEmployerAndSimplePlan : Bool
  sameWorker401a403a403bPlanInPreviousThreeTaxYearsBeforeFirstYear : Bool
  lastYearCompensation : List Nat
  yearsSinceLastWithin25 : Option Nat
  graceEligibleWithoutAcquisitionOrSimilarTransaction : Bool
  electedProperly : Bool
  deriving Repr, ToJson, FromJson

def qualifiedCount (x : SimpleEmployer) :=
  (x.lastYearCompensation.filter (5000 ≤ ·)).length

def within25 (x : SimpleEmployer) :=
  qualifiedCount x ≤ 25 ||
   (x.graceEligibleWithoutAcquisitionOrSimilarTransaction &&
       x.yearsSinceLastWithin25.any (fun n => n ≥ 1 && n ≤ 2))

inductive SimpleRule where
  | standard | automatic | electedWithHigherEmployerContribution
  deriving Repr, DecidableEq, ToJson, FromJson

def simpleRule (x : SimpleEmployer) : Option SimpleRule :=
  if !x.eligibleEmployerAndSimplePlan then none
  else if x.sameWorker401a403a403bPlanInPreviousThreeTaxYearsBeforeFirstYear then some .standard
  else if within25 x then some .automatic
  else if x.electedProperly then some .electedWithHigherEmployerContribution
  else some .standard

def SmallOrTransition (x : SimpleEmployer) :=
  qualifiedCount x ≤ 25 ∨ (x.graceEligibleWithoutAcquisitionOrSimilarTransaction ∧
    x.yearsSinceLastWithin25 ∈ [some 1,some 2])

def SimpleApplies (x : SimpleEmployer) (v : SimpleRule) :=
  x.eligibleEmployerAndSimplePlan ∧
    (v = .automatic ↔ SmallOrTransition x ∧ ¬x.sameWorker401a403a403bPlanInPreviousThreeTaxYearsBeforeFirstYear) ∧
    (v = .electedWithHigherEmployerContribution ↔ x.electedProperly ∧ ¬SmallOrTransition x ∧
       ¬x.sameWorker401a403a403bPlanInPreviousThreeTaxYearsBeforeFirstYear)

theorem automatic_before_election (x : SimpleEmployer) (v : SimpleRule) :
    simpleRule x = some v ↔ SimpleApplies x v := by
  have small : within25 x ↔ SmallOrTransition x := by
    cases h:x.yearsSinceLastWithin25 <;> simp [within25,SmallOrTransition,h]
    grind
  cases v <;> simp [simpleRule,SimpleApplies,←small] <;> grind

/-- Normal matching percentage or nonelective percentage for this
    choice, before any special election to vary the matching rate,
    compensation cap or additional voluntary contributions. -/
def standardPercentages (e : SimpleRule) :=
  if e == .electedWithHigherEmployerContribution then (4,3) else (3,2)

theorem elected_match (e : SimpleRule) (v : Nat × Nat) :
    some (standardPercentages e) = some v ↔
    (v = (4,3) ∧ e = .electedWithHigherEmployerContribution) ∨
    (v = (3,2) ∧ e ∈ [SimpleRule.standard,.automatic]) := by
  cases e <;> simp [standardPercentages] <;> grind

def growingFirm (years : Nat) : SimpleEmployer :=
  ⟨true,false,4999 :: List.replicate 26 5000,some years,true,true⟩
end TaxLaw.RetirementLaw
