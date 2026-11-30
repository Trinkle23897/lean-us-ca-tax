import TaxLaw.ReadingEveryParagraph
import TaxLaw.EarningsTests
import TaxLaw.EducationCredits
import TaxLaw.TaxProcedureDecisions
namespace TaxLaw.HouseholdCreditsLaw
open TaxLaw.CodeConstructionLaw (Norm clause Judgment judge three_judgments Plan sentence Judgments decidePlan coveredRows readPlan right_section_only claimAt decision_at every_effect_iff every_paragraph_answered Interpretation interpretationOf CoversSource every_answer_on_record)
open Lean
open TaxLaw.ReturnsAndCollectionLaw (resolve permits Resolution casesFor resolve_by_cases prescribed_effect)
open TaxCode.Individual (Filing)

-- Distributions may be split into included and rolled-over portions.
inductive DistributionCode where
  | ordinary | loan72p | excess401k8 | excess401m6 | excess402g2
  | dividend404k | refund408d4 | conversion408Ad3
  deriving Repr,FromJson,ToJson,DecidableEq

structure RetirementCash where
  received : California.Date
  bySpouse : Bool
  jointWithSameSpouseThatYear : Bool
  entityOfContributableType : Bool
  distribution : Nat
  nontaxableTransferOrRollover : Nat
  treatment : DistributionCode
  deriving Repr,FromJson,ToJson

def increment8880 (p : RetirementCash) :=
  if p.entityOfContributableType && p.treatment == .ordinary then
    p.distribution - p.nontaxableTransferOrRollover else 0

structure Saver where
  ageDecember31 : Nat
  section151AllowedToAnother : Bool
  fullTimeOrFarmTrainingMonths152f2 : Nat
  ownABLE : Nat := 0
  contribution219e : Nat := 0
  deferral402g3 : Nat := 0
  governmental457b : Nat := 0
  voluntary4974c : Nat := 0
  deriving Repr,ToJson,FromJson

def before2027 (s : Saver) :=
  s.contribution219e+s.deferral402g3+s.governmental457b+s.voluntary4974c
def contributionLine (s : Saver) : PersonalCredit.Saving :=
  ⟨s.ageDecember31,s.section151AllowedToAnother,s.fullTimeOrFarmTrainingMonths152f2 ≥ 5,
    s.ownABLE + before2027 s⟩

structure Contributions where
  filing : Filing
  income : ReturnAGI
  first : Saver
  spouse : Option Saver
  distributions : List RetirementCash
  dueWithExtensions : California.Date
  remainingNonrefundableCapacity : Nat
  deriving Repr,FromJson,ToJson

def bothPersons (c : Contributions) := c.first::c.spouse.toList
def usable8880 (c : Contributions) :=
  ((c.filing == .mfj) == c.spouse.isSome) && c.dueWithExtensions.valid &&
  c.dueWithExtensions.year>2025 &&
  (bothPersons c).all (·.fullTimeOrFarmTrainingMonths152f2 ≤ 12) &&
  c.distributions.all (fun p => p.received.valid && p.nontaxableTransferOrRollover ≤ p.distribution &&
     (!p.bySpouse || c.spouse.isSome) &&
     (p.received.year  !=  2025 || p.jointWithSameSpouseThatYear == (c.filing == .mfj)))

def savingContext (c : Contributions) : PersonalCredit.SavingYear :=
  ⟨c.filing,c.income.withExclusions,contributionLine c.first,c.spouse.map contributionLine,
   c.dueWithExtensions,c.distributions.map (fun p =>
    ⟨p.received,p.bySpouse,p.jointWithSameSpouseThatYear,increment8880 p⟩)⟩

def matchingDistributions (c : Contributions) :=
  c.distributions.filter (fun p => 20230101 ≤ p.received.stamp &&
       p.received.stamp < c.dueWithExtensions.stamp)
def countsForBoth (c : Contributions) (p : RetirementCash) :=
  c.filing == .mfj && p.jointWithSameSpouseThatYear

def saverAllowance (c : Contributions) :=
  if usable8880 c then
    some (min c.remainingNonrefundableCapacity (PersonalCredit.saver (savingContext c)).toNat)
  else none

def transitionDistribution (same : Bool) : Contributions :=
   let one : Saver := ⟨34,false,0,0,1001,0,0,0⟩
   let paid : RetirementCash := ⟨⟨2023,1,1⟩,true,same,true,1000,600,.ordinary⟩
   ⟨.mfj,⟨46000,0,0,0⟩,one,some one,[paid],⟨2026,10,15⟩,2000⟩

theorem same_spouse_twice :
   saverAllowance (transitionDistribution true)=some 601 ∧
   saverAllowance (transitionDistribution false)=some 801 ∧
   saverAllowance {transitionDistribution true with distributions:=[]}=some 1001 :=
   by decide +kernel

theorem no_reduction_for_rollover (p : RetirementCash)
    (h : p.nontaxableTransferOrRollover=p.distribution ∨ p.treatment ≠ .ordinary) :
    increment8880 p=0 := by
  rcases h with h | h <;> simp [increment8880,h]

theorem ceiling_saver (c : Contributions) (v : Nat) (h : saverAllowance c=some v) :
    v ≤ c.remainingNonrefundableCapacity := by
  unfold saverAllowance at h
  split at h <;> simp at h
  omega

-- Section 25B(b)(3) rounds the increase to the nearest $500. Inputs are
-- the official §1(f)(3) adjustment over 2005 as a positive-denominator ratio.
def adjusted25B (basis rateNumerator denominator : Nat) : Option Nat :=
  if denominator=0 then none
  else some (basis + 500 * ((basis*rateNumerator + 250*denominator) / (500*denominator)))

theorem increase_in_500s (basis a b out : Nat) (h : adjusted25B basis a b=some out) :
    ∃ n : Nat, out=basis+500*n := by
  unfold adjusted25B at h
  split at h
  · contradiction
  · exact ⟨_,(Option.some.inj h).symm⟩
end TaxLaw.HouseholdCreditsLaw
