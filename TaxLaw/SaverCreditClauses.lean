import TaxLaw.ReadingEveryParagraph
import TaxLaw.SavingsAndRollovers
import TaxLaw.TaxProcedureDecisions
namespace TaxLaw.HouseholdCreditsLaw
open TaxLaw.CodeConstructionLaw (Norm clause Judgment judge three_judgments Plan sentence Judgments decidePlan coveredRows readPlan right_section_only claimAt decision_at every_effect_iff every_paragraph_answered Interpretation interpretationOf CoversSource every_answer_on_record)
open Lean
open TaxLaw.ReturnsAndCollectionLaw (resolve permits Resolution casesFor resolve_by_cases prescribed_effect)
open TaxCode.Individual (Filing)

inductive RetirementQuestions where
  | retirementSavings (annual : Contributions)
  deriving Repr,ToJson,FromJson

inductive SavingsResult where
  | credit2025 (afterLimit : Option Nat)
  | rate (percent : Int)
  | ceilingTiers (values : Int × Int × Int)
  | selected (byPerson : List Bool)
  | amounts (byPerson : List Nat)
  | conditionsOnDistributions (which : List Bool)
  | annualIncome (dollars : Int)
  | rule (text : String)
  deriving DecidableEq,Repr,ToJson

open TaxCode.Individual.D (saverEligible saverPercent saverTiers saverJoint)

def qualifiedSaver (p : Saver) :=
  saverEligible p.ageDecember31 p.section151AllowedToAnother (p.fullTimeOrFarmTrainingMonths152f2≥5)
def statutorySaver : RetirementQuestions → Plan SavingsResult
 | .retirementSavings c =>
  let available := usable8880 c
  let us := bothPersons c
  let tier := saverTiers c.filing
  let m := c.income.withExclusions
  let adjusted := savingContext c
  let yearly := matchingDistributions c
  let selection := fun test => clause available False (SavingsResult.selected (us.map test))
  let component := fun (n : Saver → Nat) => clause available False
       (SavingsResult.amounts (us.map fun p => if qualifiedSaver p then n p else 0))
  let distribution := fun (test : RetirementCash → Bool) =>
       clause available False (SavingsResult.conditionsOnDistributions (yearly.map test))
  let instruction := fun t => clause True False (SavingsResult.rule t)
  ⟨"US:25B",[
     [clause True False (.credit2025 (saverAllowance c)),
      instruction "Cap each person's contributions net of distributions at $2,000 for 2025."],
     [clause available False (.rate (saverPercent c.filing m))],
     [clause (c.filing = .mfj) False (.ceilingTiers tier)],
     [clause (m≤tier.1) False (.rate 50)],
     [clause (tier.1<m ∧ m≤tier.2.1) False (.rate 20)],
     [clause (tier.2.1<m ∧ m≤tier.2.2) False (.rate 10)],
     [clause (tier.2.2<m) False (.rate 0)],
     [clause (c.filing ≠ .mfj) False (.ceilingTiers tier)],
     [clause (c.filing = .hoh) False (.ceilingTiers tier)],
     [clause (c.filing ≠ .mfj ∧ c.filing ≠ .hoh) False (.ceilingTiers tier)],
     [clause True False (.ceilingTiers saverJoint)],
     [clause True False (.ceilingTiers (30000,32500,50000))],
     [instruction "Multiply original amounts by §1(f)(3) increase with base year 2005."],
     [instruction "Round each increase to nearest $500 before filing-status adjustments."],
     [selection qualifiedSaver],
     [selection (·.ageDecember31≥18)],
     [selection (fun s => s.section151AllowedToAnother || s.fullTimeOrFarmTrainingMonths152f2≥5)],
     [selection (·.section151AllowedToAnother)],
     [selection (·.fullTimeOrFarmTrainingMonths152f2≥5)],
     [instruction "Use eligible individuals' listed contributions, then apply distributions."],
     [component (fun p => (contributionLine p).qualifyingDeferralsIRAOwnABLEAndVoluntary)],
     [component (·.ownABLE)],
     [component before2027],
     [component (·.contribution219e)],
     [component (fun p => p.deferral402g3+p.governmental457b)],
     [component (·.deferral402g3)],
     [component (·.governmental457b)],
     [component (·.voluntary4974c)],
     [clause available False (.amounts
       (PersonalCredit.adjustment8880 adjusted false ::
       (c.spouse.toList.map fun _ => PersonalCredit.adjustment8880 adjusted true)))],
     [instruction "Count receipts from the two preceding tax years through the day before the extended due date."],
     [distribution (fun p => p.received.year==2025)],
     [distribution (fun p => p.received.year<2025)],
     [distribution (fun p => p.received.year>2025)],
     [distribution (fun p => p.treatment  !=  .ordinary)],
     [distribution (fun p => p.treatment  !=  .ordinary && p.treatment  !=  .conversion408Ad3)],
     [distribution (fun p => p.treatment == .conversion408Ad3)],
     [distribution (countsForBoth c)],
     [clause True False (.annualIncome m)],
     [instruction "Preserve the contribution in investment in the contract under §72 despite this credit."]]⟩

theorem three_adjusted_rates (f : Filing) (x y : Int) (increased : x≤y) :
    saverPercent f y ≤ saverPercent f x := by
  unfold saverPercent
  cases saverTiers f with | mk a more => cases more; simp only; split <;> omega

theorem saver_eligible_test (p : Saver) :
    qualifiedSaver p ↔ p.ageDecember31≥18 ∧ ¬p.section151AllowedToAnother ∧
      p.fullTimeOrFarmTrainingMonths152f2<5 := by
  simp [qualifiedSaver,saverEligible,and_assoc]

abbrev RetirementQuestionsOutcome := Judgments SavingsResult
abbrev annualSaverRule := readPlan statutorySaver

theorem annualSaver_cases (k : String) (x : RetirementQuestions) (v : RetirementQuestionsOutcome) :
    resolve (annualSaverRule k) x=some v ↔ permits (annualSaverRule k) x v :=
  prescribed_effect (annualSaverRule k) x v
end TaxLaw.HouseholdCreditsLaw
