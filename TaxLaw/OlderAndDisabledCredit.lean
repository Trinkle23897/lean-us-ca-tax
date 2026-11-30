import TaxLaw.ReadingEveryParagraph
import TaxLaw.DisabilityComparisons
import TaxLaw.TaxProcedureDecisions
namespace TaxLaw.HouseholdCreditsLaw
open TaxLaw.CodeConstructionLaw (Norm clause Judgment judge three_judgments Plan sentence Judgments decidePlan coveredRows readPlan right_section_only claimAt decision_at every_effect_iff every_paragraph_answered Interpretation interpretationOf CoversSource every_answer_on_record)
open Lean
open TaxLaw.ReturnsAndCollectionLaw (resolve permits Resolution casesFor resolve_by_cases prescribed_effect)
open Subclauses

inductive Older where
  | ageOrDisability (x : AnnualR)
  deriving Repr,FromJson,ToJson

inductive ScheduleAnswer where
  | underSection22 (wholeDollars : Nat)
  | matchesSchedule (allowed : Option Nat)
  | reviewSpouse
  | halfDollars (amount : Nat)
  | dollars (amount : Nat)
  | byAdult (qualifies : List Bool)
  | components (amounts : List Nat)
  | satisfies (condition : Bool)
  | instruction (rule : String)
  deriving Repr,ToJson,DecidableEq

def adults (x : AnnualR) := x.adult::x.onJointReturn.toList
def twoPresent (x : AnnualR) := (x.filing7703 == .mfj) == x.onJointReturn.isSome
def exclusionLines (x : AnnualR) := (adults x).flatMap (·.excluded)
def entitlement22 (x : AnnualR) :=
  twoPresent x && !x.nonresidentAfterElections &&
   (x.apartAllYear || x.filing7703  !=  .mfs) &&
   ((consideredR x).literal.personQualified || (consideredR x).literal.spouseQualified)

def reportByAdult (x : AnnualR) (test : AdultR → Bool) : Norm ScheduleAnswer :=
  clause (twoPresent x) False (.byAdult ((adults x).map test))

def reducedBy (x : AnnualR) (test : Untaxed → Bool) : Norm ScheduleAnswer :=
  clause (twoPresent x) False
    (.components ((exclusionLines x).map (fun z => if test z then z.dollars else 0)))

def agePlan : Older → Plan ScheduleAnswer
 | .ageOrDisability x =>
   let r := consideredR x
   let s := r.literal
   let use := twoPresent x
   let separate := x.filing7703 == .mfs
   let joint := x.filing7703 == .mfj
   let both := s.personQualified && s.spouseQualified
   let one := s.personQualified  !=  s.spouseQualified
   let young := ((adults x).filter (fun p => p.ageAtClose < 65 && p.finding.any FilingDisability)).length
   let aged := ((adults x).filter (fun p => p.ageAtClose ≥ 65)).length
   let untaxed := fun kind => reducedBy x (fun p => p.pensionAnnuityOrDisability && p.award == kind)
   ⟨"US:22",[
      [clause (use ∧ (s.personQualified ∨ s.spouseQualified))
         (x.nonresidentAfterElections ∨ (separate ∧ ¬x.apartAllYear)) (.underSection22 s.allowed),
       clause use False (.matchesSchedule r.credit?), clause (¬use) False .reviewSpouse],
      [reportByAdult x (fun p => PersonalCredit.qualifiesR (p.claimant false))],
      [reportByAdult x (fun p => p.ageAtClose ≥ 65)],
      [reportByAdult x (fun p => p.finding.any FilingDisability)],
      [clause use False (.instruction "Use subsection (c) for the 15% credit.")],
      [clause use False (.halfDollars s.section22AmountHalfDollars)],
      [clause use False (.dollars s.allowableInitial)],
      [clause (use ∧ ¬separate ∧ one) False (.dollars 5000)],
      [clause (use ∧ joint ∧ both) False (.dollars 7500)],
      [clause (use ∧ separate) False (.dollars 3750)],
      [clause (use ∧ young>0) both (.dollars (if s.personQualified then s.disabilityIncome else s.spouseDisabilityIncome))],
      [clause (use ∧ joint ∧ both ∧ young>0) False (.dollars s.allowableInitial)],
      [clause (use ∧ joint ∧ both ∧ young=2) False (.dollars (s.disabilityIncome+s.spouseDisabilityIncome))],
      [clause (use ∧ joint ∧ both ∧ aged=1) False
        (.dollars (5000 + if x.adult.ageAtClose < 65 then s.disabilityIncome else s.spouseDisabilityIncome))],
      [clause use False (.components ((adults x).map AdultR.income))],
      [clause use False (.dollars s.untaxedReduction)],
      [reducedBy x (fun z => z.offsets && z.award  !=  .another)],
      [untaxed .titleII],
      [untaxed .railroad1974],
      [reducedBy x (fun z => z.pensionAnnuityOrDisability && z.award == .veterans && !z.military104a4)],
      [reducedBy x (fun z => z.pensionAnnuityOrDisability && z.excludedByNonTitle26)],
      [reducedBy x (fun z => z.pensionAnnuityOrDisability && z.award == .veterans && z.military104a4)],
      [reducedBy x (fun z => z.award == .offset86d3)],
      [clause use False (.satisfies (s.halfOfExcessAGIInHalfDollars>0))],
      [clause (use ∧ ¬joint ∧ ¬separate) False (.dollars 7500)],
      [clause (use ∧ joint) False (.dollars 10000)],
      [clause (use ∧ separate) False (.dollars 5000)],
      [clause use False (.halfDollars s.halfOfExcessAGIInHalfDollars)],
      [clause use False (.satisfies (entitlement22 x))],
      [clause (use ∧ separate) x.apartAllYear (.underSection22 0)],
      [clause use False (.satisfies (joint || separate))],
      [reportByAdult x (fun p => p.finding.any (fun d => d.medicallyDeterminableAtRetirement &&
         d.thenPreventedAnySubstantialGainfulActivity && (d.expectedDeath || d.actualOrExpectedContinuousMonths ≥ 12) && d.proof.ok))],
      [clause x.nonresidentAfterElections False (.underSection22 0)]]⟩

theorem disagreement_requires_review (x : AnnualR) :
    (consideredR x).credit? = none ↔ (consideredR x).literal.allowed ≠ (consideredR x).filingInstructions.allowed := by
  simp [consideredR]

def twoMethods : Older := .ageOrDisability twoYounger
def instructionPerson : Older := .ageOrDisability jesse


abbrev OlderOutcome := Judgments ScheduleAnswer
abbrev scheduleCreditRule := readPlan agePlan

theorem scheduleCredit_cases (k : String) (x : Older) (v : OlderOutcome) :
    resolve (scheduleCreditRule k) x=some v ↔ permits (scheduleCreditRule k) x v :=
  prescribed_effect (scheduleCreditRule k) x v
end TaxLaw.HouseholdCreditsLaw
