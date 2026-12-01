import TaxLaw.CheckCaliforniaFundTransfers

namespace TaxLaw.CheckCalifornia
open Lean StatutoryCheck Checkoff

inductive ResearchPurpose where
  | cause | prevention | care | screening | diagnosis | cure | treatment | other
  deriving Repr, DecidableEq, ToJson, FromJson

structure ResearchProject where
  code : Nat
  purpose : ResearchPurpose
  developsUnderstandingTechniquesOrModalities : Bool
  forAlzheimerPatientsOrFamilies : Bool
  forBreastCancer : Bool
  deriving Repr, ToJson, FromJson

inductive ResearchReach where
  | expresslyIncluded
  | evaluateBeyondNonexclusiveExamples
  deriving Repr, DecidableEq, ToJson

def researchExpenditure (f : Fund) (x : ResearchProject) : Outcome ResearchReach :=
  let alzheimer := f == .dementia && x.forAlzheimerPatientsOrFamilies &&
    [.care,.treatment,.cure].contains x.purpose
  let breast := f == .breast && x.forBreastCancer &&
    [.prevention,.cure,.screening,.treatment].contains x.purpose
  resolveCases (x.code == f.code) (x.developsUnderstandingTechniquesOrModalities && (alzheimer || breast))
    .evaluateBeyondNonexclusiveExamples .expresslyIncluded

def researchScopeLaw (f : Fund) (x : ResearchProject) : Outcome ResearchReach → Prop :=
  legalCases (x.code = f.code)
    (((x.forBreastCancer ∧ f = .breast ∧
       (x.purpose = .cure ∨ x.purpose = .treatment ∨ x.purpose = .prevention ∨ x.purpose = .screening)) ∨
      (x.forAlzheimerPatientsOrFamilies ∧ f = .dementia ∧
       (x.purpose = .treatment ∨ x.purpose = .cure ∨ x.purpose = .care))) ∧
     x.developsUnderstandingTechniquesOrModalities)
    .evaluateBeyondNonexclusiveExamples .expresslyIncluded

theorem researchScope_agrees (f : Fund) (x : ResearchProject) (y : Outcome ResearchReach) :
    researchExpenditure f x = y ↔ researchScopeLaw f x y := by
  unfold researchExpenditure researchScopeLaw
  simp only []
  apply cases_agree <;> simp
  grind

def includedExpense (f : Fund) : Rule :=
  rule (researchScopeLaw f) (researchExpenditure f) (researchScope_agrees f)
    ⟨f.code,.treatment,true,f == .dementia,f == .breast⟩

structure ResearchPlan where
  systematicProgram : String
  supportToProvide : String
  deriving Repr, DecidableEq, ToJson

def eligibleGrants := "Award research grants to eligible physicians, hospitals, laboratories, educational institutions, and other organizations and persons."

def grantAims : Fund → String
  | .dementia => "Research cause, prevention, diagnosis, cure and treatment of Alzheimer’s disease and related disorders."
  | .breast => "Research cause, cure and prevention of breast cancer, fostering better screening, diagnosis and treatment."
  | .als => "Unite California academic, clinical and scientific resources on ALS causes, cures and prevention, screening, diagnosis and treatment."
  | _ => ""

def alsMandate := "Underwrite collaboration among California physicians, hospitals, laboratories, educational institutions, and other organizations and persons to advance ALS clinical care and scientific diagnosis, treatment and prevention."

def researchGoalsRun (f : Fund) (code : Nat) : Outcome ResearchPlan :=
  ordinaryWhen (f.code == code && [.als,.breast,.dementia].contains f)
    ⟨grantAims f,if f == .als then alsMandate else eligibleGrants⟩

def researchGoalsLaw (f : Fund) (code : Nat) : Outcome ResearchPlan → Prop :=
  effectLaw ((f = .dementia ∨ f = .breast ∨ f = .als) ∧ code = f.code)
    fun a => a.systematicProgram = grantAims f ∧ (f = .als → a.supportToProvide = alsMandate) ∧
      (f ≠ .als → a.supportToProvide = eligibleGrants)

theorem researchGoals_agrees (f : Fund) (code : Nat) (y : Outcome ResearchPlan) :
    researchGoalsRun f code = y ↔ researchGoalsLaw f code y := by
  apply effect_agrees
  · simp; grind
  · rintro ⟨a,b⟩
    simp; grind

def researchProgram (f : Fund) : Rule :=
  rule (researchGoalsLaw f) (researchGoalsRun f) (researchGoals_agrees f) f.code

structure ProgramFunding where
  code : Nat
  otherSourcesWithoutCheckoffCents : Nat
  otherSourcesWithCheckoffCents : Nat
  deriving Repr, ToJson, FromJson

inductive FundingAddition where
  | preservesOtherSources
  | wouldSupplantFunding (cents : Nat)
  deriving Repr, DecidableEq, ToJson

def addsRun (f : Fund) (x : ProgramFunding) : Outcome FundingAddition :=
  let displaced := x.otherSourcesWithoutCheckoffCents - x.otherSourcesWithCheckoffCents
  resolveCases (x.code == f.code) (displaced > 0) .preservesOtherSources (.wouldSupplantFunding displaced)

def addsLaw (f : Fund) (x : ProgramFunding) : Outcome FundingAddition → Prop :=
  legalCases (f.code = x.code) (x.otherSourcesWithCheckoffCents < x.otherSourcesWithoutCheckoffCents)
    .preservesOtherSources (.wouldSupplantFunding (x.otherSourcesWithoutCheckoffCents - x.otherSourcesWithCheckoffCents))

theorem adds_agrees (f : Fund) (x : ProgramFunding) (y : Outcome FundingAddition) :
    addsRun f x = y ↔ addsLaw f x y := by
  apply cases_agree <;> simp <;> grind

def additionalMoney (f : Fund) : Rule :=
  rule (addsLaw f) (addsRun f) (adds_agrees f) ⟨f.code,150000,149900⟩

structure PreparerNotice where
  preparesForClient : Bool
  stateIncomeReturn : Bool
  advisedInWritingOfOptionalCheckoffsBeforeCompletion : Bool
  deriving Repr, ToJson, FromJson

inductive ClientAdvice where
  | encouragedInWritingBeforeCompletion
  | encouragedNoticeGiven
  deriving Repr, DecidableEq, ToJson

def outreachRun (x : PreparerNotice) : Outcome ClientAdvice :=
  resolveCases (x.preparesForClient && x.stateIncomeReturn)
    x.advisedInWritingOfOptionalCheckoffsBeforeCompletion
    .encouragedInWritingBeforeCompletion .encouragedNoticeGiven

def outreachLaw (x : PreparerNotice) : Outcome ClientAdvice → Prop :=
  legalCases (x.stateIncomeReturn ∧ x.preparesForClient)
    x.advisedInWritingOfOptionalCheckoffsBeforeCompletion
    .encouragedInWritingBeforeCompletion .encouragedNoticeGiven

theorem outreach_agrees (x : PreparerNotice) (y : Outcome ClientAdvice) :
    outreachRun x = y ↔ outreachLaw x y := by
  apply cases_agree <;> simp [and_comm]

def checkoffOutreach : Rule := rule outreachLaw outreachRun outreach_agrees ⟨true,true,false⟩

end TaxLaw.CheckCalifornia
