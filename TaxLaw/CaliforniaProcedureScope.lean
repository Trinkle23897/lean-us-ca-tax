import TaxLaw.ReadingEveryParagraph
import TaxLaw.ShareholderConsistency
import TaxLaw.TaxProcedureDecisions
namespace TaxLaw.HouseholdCreditsLaw
open TaxLaw.CodeConstructionLaw (Norm clause Judgment judge three_judgments Plan sentence Judgments decidePlan coveredRows readPlan right_section_only claimAt decision_at every_effect_iff every_paragraph_answered Interpretation interpretationOf CoversSource every_answer_on_record)
open Lean
open TaxLaw.ReturnsAndCollectionLaw (resolve permits Resolution casesFor resolve_by_cases prescribed_effect)
open California (Date)

inductive DivisionCharge where
 | personal | corporation | thisProcedure | other
 deriving Repr,ToJson,FromJson,DecidableEq

def incomeParts (kind : DivisionCharge) := kind == .personal || kind == .corporation
inductive ProcedurePerson where
 | individual | fiduciary | partnership | llc | corporation | exempt23701 | other
 deriving Repr,ToJson,FromJson,DecidableEq

inductive ActKind where
 | taxComputationCreditPenaltyOrAddition | estimatedTaxPaymentOrPenalty | other
 deriving Repr,ToJson,FromJson,DecidableEq

structure ActDates where
  provision : ActKind
  effective : Date
  starts : Date
  procedureDay : Date
  specificApplicationRule : Bool
  deriving Repr,ToJson,FromJson

def effective18415 (q : ActDates) : Option Bool :=
 if !q.effective.valid || !q.starts.valid || !q.procedureDay.valid || q.specificApplicationRule then none
 else some (match q.provision with
   | .taxComputationCreditPenaltyOrAddition => q.starts.year≥q.effective.year
   | .estimatedTaxPaymentOrPenalty => q.starts.year>q.effective.year
   | .other => q.procedureDay.stamp≥q.effective.stamp)

inductive ProcedureQuestions where
 | coveredParts (kind : DivisionCharge) (distinctRule : Bool)
 | incomeWords (kind : DivisionCharge) (who : ProcedurePerson) (specialContext : Bool)
 | sameDocuments (kind : DivisionCharge) (requiredToMakeOrFile : Bool)
 | employeeRule (individual differentStatute : Bool)
 | withholdingIdentity (subject18661Article5 helpfulOrNeededForIdentification : Bool)
 | machineReturn (federal6011eRequired part10EstateOrTrust comparableCopy : Bool)
 | holiday7503 (kind : DivisionCharge) (irsRecognizes : Bool)
 | continuation93 (substantiallySameSubjectAs19931231LawOrRegs : Bool)
 | accruedRights (sameRepealingAct earlierRightProceedingActOrLiability : Bool)
 | priorIncomeRule (refersOrDependsOnPriorPeriod appropriateConsistent : Bool)
 | changeInAct (details : ActDates)
 | relatedAuthority (foreignLender activitiesOnly191d : Bool)
 deriving Repr,ToJson,FromJson

inductive ProcessEffect where
 | governed (text : String)
 | dateDetermines (applies : Option Bool)
 | recognizedHoliday | saved
 | noPartEnforcement | grant | exerciseDiscretion
 | specifiedAmount (dollars : Nat)
 | condition (result : Bool)
 | needFacts | suffice
 deriving Repr,ToJson,DecidableEq

def directs (a b : Prop) [Decidable a] [Decidable b] (text : String) :=
   clause a b (ProcessEffect.governed text)

def interpretedProcedure : ProcedureQuestions → Plan ProcessEffect
 | .coveredParts k different =>
    sentence "18401" (directs (incomeParts k) different "Apply Part 10.2 to this tax.")
 | .incomeWords k person special =>
    ⟨"18402",[
     [directs True special "Apply general provisions and definitions of Parts 10 and 11, Chapter 1."],
     [directs (person ≠ .other) False "Included in person. The list is nonexclusive."],
     [directs (k = .personal) False "Taxpayer, corporation and taxable year follow Part 10, Chapter 1."],
     [directs (k = .corporation) False "Taxpayer, corporation, income and taxable year follow Part 11, Chapter 1, Article 2."]]⟩
 | .sameDocuments k needed =>
    sentence "18403" (directs (incomeParts k ∧ needed) False "Document also required under Part 10.2.")
 | .employeeRule individual other =>
    sentence "18406" (directs individual other "Use Labor Code Division 3, Chapter 2, Article 1.5, starting with §2775.")
 | .withholdingIdentity subject helpful =>
    sentence "18408" (directs (subject ∧ helpful) False "FTB may require identifying information.")
 | .machineReturn fed estate copy =>
    ⟨"18409",[
     [directs fed estate "FTB must set machine-filing standards by regulation considering cost of compliance.",
      directs estate False "FTB cannot require Part 10 estate or trust taxes on other than its own paper forms by this section."],
     [clause True False (.condition fed)],
     [directs fed False "Required information cannot exceed the analogous §6011(e) return."],
     [clause (fed ∧ copy) False .suffice]]⟩
 | .holiday7503 k holiday =>
    sentence "18410" (clause ((incomeParts k ∨ k = .thisProcedure) ∧ holiday) False .recognizedHoliday)
 | .continuation93 same =>
    sentence "18412" (directs same False "Treat as restatement and continuation of Part 10 or 11.")
 | .accruedRights repealed prior =>
    sentence "18413" (clause (repealed ∧ prior) False .saved)
 | .priorIncomeRule needed applicable =>
    sentence "18414" (directs (needed ∧ applicable) False "Refer to corresponding Part 10 or 11 provision then applicable.")
 | .changeInAct q =>
    let result := ProcessEffect.dateDetermines (effective18415 q)
    ⟨"18415",[
      [clause True q.specificApplicationRule result],
      [clause (q.provision = .taxComputationCreditPenaltyOrAddition) q.specificApplicationRule result],
      [clause (q.provision = .estimatedTaxPaymentOrPenalty) q.specificApplicationRule result,
       directs (q.provision = .estimatedTaxPaymentOrPenalty) q.specificApplicationRule
         "Apply next-year rule to §§19023–19027, 19136 and 19142–19151."],
      [clause (q.provision = .other) q.specificApplicationRule result]]⟩
 | .relatedAuthority lender limited =>
    let reference := directs True False
    ⟨"18417",[
     [reference "Related authorities include this list."],
     [reference "Tax preparers, Business and Professions Code §9891 et seq."],
     [reference "Officer statement penalty, Corporations Code §§1502, 2204–2206, 6210, 6810, 8210, 8810."],
     [clause (lender ∧ limited) False .noPartEnforcement],
     [reference "FTB, Government Code §§15700–15702.1."],
     [reference "Personal income, Part 10."],
     [reference "Senior property tax assistance and postponement, Part 10.5."],
     [reference "Taxpayer rights, Part 10.7."],
     [reference "Corporation tax, Part 11."]]⟩

def sameAct (kind : ActKind) : ActDates :=
   ⟨kind,⟨2025,9,1⟩,⟨2025,1,1⟩,⟨2025,8,30⟩,false⟩

theorem enactment_year :
   effective18415 (sameAct .taxComputationCreditPenaltyOrAddition) = some true ∧
   effective18415 (sameAct .estimatedTaxPaymentOrPenalty)=some false ∧
   effective18415 (sameAct .other)=some false := by decide +kernel

theorem override_18415 (a : ActDates) (special : a.specificApplicationRule) :
   effective18415 a=none := by simp [effective18415,special]

abbrev ProcedureQuestionsOutcome := Judgments ProcessEffect
abbrev procedureScopeRule := readPlan interpretedProcedure

theorem procedureScope_cases (k : String) (x : ProcedureQuestions) (v : ProcedureQuestionsOutcome) :
    resolve (procedureScopeRule k) x=some v ↔ permits (procedureScopeRule k) x v :=
  prescribed_effect (procedureScopeRule k) x v
end TaxLaw.HouseholdCreditsLaw
