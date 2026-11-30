import TaxLaw.ReadingEveryParagraph
import TaxLaw.FailureToDisclose
import TaxLaw.TaxProcedureDecisions
namespace TaxLaw.HouseholdCreditsLaw
open TaxLaw.CodeConstructionLaw (Norm clause Judgment judge three_judgments Plan sentence Judgments decidePlan coveredRows readPlan right_section_only claimAt decision_at every_effect_iff every_paragraph_answered Interpretation interpretationOf CoversSource every_answer_on_record)
open Lean
open TaxLaw.ReturnsAndCollectionLaw (resolve permits Resolution casesFor resolve_by_cases prescribed_effect)
inductive DisclosurePenalty where
 | missing8886 (person : Nondisclosure)
 | missingFTB (person : Nondisclosure)
 deriving Repr,ToJson,FromJson

def nondisclosurePlan : DisclosurePenalty → Plan DisclosureSanction
 | .missing8886 x =>
   let active := penalizableOmission false x
   let due := omissionPenalty false x
   let reportable := reportableDeal false x.deal
   let listed := listedDeal false x.deal
   let eligible := active && discretionAllowed false listed x.relief
   let removed := omissionGross false x - due
   let sec := mustTellSEC x
   ⟨"US:6707A",[
    [clause active False (.amountQuarterCents due)],
    [clause active False (.componentQuarterCents (3*x.actualOrIfRespectedReductionCents))],
    [clause active False (.componentQuarterCents (maximumForOmission false listed x.individual))],
    [clause (active ∧ listed) False (.componentQuarterCents (maximumForOmission false true x.individual))],
    [clause (active ∧ ¬listed) False (.componentQuarterCents (maximumForOmission false false x.individual))],
    [clause active False (.componentQuarterCents (minimumForOmission false x.individual))],
    [clause True False (.authority "Classify section 6011 transactions by designation and similarity.")],
    [clause True False (.standardMet (reportable))],
    [clause True False (.standardMet (listed))],
    [clause eligible False (.authority "Commissioner may rescind all or part.")],
    [clause True False (.standardMet (reportable && !listed))],
    [clause True False (.standardMet (x.relief.promotesComplianceAndAdministration))],
    [clause True False (.authority "No judicial review of the rescission determination.")],
    [clause (removed>0) False (.authority "Keep a rescission record in the Office of the Commissioner.")],
    [clause (removed>0) False (.authority "Record the violation and circumstances.")],
    [clause (removed>0) False (.authority "Record reasons for rescission.")],
    [clause (removed>0) False (.componentQuarterCents removed),
     clause (removed>0) False (.authority "Record the rescinded amount.")],
    [clause True False (.standardMet (sec))],
    [clause True False (.standardMet (x.secReportOrConsolidated))],
    [clause True False (.standardMet (reportable && ((listed && due>0) || x.enhanced6662A || x.gross6662hAndEnhancedButForCoordination)))],
    [clause True False (.standardMet (listed && due>0))],
    [clause True False (.standardMet (reportable && x.enhanced6662A))],
    [clause True False (.standardMet (reportable && x.gross6662hAndEnhancedButForCoordination))],
    [clause sec False (.authority "Disclose liability for the prescribed periods in SEC reports."),
     clause (sec ∧ x.failedRequiredSECDisclosure) False (.authority "Treat nondisclosure as a failure subject to 6707A(b)(2).")],
    [clause (due>0) False (.authority "Penalty is cumulative.")]]⟩
 | .missingFTB x =>
   let applies := x.assessmentYear ≥ 2016
   let active := penalizableOmission true x
   let reportable := reportableDeal true x.deal
   let listed := listedDeal true x.deal
   let due := omissionPenalty true x
   let r := x.relief
   let eligible := active && discretionAllowed true listed r
   let removed := omissionGross true x - due
   ⟨"19772",[
    [clause (applies ∧ reportable ∧ x.requiredInformationOmitted) (x.taxableIncomeCents≤20000000) (.amountQuarterCents due),
     clause (¬applies) False .otherYearNeeded],
    [clause active False (.componentQuarterCents (3*x.actualOrIfRespectedReductionCents))],
    [clause (active ∧ listed) False (.componentQuarterCents (maximumForOmission true true x.individual))],
    [clause (active ∧ ¬listed) False (.componentQuarterCents (maximumForOmission true false x.individual))],
    [clause active False (.componentQuarterCents (minimumForOmission true x.individual))],
    [clause True False (.standardMet (reportable))],
    [clause True False (.standardMet (listed))],
    [clause True False (.standardMet (decide (x.taxableIncomeCents>20000000)))],
    [clause applies False (.authority "Exclude the federal SEC penalty provision.")],
    [clause applies False (.authority "Apply the California rescission test in place of 6707A(d).")],
    [clause eligible False (.authority "FTB Chief Counsel alone may rescind all or part."),
     clause eligible False (.componentQuarterCents removed)],
    [clause True False (.standardMet (reportable && !listed))],
    [clause True False (.standardMet (r.historyOfCompliance))],
    [clause True False (.standardMet (r.unintentionalMistakeOfFactShown))],
    [clause True False (.standardMet (r.inequitable))],
    [clause True False (.standardMet (r.promotesComplianceAndAdministration))],
    [clause True False (.authority "Sole discretion of Chief Counsel. No delegation.")],
    [clause True False (.authority "Rescission decision is final in administrative and judicial proceedings.")],
    [clause active False (.authority "Article 3 deficiency assessment procedures excluded.")],
    [clause active False (.authority "Cumulative with other income, corporation and procedural penalties.")],
    [clause True False (.standardMet (decide applies))]]⟩

def modestReduction (ca : Bool) : Nondisclosure :=
   { highReduction 20000100 with actualOrIfRespectedReductionCents := if ca then 200000 else 800000 }

theorem separate_tax_benefits :
   omissionPenalty true (modestReduction true)=400*1500 ∧
   omissionPenalty false (modestReduction false)=400*6000 := by decide +kernel


abbrev DisclosurePenaltyOutcome := Judgments DisclosureSanction
abbrev omittedTransactionRule := readPlan nondisclosurePlan

theorem omittedTransaction_cases (k : String) (x : DisclosurePenalty) (v : DisclosurePenaltyOutcome) :
    resolve (omittedTransactionRule k) x=some v ↔ permits (omittedTransactionRule k) x v :=
  prescribed_effect (omittedTransactionRule k) x v
end TaxLaw.HouseholdCreditsLaw
