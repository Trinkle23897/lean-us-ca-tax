import TaxLaw.ProtestAndDeficiencyAppeal
import TaxLaw.IncomeDeficiencyNotice
namespace TaxLaw.StateProcedureLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)

inductive IncomeAssessmentNoticeQuestion where
  | ca19031 (facts : ProposedIncomeTax)
  | ca19032 (facts : ProposedIncomeTax)
  | ca19033 (facts : ProposedIncomeTax)
  | ca19034 (facts : ProposedIncomeTax)
  | ca19035 (facts : ProposedIncomeTax)
  | ca19036 (facts : AncillaryAssessment)
  deriving Repr, ToJson, FromJson

def incomeAssessmentNoticePlan : IncomeAssessmentNoticeQuestion → Plan Effect
  | .ca19031 x => deficiencyNoticeRows "19031" x
  | .ca19032 x => deficiencyNoticeRows "19032" x
  | .ca19033 x => deficiencyNoticeRows "19033" x
  | .ca19034 x => deficiencyNoticeRows "19034" x
  | .ca19035 x => deficiencyNoticeRows "19035" x
  | .ca19036 x => ancillaryAssessmentRows "19036" x

abbrev incomeAssessmentNoticeRule := readPlan incomeAssessmentNoticePlan
theorem incomeAssessmentNotice_cases (key : String) (x : IncomeAssessmentNoticeQuestion) (v : Judgments Effect) :
    resolve (incomeAssessmentNoticeRule key) x = some v ↔ permits (incomeAssessmentNoticeRule key) x v :=
  prescribed_effect _ _ _

inductive ContestingIncomeDeficienciesQuestion where
  | ca19041 (facts : ProtestDocket)
  | ca19042 (facts : ProtestDocket)
  | ca19043x5 (facts : AdjustedCarryover)
  | ca19044 (facts : ProtestDocket)
  | ca19045 (facts : ProtestDocket)
  | ca19046 (facts : ProtestDocket)
  | ca19047 (facts : ProtestDocket)
  | ca19048 (facts : ProtestDocket)
  | ca19049 (facts : ProtestDocket)
  | ca19050 (facts : ProtestDocket)
  deriving Repr, ToJson, FromJson

def contestingIncomeDeficienciesPlan : ContestingIncomeDeficienciesQuestion → Plan Effect
  | .ca19041 x => proposedProtestRows "19041" x
  | .ca19042 x => proposedProtestRows "19042" x
  | .ca19043x5 x => carryoverRows "19043.5" x
  | .ca19044 x => proposedProtestRows "19044" x
  | .ca19045 x => proposedProtestRows "19045" x
  | .ca19046 x => finalProtestRows "19046" x
  | .ca19047 x => finalProtestRows "19047" x
  | .ca19048 x => finalProtestRows "19048" x
  | .ca19049 x => finalProtestRows "19049" x
  | .ca19050 x => finalProtestRows "19050" x

abbrev contestingIncomeDeficienciesRule := readPlan contestingIncomeDeficienciesPlan
theorem contestingIncomeDeficiencies_cases (key : String) (x : ContestingIncomeDeficienciesQuestion) (v : Judgments Effect) :
    resolve (contestingIncomeDeficienciesRule key) x = some v ↔ permits (contestingIncomeDeficienciesRule key) x v :=
  prescribed_effect _ _ _

end TaxLaw.StateProcedureLaw
