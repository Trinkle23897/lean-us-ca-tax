import TaxLaw.SingleRuleBinding
import TaxLaw.EnergyAccounts

namespace TaxLaw.SingleDecisionsLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)

inductive RecordedTransportFrom40174Question where
  | examCA40174 («authority» : Bool) («listedElectricalActivity» : Bool) («necessary» : Bool)
  | supplementCA40175 («engaged» : Bool) («additionalReportRequired» : Bool)
  | reportsCA40186 («requiredFailureOrFalseOffenses» : Nat)
  | evidenceCA40191 («certificateByBoardOrEmployee» : Bool) («mailingOrPersonalRequiredNotice» : Bool)
  deriving Repr, ToJson, FromJson

def recordedTransportFrom40174Plan : RecordedTransportFrom40174Question → Plan Finding
  | .examCA40174 a0 a1 a2 =>
    let d : SourceReading.Decision Bool := Utilities.exam_40174.rule.run (SourceReading.Subject.mk (some true) (a0,a1,a2))
    ⟨"40174",[[predicate d]]⟩
  | .supplementCA40175 a0 a1 =>
    let d : SourceReading.Decision Bool := Utilities.supplement_40175.rule.run (SourceReading.Subject.mk (some true) (a0,a1))
    ⟨"40175",[[predicate d]]⟩
  | .reportsCA40186 a0 =>
    let d : SourceReading.Decision Nat := Utilities.reports_40186.rule.run (SourceReading.Subject.mk (some true) a0)
    ⟨"40186",[[computed d]]⟩
  | .evidenceCA40191 a0 a1 =>
    let d : SourceReading.Decision Bool := Utilities.evidence_40191.rule.run (SourceReading.Subject.mk (some true) (a0,a1))
    ⟨"40191",[[predicate d]]⟩

def recordedTransportFrom40174Rule := readPlan recordedTransportFrom40174Plan
theorem recordedTransportFrom40174_cases (k : String) (x : RecordedTransportFrom40174Question) (v : Judgments Finding) :
    resolve (recordedTransportFrom40174Rule k) x = some v ↔ permits (recordedTransportFrom40174Rule k) x v :=
  prescribed_effect _ _ _
end TaxLaw.SingleDecisionsLaw
