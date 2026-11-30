import TaxLaw.SingleRuleBinding
import TaxLaw.BoardEscape
import TaxLaw.BoardPetition
import TaxLaw.BoardProperty

namespace TaxLaw.SingleDecisionsLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)

inductive RecordedRollFrom743Question where
  | deliberationsCA743 («continued» : Bool) («goodCause» : Bool) («privatePhase» : Bool) («deliberationAfterEvidence» : Bool) («recordRequested» : Bool) («fullRecord» : Bool)
  | allocationHearingCA748 («ca» : Bool) («mailedOnRecord» : Bool) («leadDays» : Nat)
  | decisionCA749 («timelyFindingsRequest» : Bool) («included» : Bool) («mailed» : Bool) («byDecember31» : Bool) («applies743» : Bool)
  | correctAfterRollCA758 («priorNoticeDays» : Nat) («filingDays» : Nat)
  | specificAnswerCA827 («required» : List Nat) («responsive» : List Nat)
  | makeAvailableCA828 («relevant» : Bool) («requested» : Bool) («providedAtLawfulOrAgreedPlace» : Bool)
  | demandFromAssessorCA831 («localAssessor» : Bool) («valueInPossession» : Bool) («prescribedFormAndTime» : Bool)
  | assistanceCA832 («stateDepartmentBoardBureauCommission» : Bool) («canAssist» : Bool)
  | retentionCA834 («yearsAfterLien» : Nat) («availableCopy» : Bool)
  | escapedLienCA861 («boardEscape» : Bool) («previousLienValue» : Nat)
  | misallocationCA865 («unitAcrossRates» : Bool) («under» : Nat) («over» : Nat) («discoveryYear» : Nat)
  | consentCA868 («last» : Date) («agreedOn» : Date) («endDate» : Date) («written» : Bool)
  deriving Repr, ToJson, FromJson

def recordedRollFrom743Plan : RecordedRollFrom743Question → Plan Finding
  | .deliberationsCA743 a0 a1 a2 a3 a4 a5 =>
    let d : SourceReading.Decision Bool := BoardRoll.deliberations.rule.run (SourceReading.Subject.mk (some true) (a0,a1,a2,a3,a4,a5))
    ⟨"743",[[predicate d]]⟩
  | .allocationHearingCA748 a0 a1 a2 =>
    let d : SourceReading.Decision Bool := BoardRoll.allocationHearing.rule.run (SourceReading.Subject.mk (some true) (a0,a1,a2))
    ⟨"748",[[predicate d]]⟩
  | .decisionCA749 a0 a1 a2 a3 a4 =>
    let d : SourceReading.Decision Bool := BoardRoll.decision.rule.run (SourceReading.Subject.mk (some true) (a0,a1,a2,a3,a4))
    ⟨"749",[[predicate d]]⟩
  | .correctAfterRollCA758 a0 a1 =>
    let d : SourceReading.Decision Bool := BoardRoll.correctAfterRoll.rule.run (SourceReading.Subject.mk (some true) (a0,a1))
    ⟨"758",[[predicate d]]⟩
  | .specificAnswerCA827 a0 a1 =>
    let d : SourceReading.Decision Bool := BoardRoll.specificAnswer.rule.run (SourceReading.Subject.mk (some true) (a0,a1))
    ⟨"827",[[predicate d]]⟩
  | .makeAvailableCA828 a0 a1 a2 =>
    let d : SourceReading.Decision Bool := BoardRoll.makeAvailable.rule.run (SourceReading.Subject.mk (some true) (a0,a1,a2))
    ⟨"828",[[predicate d]]⟩
  | .demandFromAssessorCA831 a0 a1 a2 =>
    let d : SourceReading.Decision Bool := BoardRoll.demandFromAssessor.rule.run (SourceReading.Subject.mk (some true) (a0,a1,a2))
    ⟨"831",[[predicate d]]⟩
  | .assistanceCA832 a0 a1 =>
    let d : SourceReading.Decision Bool := BoardRoll.assistance.rule.run (SourceReading.Subject.mk (some true) (a0,a1))
    ⟨"832",[[predicate d]]⟩
  | .retentionCA834 a0 a1 =>
    let d : SourceReading.Decision Bool := BoardRoll.retention.rule.run (SourceReading.Subject.mk (some true) (a0,a1))
    ⟨"834",[[predicate d]]⟩
  | .escapedLienCA861 a0 a1 =>
    let d : SourceReading.Decision (Option Nat) := BoardRoll.escapedLien.rule.run (SourceReading.Subject.mk (some true) (a0,a1))
    ⟨"861",[[optional d]]⟩
  | .misallocationCA865 a0 a1 a2 a3 =>
    let d : SourceReading.Decision (Option (Nat × Nat)) := BoardRoll.misallocation.rule.run (SourceReading.Subject.mk (some true) (a0,a1,a2,a3))
    ⟨"865",[[optional d]]⟩
  | .consentCA868 a0 a1 a2 a3 =>
    let d : SourceReading.Decision Date := BoardRoll.consent.rule.run (SourceReading.Subject.mk (some true) (a0,a1,a2,a3))
    ⟨"868",[[computed d]]⟩

def recordedRollFrom743Rule := readPlan recordedRollFrom743Plan
theorem recordedRollFrom743_cases (k : String) (x : RecordedRollFrom743Question) (v : Judgments Finding) :
    resolve (recordedRollFrom743Rule k) x = some v ↔ permits (recordedRollFrom743Rule k) x v :=
  prescribed_effect _ _ _
end TaxLaw.SingleDecisionsLaw
