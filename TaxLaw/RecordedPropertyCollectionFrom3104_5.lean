import TaxLaw.SingleRuleBinding
import TaxLaw.AssessmentJudgment

namespace TaxLaw.SingleDecisionsLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)

inductive RecordedPropertyCollectionFrom3104_5Question where
  | enforcementChargeCA3104_5 («costs» : Nat) («postedPremium» : Nat) («otherwiseApplicable» : Nat)
  | renewCA3105 («since» : Date) («rerecorded» : Date)
  | executionCA3106 («judgment» : Bool) («collectorRequested» : Bool) («ordinaryRequirements» : Bool)
  | postponedSaleCA3201 («controllerDirectionCoveredDwelling» : Bool) («allSecured» : Nat)
  | warrantEquivalentCA3202 («noticeRecordedThere» : Bool) («directedToSheriffOrMarshal» : Bool)
  | advanceCA3203 («ordinaryWritCosts» : Nat) («publication» : Nat) («dgsApproved» : Bool)
  | feesToLienCA3204 («prior» : Nat) («issuance» : Nat) («recording» : Nat) («enforcement» : Nat)
  deriving Repr, ToJson, FromJson

def recordedPropertyCollectionFrom3104_5Plan : RecordedPropertyCollectionFrom3104_5Question → Plan Finding
  | .enforcementChargeCA3104_5 a0 a1 a2 =>
    let d : SourceReading.Decision Nat := UnsecuredBooks.enforcementCharge.rule.run (SourceReading.Subject.mk (some true) (a0,a1,a2))
    ⟨"3104.5",[[computed d]]⟩
  | .renewCA3105 a0 a1 =>
    let d : SourceReading.Decision Date := UnsecuredBooks.renew.rule.run (SourceReading.Subject.mk (some true) (a0,a1))
    ⟨"3105",[[computed d]]⟩
  | .executionCA3106 a0 a1 a2 =>
    let d : SourceReading.Decision Bool := UnsecuredBooks.execution.rule.run (SourceReading.Subject.mk (some true) (a0,a1,a2))
    ⟨"3106",[[predicate d]]⟩
  | .postponedSaleCA3201 a0 a1 =>
    let d : SourceReading.Decision (Option Nat) := UnsecuredBooks.postponedSale.rule.run (SourceReading.Subject.mk (some true) (a0,a1))
    ⟨"3201",[[optional d]]⟩
  | .warrantEquivalentCA3202 a0 a1 =>
    let d : SourceReading.Decision Bool := UnsecuredBooks.warrantEquivalent.rule.run (SourceReading.Subject.mk (some true) (a0,a1))
    ⟨"3202",[[predicate d]]⟩
  | .advanceCA3203 a0 a1 a2 =>
    let d : SourceReading.Decision Nat := UnsecuredBooks.advance.rule.run (SourceReading.Subject.mk (some true) (a0,a1,a2))
    ⟨"3203",[[computed d]]⟩
  | .feesToLienCA3204 a0 a1 a2 a3 =>
    let d : SourceReading.Decision Nat := UnsecuredBooks.feesToLien.rule.run (SourceReading.Subject.mk (some true) (a0,a1,a2,a3))
    ⟨"3204",[[computed d]]⟩

def recordedPropertyCollectionFrom3104_5Rule := readPlan recordedPropertyCollectionFrom3104_5Plan
theorem recordedPropertyCollectionFrom3104_5_cases (k : String) (x : RecordedPropertyCollectionFrom3104_5Question) (v : Judgments Finding) :
    resolve (recordedPropertyCollectionFrom3104_5Rule k) x = some v ↔ permits (recordedPropertyCollectionFrom3104_5Rule k) x v :=
  prescribed_effect _ _ _
end TaxLaw.SingleDecisionsLaw
