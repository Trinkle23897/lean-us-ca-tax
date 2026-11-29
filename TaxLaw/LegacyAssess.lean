import TaxLaw.LegacyFiling
namespace TaxLaw.Legacy
open Lean SourceReading Succession
open California (Date)

structure Inquiry where
  dueTax : Date
  lastDayToFile : Date
  filed : Option Date
  falseOrFraudulent : Bool
  writtenExtensionThrough : Option Date
  auditedGSTIncreaseFinal : Option Date
  attempted : Date
  returnCents : Nat
  controllerCents : Nat
  deriving Repr, ToJson, FromJson
def noLimit (a : Inquiry) := a.filed.isNone || a.falseOrFraudulent
def ordinaryLimit (gst : Bool) (d : Inquiry) :=
  let start := laterDate d.lastDayToFile (d.filed.getD d.lastDayToFile)
  let primary := later start 48
  if gst then laterDate primary ((d.auditedGSTIncreaseFinal.map (fun v => later v 12)).getD primary)
  else laterDate primary (d.writtenExtensionThrough.getD primary)
def timelyAssess (gst : Bool) (d : Inquiry) :=
  d.attempted.stamp > d.dueTax.stamp &&
   (noLimit d || d.attempted.stamp ≤ (ordinaryLimit gst d).stamp)
def ordinaryReview (gst : Bool) := direct
  (fun d => !noLimit d && timelyAssess gst d && d.controllerCents > d.returnCents)
  (fun d => d.controllerCents-d.returnCents)
def missingReview := direct noLimit (fun q => q.controllerCents)
def estateReview : Article "CA:13516" := ⟨ordinaryReview false⟩
def skipReview : Article "CA:16730" := ⟨ordinaryReview true⟩
def estateUnbounded : Article "CA:13517" := ⟨missingReview⟩
def skipUnbounded : Article "CA:16731" := ⟨missingReview⟩
theorem distinct_extensions (q : Inquiry) (v : Date) :
    ordinaryLimit true {q with writtenExtensionThrough := some v} = ordinaryLimit true q ∧
    ordinaryLimit false {q with auditedGSTIncreaseFinal := some v} = ordinaryLimit false q := by
  simp only [ordinaryLimit,↓reduceIte,Bool.false_eq_true,and_self]

structure Correction where
  determination : Date
  action : Date
  claimedWrongByLiablePerson : Bool
  knownErroneous : Bool
  correctedCents : Nat
def threeYears (x : Correction) :=
  x.action.stamp ≥ x.determination.stamp && x.action.stamp ≤ (later x.determination 36).stamp
def administrative := direct (fun p => threeYears p && p.knownErroneous)
  (fun p => ("may set aside or amend",p.correctedCents))
def judicial := direct (fun p => threeYears p && p.claimedWrongByLiablePerson)
  (fun _ => "may sue State in competent superior court to modify")
def mailAssessment (gst : Bool) := direct (fun _ : Inquiry × Nat × Nat => true)
   (fun (q,late,omission) =>
      (if q.filed.isSome then "return filer/address in return" else "liable person",
       "serve personally or mail",q.controllerCents-q.returnCents,late+(if gst then omission else 0)))
def assessmentFix : Article "CA:13518" := ⟨administrative⟩
def gstFix : Article "CA:16732" := ⟨administrative⟩
def sendToEstate : Article "CA:13519" := ⟨mailAssessment false⟩
def sendToGST : Article "CA:16733" := ⟨mailAssessment true⟩
def estateAction : Article "CA:13520" := ⟨judicial⟩
def gstAction : Article "CA:16734" := ⟨judicial⟩
end TaxLaw.Legacy
