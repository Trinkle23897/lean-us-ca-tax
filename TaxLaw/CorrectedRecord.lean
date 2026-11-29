import TaxLaw.EarlyOwnership
import TaxLaw.AccuracyPair
import TaxLaw.AssessmentPeriod
namespace TaxLaw.ReturnsData
open SourceReading Procedure Merchants Lean
open Remedy
inductive EventType where
  | finalDetermination | filedFederalAmendment
  deriving Repr,ToJson,FromJson,DecidableEq
structure Change where
  event : EventType
  effective : Date
  individual : Bool
  increasesPart10TaxForAnyYear : Bool
  earlierSufficientCAReport : Option Date
  otherwiseEnds : Date
  deriving Repr
def mustAmend (x : Change) := !x.individual || x.increasesPart10TaxForAnyYear
def byDate (x : Change) := months x.effective 6
def enough (x : Change) :=
  x.earlierSufficientCAReport.any (fun d => d.stamp ≤ (byDate x).stamp)
def toPropose (x : Change) : Expiry :=
  match x.earlierSufficientCAReport with
  | none => .noGeneralLimit
  | some d => if enough x then .finite (laterDate x.otherwiseEnds (months d 24)) else .finite (months d 48)
def individualFederalChange : Article "CA:18622" :=
  ⟨direct mustAmend (fun q => (byDate q,q.event==.filedFederalAmendment))⟩
def timelyReport : Article "CA:19059" :=
  ⟨direct (fun q => mustAmend q && enough q) toPropose⟩
def insufficientReport : Article "CA:19060" :=
  ⟨direct (fun q => mustAmend q && !enough q) toPropose⟩
def claimUntil (adjustment priorEnd : Date) := laterDate (months adjustment 24) priorEnd
def resulting : Article "CA:19311" :=
  ⟨direct (fun q : Change × Date => q.1.event == .finalDetermination)
    (fun q => claimUntil q.1.effective q.2)⟩
theorem no_notice (p : Change) (absent : p.earlierSufficientCAReport = none) :
    toPropose p = .noGeneralLimit ∧ enough p = false := by simp [toPropose,enough,absent]
theorem no_increase (p : Change) (no : !p.increasesPart10TaxForAnyYear) :
    mustAmend p = !p.individual := by simp at no; simp [mustAmend,no]
structure FirmAudit where
  adjusted6225OrPushOut : Bool
  determination : Date
  sufficientReport : Option Date
  requiredTaxPaidWhenDue : Bool
def firmClock (x : FirmAudit) :=
  let limit := months x.determination 6
  let untilNotice :=
    match x.sufficientReport with
    | none => Expiry.noGeneralLimit
    | some d => .finite (months d (if d.stamp≤limit.stamp && x.requiredTaxPaidWhenDue then 24 else 48))
  (limit,untilNotice)
def entityAdjustments : Article "CA:18622.5" := ⟨direct FirmAudit.adjusted6225OrPushOut firmClock⟩
theorem no_payment (x : FirmAudit) (d : Date) (report : x.sufficientReport = some d)
    (late : x.requiredTaxPaidWhenDue = false) :
    (firmClock x).2 = .finite (months d 48) := by simp [firmClock,report,late]
end TaxLaw.ReturnsData
