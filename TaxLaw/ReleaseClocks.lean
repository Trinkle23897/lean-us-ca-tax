import TaxLaw.OfficerOffers
namespace TaxLaw.TraderRights
open Lean Procedure SourceReading Merchants
def businessAfter (date : Date) (days : Nat) (holidays : List Date) : Option Date :=
  (List.range days).foldl (fun last _ =>
    last.bind (fun d => Returns.following (California.Statute.plusDays 1 d) holidays)) (some date)
structure ErrorLien where
  jeopardy : Bool
  properMailDaysBefore : Option Nat
  evidenceProvesMistakeDaysAfterReceipt : Option Nat
  facilitatesOrStateAndTaxpayerInterests : Bool
  salesJointHolderAndStateInterests : Bool
  foundMistaken : Date
  recordingInfo : Date
  obstructsLawfulTransactionNow : Bool
  seekCreditAgencyCopies : Bool
  nonworkingHolidays : List Date
  deriving Repr, ToJson, FromJson
structure ClearLien where
  preliminaryRuleSatisfied : Bool
  separatePreFilingBar : Bool
  canDiscretionarilyReleaseHere : Bool
  releaseMustBeImmediate : Bool
  ordinaryReleaseLastDay : Option Date
  mailMajorCountyCreditCompanies : Bool
  deriving ToJson, Repr, DecidableEq
def freeLien (income : Bool) (x : ErrorLien) : ClearLien :=
  let start := later x.foundMistaken (some x.recordingInfo)
  ⟨x.jeopardy || x.properMailDaysBefore.any (· ≥ 30),
    income && x.evidenceProvesMistakeDaysAfterReceipt.any (· ≤ 30),
    x.facilitatesOrStateAndTaxpayerInterests || (!income && x.salesJointHolderAndStateInterests),
    x.obstructsLawfulTransactionNow,if x.obstructsLawfulTransactionNow then none
      else if income then businessAfter start 7 x.nonworkingHolidays else some (California.Statute.plusDays 7 start),
    x.seekCreditAgencyCopies⟩
def mistakenSales : Article "CA:7097" := ⟨onFacts (freeLien false)⟩
def mistakenIncome : Article "CA:21019" := ⟨onFacts (freeLien true)⟩
def revokeMail : Article "CA:7098" :=
  ⟨onFacts (fun revocation6070or6072WithCertainDateDaysAfterMail : Option Nat =>
    revocation6070or6072WithCertainDateDaysAfterMail.any (· ≥ 60))⟩
structure AgencyLien where
  income : Bool
  facts : ErrorLien
  bothDatesEstablishedAndCalendarChecked : Bool
  deriving Repr, FromJson, ToJson
def removeMistake (q : AgencyLien) : Except String ClearLien := do
  let r := q.facts
  if !q.bothDatesEstablishedAndCalendarChecked || !r.foundMistaken.valid2025 || !r.recordingInfo.valid ||
    !r.nonworkingHolidays.all (·.valid) then throw "Supply a verified calendar and both dates for an erroneously recorded lien."
  let a := freeLien q.income r
  if !a.releaseMustBeImmediate && a.ordinaryReleaseLastDay.isNone then throw "Check working days."
  return a
def julyRelease (income obstructs : Bool) : AgencyLien :=
  ⟨income,⟨false,some 30,some 29,false,false,⟨2025,7,1⟩,⟨2025,7,2⟩,obstructs,true,[⟨2025,7,4⟩]⟩,true⟩
theorem no_wait_when_obstructed (q : ErrorLien) (urgent : q.obstructsLawfulTransactionNow) (income : Bool) :
    (freeLien income q).releaseMustBeImmediate ∧ (freeLien income q).ordinaryReleaseLastDay = none := by
  simp [freeLien,urgent]
end TaxLaw.TraderRights
