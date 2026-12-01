import TaxLaw.CheckCaliforniaDeficiencyService
import TaxLaw.BusinessDays

namespace TaxLaw.CheckCalifornia
open Lean California StatutoryCheck

inductive TaxRecordKind where
  | part10Return | part11Return | article5Withholding | wageWithholding13020
  | taxPaymentFor19306 | other
  deriving Repr, DecidableEq, ToJson, FromJson

structure PeriodRecord where
  kind : TaxRecordKind
  actualDay : Date
  lastDayWithoutFilingExtension : Date
  periodEnd : Date
  deriving Repr, ToJson, FromJson

def recordFloor (x : PeriodRecord) : Date :=
  match x.kind with
  | .article5Withholding | .wageWithholding13020 => ⟨x.periodEnd.year+1,4,15⟩
  | _ => x.lastDayWithoutFilingExtension

def validPeriod (x : PeriodRecord) :=
  x.actualDay.valid && x.periodEnd.valid && (recordFloor x).valid

def effectiveFiled (x : PeriodRecord) := Procedure.later x.actualDay (some (recordFloor x))

def deemedDay (x : PeriodRecord) (day : Date) : Prop :=
  let withheld := x.kind = .article5Withholding ∨ x.kind = .wageWithholding13020
  (withheld → laterTerm x.actualDay ⟨x.periodEnd.year+1,4,15⟩ day) ∧
  (¬withheld → laterTerm x.actualDay x.lastDayWithoutFilingExtension day)

theorem effectiveFiled_agrees (x : PeriodRecord) (day : Date) :
    effectiveFiled x = day ↔ deemedDay x day := by
  cases h : x.kind <;> simp [effectiveFiled,recordFloor,deemedDay,h,laterTerm_agrees]

def periodMissing := "Supply the period end, actual day and statutory original due date."
def presumedRun (x : PeriodRecord) : Outcome Date :=
  recordWhen (x.kind != .other) (validPeriod x) periodMissing (effectiveFiled x)

def presumedLaw (x : PeriodRecord) : Outcome Date → Prop :=
  recordLaw (x.kind ≠ .other) (validPeriod x) periodMissing (deemedDay x)

theorem presumed_agrees (x : PeriodRecord) (y : Outcome Date) : presumedRun x = y ↔ presumedLaw x y := by
  apply record_agrees
  · simp
  · rfl
  · exact effectiveFiled_agrees x

def earlyFiled : PeriodRecord := ⟨.part10Return,⟨2026,3,7⟩,⟨2026,4,15⟩,⟨2025,12,31⟩⟩
def presumedDate : Rule := rule presumedLaw presumedRun presumed_agrees earlyFiled

def filingRecord (x : PeriodRecord) := x.kind != .taxPaymentFor19306 && x.kind != .other

structure AgreedFederalPeriod where
  period : PeriodRecord
  commissionerAgreementEndIncludingRenewalsForSameYear : Option Date
  holidays : List Date
  deriving Repr, ToJson, FromJson

def ordinaryFour (x : PeriodRecord) := Procedure.months (effectiveFiled x) 48
def federalExtensionDay (x : PeriodRecord) (untilDay : Date) : Date :=
  Procedure.later (ordinaryFour x) (some (Procedure.months untilDay 6))

def extensionDate (r : PeriodRecord) (untilDay day : Date) : Prop :=
  ∃ d, deemedDay r d ∧ laterTerm (Procedure.months d (12*4)) (Procedure.months untilDay 6) day

theorem federalExtension_agrees (x : PeriodRecord) (endDay d : Date) :
    federalExtensionDay x endDay = d ↔ extensionDate x endDay d := by
  simp [extensionDate,←effectiveFiled_agrees,←laterTerm_agrees,federalExtensionDay,ordinaryFour]

def agreementMissing := "Check the statutory filing date and the federal extension or renewal end date."

def adjustedLimit (x : PeriodRecord) (d : Date) (holidays : List Date) :=
  Returns.following (federalExtensionDay x d) holidays

def calendarAgreed (x : AgreedFederalPeriod) (d : Date) :=
  x.holidays.all Date.valid && (adjustedLimit x.period d x.holidays).isSome

def extensionRun (x : AgreedFederalPeriod) : Outcome Date :=
  match x.commissionerAgreementEndIncludingRenewalsForSameYear with
  | none => .outside
  | some d => recordWhen (filingRecord x.period) (validPeriod x.period && calendarAgreed x d && d.valid) agreementMissing
      ((adjustedLimit x.period d x.holidays).getD d)

def extensionLaw (x : AgreedFederalPeriod) (y : Outcome Date) : Prop :=
  (x.commissionerAgreementEndIncludingRenewalsForSameYear = none ∧ y = .outside) ∨
  ∃ d, x.commissionerAgreementEndIncludingRenewalsForSameYear = some d ∧
    recordLaw (x.period.kind ≠ .other ∧ x.period.kind ≠ .taxPaymentFor19306)
      (d.valid ∧ validPeriod x.period ∧ calendarAgreed x d) agreementMissing
      (fun l => ∃ nominal, extensionDate x.period d nominal ∧ (Returns.following nominal x.holidays).getD d = l) y

theorem federalPeriod_agrees (x : AgreedFederalPeriod) (y : Outcome Date) :
    extensionRun x = y ↔ extensionLaw x y := by
  cases h : x.commissionerAgreementEndIncludingRenewalsForSameYear with
  | none => simp [extensionRun,extensionLaw,h]; exact eq_comm
  | some endDay =>
    simp [extensionRun,extensionLaw,h]
    apply record_agrees
    · simp [filingRecord,and_comm]
    · simp [and_comm]
    · intro l
      simp [←federalExtension_agrees,adjustedLimit]

def federalIncomeTaxExtension : Rule :=
  rule extensionLaw extensionRun federalPeriod_agrees ⟨earlyFiled,some ⟨2030,12,31⟩,[]⟩

theorem filed_before_original_due_and_six_month_floor :
    presumedRun earlyFiled = .ordinary ⟨2026,4,15⟩ ∧
    presumedRun {earlyFiled with actualDay := ⟨2026,10,11⟩} = .ordinary ⟨2026,10,11⟩ ∧
    presumedRun ⟨.wageWithholding13020,⟨2025,9,30⟩,⟨2025,9,30⟩,⟨2025,8,31⟩⟩ = .ordinary ⟨2026,4,15⟩ ∧
    extensionRun ⟨earlyFiled,some ⟨2030,12,31⟩,[]⟩ = .ordinary ⟨2031,6,30⟩ ∧
    extensionRun ⟨earlyFiled,some ⟨2029,6,30⟩,[]⟩ = .ordinary ⟨2030,4,15⟩ := by decide +kernel

end TaxLaw.CheckCalifornia
