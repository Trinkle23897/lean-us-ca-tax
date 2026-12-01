import TaxLaw.CheckCaliforniaCalendarPowers
import TaxLaw.BusinessDays

namespace TaxLaw.CheckCalifornia
open Lean StatutoryCheck California

inductive AppealStep where
  | protestNPA | appealProtest | appealRefund | appealInterest | petitionForRehearing
  deriving Repr, DecidableEq, ToJson, FromJson

inductive MailingArea where
  | california | elsewhereInUnitedStates | outsideUnitedStates | deliveredWithoutPostalMail
  deriving Repr, DecidableEq, ToJson, FromJson

inductive AppealFiler where
  | taxpayer | ftb | other
  deriving Repr, DecidableEq, ToJson, FromJson

inductive AppealOffice where
  | ftb | ota | elsewhere
  deriving Repr, DecidableEq, ToJson, FromJson

structure WrittenStep where
  filed : Date
  byParty : AppealFiler
  filedWith : AppealOffice
  written : Bool
  grounds : List String
  deriving Repr, ToJson, FromJson

structure AdministrativeDates where
  step : AppealStep
  /-- For a rehearing, the issue date of the OTA opinion. -/
  noticeSent : Date
  statedLastDay : Option Date
  mailedTo : MailingArea
  legalHolidays : List Date
  response : Option WrittenStep
  deriving Repr, ToJson, FromJson

def responseDays : AppealStep → Nat
  | .protestNPA => 60
  | .appealRefund | .appealInterest => 90
  | .appealProtest | .petitionForRehearing => 30

def otaMailDays (x : AdministrativeDates) : Nat :=
  if x.step == .protestNPA then 0 else match x.mailedTo with
  | .california => 5
  | .elsewhereInUnitedStates => 10
  | .outsideUnitedStates => 20
  | .deliveredWithoutPostalMail => 0

def printedPeriod (x : AdministrativeDates) : Bool :=
  x.noticeSent.year ≥ 2000 && (x.step == .protestNPA || x.step == .appealProtest)

def statutoryEnd (x : AdministrativeDates) := Statute.plusDays (responseDays x.step) x.noticeSent

def extendedEnd (x : AdministrativeDates) : Date :=
  let ordinary := Statute.plusDays (otaMailDays x) (statutoryEnd x)
  let date := x.statedLastDay.getD ordinary
  if printedPeriod x && ordinary.stamp < date.stamp then date else ordinary

def acceptedEnd (x : AdministrativeDates) := Returns.following (extendedEnd x) x.legalHolidays

def mailingExtension (x : AdministrativeDates) (n : Nat) : Prop :=
  (n = 0 ∧ (x.step = .protestNPA ∨ x.mailedTo = .deliveredWithoutPostalMail)) ∨
  (x.step ≠ .protestNPA ∧ ((x.mailedTo = .california ∧ n = 5) ∨
   (x.mailedTo = .elsewhereInUnitedStates ∧ n = 10) ∨ (x.mailedTo = .outsideUnitedStates ∧ n = 20)))

theorem mailExtension_agrees (x : AdministrativeDates) (n : Nat) :
    otaMailDays x = n ↔ mailingExtension x n := by
  unfold otaMailDays mailingExtension
  cases x.mailedTo <;> simp <;> grind

def extendedDeadlines (x : AdministrativeDates) (last : Date) : Prop :=
  ∃ n, mailingExtension x n ∧
    let normal := Statute.plusDays n (statutoryEnd x)
    let stated := x.statedLastDay.getD normal
    let laterDate := x.noticeSent.year > 1999 ∧
      (x.step = .appealProtest ∨ x.step = .protestNPA) ∧ stated.stamp > normal.stamp
    (laterDate ∧ last = stated) ∨ (¬laterDate ∧ last = normal)

theorem extension_agrees (x : AdministrativeDates) (d : Date) :
    extendedEnd x = d ↔ extendedDeadlines x d := by
  simp [extendedEnd,extendedDeadlines,printedPeriod,← mailExtension_agrees]
  grind

def properResponse (x : AdministrativeDates) (r : WrittenStep) : Bool :=
  let party := r.byParty == .taxpayer || (x.step == .petitionForRehearing && r.byParty == .ftb)
  let office := if x.step == .protestNPA then r.filedWith == .ftb && r.grounds.any (fun s => !s.toList.all Char.isWhitespace) else r.filedWith == .ota
  party && office && r.written

def responseInTime (x : AdministrativeDates) : Bool :=
  x.response.any fun r =>
    properResponse x r && x.noticeSent.stamp ≤ r.filed.stamp &&
      (acceptedEnd x).any (fun d => r.filed.stamp ≤ d.stamp)

def lodged (x : AdministrativeDates) : Prop :=
  ∃ r d, x.response = some r ∧ acceptedEnd x = some d ∧
    x.noticeSent.stamp ≤ r.filed.stamp ∧ r.filed.stamp ≤ d.stamp ∧ r.written ∧
    (r.byParty = .taxpayer ∨ (r.byParty = .ftb ∧ x.step = .petitionForRehearing)) ∧
    (x.step = .protestNPA → r.filedWith = .ftb ∧ ∃ s ∈ r.grounds, s.toList.all Char.isWhitespace = false) ∧
    (x.step ≠ .protestNPA → r.filedWith = .ota)

theorem lodged_agrees (x : AdministrativeDates) : responseInTime x = true ↔ lodged x := by
  unfold responseInTime lodged
  cases x.response <;> cases acceptedEnd x <;> simp [properResponse]; grind

def datesKnown (x : AdministrativeDates) : Bool :=
  x.noticeSent.valid && x.statedLastDay.all Date.valid && (acceptedEnd x).isSome &&
    x.response.all (fun r => r.filed.valid)

def verifiedDocketDays (x : AdministrativeDates) : Prop :=
  x.noticeSent.valid ∧ (∀ d, x.statedLastDay = some d → d.valid) ∧
    (∃ d, acceptedEnd x = some d) ∧ (∀ r, x.response = some r → r.filed.valid)

theorem docketDays_agree (x : AdministrativeDates) : datesKnown x = true ↔ verifiedDocketDays x := by
  unfold datesKnown verifiedDocketDays
  cases x.statedLastDay <;> cases x.response <;> simp [Option.isSome_iff_exists] <;> grind

structure ActionPeriod where
  nominalStatutoryFinalityAbsentTimelyResponse : Date
  lastTimelyResponse : Date
  timelyResponsePreventsFinality : Bool
  requiredStatedLastDayMissing : Bool
  deriving Repr, DecidableEq, ToJson

def periodRun (a : AppealStep) (x : AdministrativeDates) : Outcome ActionPeriod :=
  recordWhen (a == x.step) (datesKnown x) "Dates and working-day calendar"
    ⟨statutoryEnd x, (acceptedEnd x).getD x.noticeSent, responseInTime x,
       printedPeriod x && x.statedLastDay.isNone⟩

def periodLaw (a : AppealStep) (x : AdministrativeDates) : Outcome ActionPeriod → Prop :=
  recordLaw (x.step = a) (verifiedDocketDays x) "Dates and working-day calendar" fun r =>
    r.nominalStatutoryFinalityAbsentTimelyResponse = Statute.plusDays
      (if x.step = .protestNPA then 60 else if x.step = .appealRefund ∨ x.step = .appealInterest then 90 else 30)
      x.noticeSent ∧
    (∃ e, extendedDeadlines x e ∧ r.lastTimelyResponse = (Returns.following e x.legalHolidays).getD x.noticeSent) ∧
    (r.timelyResponsePreventsFinality ↔ lodged x) ∧
    (r.requiredStatedLastDayMissing ↔ x.statedLastDay = none ∧ x.noticeSent.year > 1999 ∧
       x.step ∈ [AppealStep.protestNPA,.appealProtest])

theorem period_agrees (a : AppealStep) (x : AdministrativeDates) (y : Outcome ActionPeriod) :
    periodRun a x = y ↔ periodLaw a x y := by
  apply record_agrees
  · simp; grind
  · exact docketDays_agree x
  · rintro ⟨d,e,b,c⟩
    rw [ActionPeriod.mk.injEq,bool_equivalence _ b,bool_equivalence _ c,lodged_agrees]
    simp only [← extension_agrees,acceptedEnd]
    unfold statutoryEnd printedPeriod
    cases x.step <;> simp [responseDays] <;> grind

def datedAppeal (a : AppealStep) : AdministrativeDates :=
  let first := a == .protestNPA
  ⟨a,⟨2025,7,1⟩,some ⟨2025,9,5⟩,.california,[],
   some ⟨⟨2025,9,3⟩,.taxpayer,if first then .ftb else .ota,true,["residence"]⟩⟩

def responsePeriod (a : AppealStep) : Rule :=
  rule (periodLaw a) (periodRun a) (period_agrees a) (datedAppeal a)

theorem printed_deadline_and_mail_rule :
    responseInTime (datedAppeal .protestNPA) = true ∧
    responseInTime {datedAppeal .protestNPA with statedLastDay := none, legalHolidays := [⟨2025,9,1⟩]} = false ∧
    acceptedEnd {datedAppeal .appealProtest with statedLastDay := none} = some ⟨2025,8,5⟩ := by
  decide +kernel

theorem blank_ground_is_insufficient :
    responseInTime {datedAppeal .protestNPA with
      response := some ⟨⟨2025,7,10⟩,.taxpayer,.ftb,true,["","  "]⟩} = false := by decide +kernel

end TaxLaw.CheckCalifornia
