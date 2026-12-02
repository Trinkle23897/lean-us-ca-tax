import TaxLaw.CheckCaliforniaDeficiency
import TaxLaw.WeeklyYear
import TaxLaw.WholeRacing

namespace TaxLaw.CaliforniaRecordPeriods
open Lean StatutoryCheck
open California (Date)
open CheckCalifornia (Presence Presumption residenceRun legalCases resolveCases)
open AccountingYear (Weeks actual nominal lengthDays)
open CheckRacehorseTaxes (RecordDuty recordsRun predictRecords records_answer owned)
open WholeRacing (OwnerFiles ownersRecords filesLaw owners_records_agree)

/-- RTC §§17016, 17551, 17565. An established IRC §441(f) election for a
    regular year whose nominal start is in 2025. Resolve the election,
    any state departure and any transition period before counting presence.
    Extra days are verified whole days beyond the first twelve months only.
    The aggregate month count is still a fact, not a 30-day conversion. -/
structure WeeklyPresence where
  presence : Presence
  federalYear : Weeks
  stateDepartureOrTransition : Option Bool
  daysBeyondTwelveMonths : Nat
  deriving Repr, ToJson, FromJson

def weekQuestion :=
  "Verify the regular federal election, matching state year, and aggregate presence within its actual dates."

def fitsWeekYear (x : WeeklyPresence) : Bool :=
  let w := x.federalYear
  let p := x.presence
  let year := actual w
  let anniversary := {year.first with year := year.first.year + 1}
  AccountingYear.valid false w && (nominal w).first.year == 2025 &&
    x.stateDepartureOrTransition == some false && p.wholeMonthsInState ≤ 12 &&
    if p.wholeMonthsInState < 12 then x.daysBeyondTwelveMonths == 0 else
      lengthDays year == 371 && anniversary.valid &&
      (p.positiveRemainingFraction == (x.daysBeyondTwelveMonths > 0)) &&
      civilDay anniversary + x.daysBeyondTwelveMonths ≤ civilDay year.last + 1

def weeklyRun (x : WeeklyPresence) : Outcome Presumption :=
  if !fitsWeekYear x then .needs weekQuestion
  else if x.presence.wholeMonthsInState = 12 then
    resolveCases true x.presence.adjudicatorAcceptedTemporaryOrTransitoryEvidence
      .presumedResident .presumptionOvercome
  else residenceRun x.presence

def weeklyLaw (x : WeeklyPresence) (y : Outcome Presumption) : Prop :=
  let p := x.presence
  (fitsWeekYear x = false ∧ y = .needs weekQuestion) ∨
  (fitsWeekYear x = true ∧
    legalCases (9 < p.wholeMonthsInState ∨
      (p.wholeMonthsInState = 9 ∧ p.positiveRemainingFraction = true))
      p.adjudicatorAcceptedTemporaryOrTransitoryEvidence .presumedResident .presumptionOvercome y)

theorem weekly_agrees (x : WeeklyPresence) (y : Outcome Presumption) :
    weeklyRun x = y ↔ weeklyLaw x y := by
  cases ok : fitsWeekYear x with
  | false => simp [weeklyRun, weeklyLaw, ok]; exact eq_comm
  | true =>
    have bound : x.presence.wholeMonthsInState ≤ 12 := by
      simp only [fitsWeekYear, Bool.and_eq_true, decide_eq_true_eq] at ok
      exact ok.1.2
    cases y <;> simp [weeklyRun, weeklyLaw, ok, residenceRun, resolveCases, legalCases] <;> grind

def februarySaturday : WeeklyPresence :=
  ⟨⟨12,true,false⟩, ⟨2,5,false,2026,true⟩, some false, 6⟩

def weeklyResidence := rule weeklyLaw weeklyRun weekly_agrees februarySaturday

theorem ordinary_presence_unchanged (x : WeeklyPresence) (ok : fitsWeekYear x = true)
    (noExcess : x.presence.wholeMonthsInState < 12 ∨
      x.presence.positiveRemainingFraction = false) :
    weeklyResidence.run x = CheckCalifornia.residence.run x.presence := by
  change weeklyRun x = residenceRun _
  by_cases h : x.presence.wholeMonthsInState = 12
  · have e : x.presence.positiveRemainingFraction = false := noExcess.resolve_left (by omega)
    simp [weeklyRun, ok, residenceRun, h, e]
  · simp [weeklyRun, ok, h]

theorem excess_months_rejected (x : WeeklyPresence) (large : 12 < x.presence.wholeMonthsInState) :
    weeklyResidence.run x = .needs weekQuestion := by
  change weeklyRun x = .needs weekQuestion
  simp [weeklyRun, fitsWeekYear, Nat.not_le.mpr large]

theorem excess_requires_full_elected_year (x : WeeklyPresence) (ok : fitsWeekYear x = true)
    (months : x.presence.wholeMonthsInState = 12)
    (fraction : x.presence.positiveRemainingFraction = true) :
    AccountingYear.valid false x.federalYear = true ∧
    x.stateDepartureOrTransition = some false ∧
    lengthDays (actual x.federalYear) = 53 * 7 ∧ x.daysBeyondTwelveMonths > 0 := by
  simp [fitsWeekYear, months, fraction] at ok
  grind

theorem fifty_three_weeks :
    actual februarySaturday.federalYear = ⟨⟨2025,2,23⟩,⟨2026,2,28⟩⟩ ∧
    lengthDays (actual februarySaturday.federalYear) = 371 ∧
    weeklyRun februarySaturday = .ordinary .presumedResident ∧
    weeklyRun {februarySaturday with presence := ⟨12,true,true⟩} = .special .presumptionOvercome ∧
    weeklyRun {februarySaturday with daysBeyondTwelveMonths := 0} = .needs weekQuestion ∧
    weeklyRun {februarySaturday with daysBeyondTwelveMonths := 7} = .needs weekQuestion ∧
    weeklyRun {februarySaturday with stateDepartureOrTransition := none} = .needs weekQuestion ∧
    weeklyRun {februarySaturday with stateDepartureOrTransition := some true} = .needs weekQuestion ∧
    weeklyRun {februarySaturday with federalYear := ⟨2,5,false,2026,false⟩} = .needs weekQuestion ∧
    weeklyRun {februarySaturday with federalYear := ⟨2,4,false,2026,true⟩} = .needs weekQuestion ∧
    weeklyRun {februarySaturday with
      presence := ⟨14,false,false⟩, daysBeyondTwelveMonths := 0} = .needs weekQuestion := by
  decide +kernel

/-- RTC §§5721, 5761, 5768. Each earlier year represents an independently
    verified ordinary levy for the same owner and records. None means the
    list is incomplete or requires a special due-date determination. -/
structure RecordPeriods where
  files2025 : OwnerFiles
  earlierOrdinaryLevyYears : Option (List Nat)
  deriving Repr, ToJson, FromJson

structure RetentionPeriod where
  due : Secured.Moment
  fifthAnniversary : Date
  deriving Repr, ToJson, DecidableEq

structure RecordSchedule where
  confirmed : List RetentionPeriod
  dutyForConfirmedPeriods : RecordDuty
  completeAnniversary : Outcome Date
  deriving Repr, ToJson, DecidableEq

def period (year : Nat) : RetentionPeriod :=
  ⟨LevyAuthority.attach year, ⟨year + 5,1,1⟩⟩

def lastYear (years : List Nat) := years.foldr Nat.max 0

theorem covers_each_year (years : List Nat) (n : Nat) :
    lastYear years ≤ n ↔ ∀ y ∈ years, y ≤ n := by
  induction years with
  | nil => simp [lastYear]
  | cons y ys ih => simp [lastYear, Nat.max_le, show ys.foldr Nat.max 0 ≤ n ↔ _ from ih]

def pastQuestion :=
  "Identify the prior ordinary levies for this record set (1973–2024) and resolve any exceptional due dates."

def schedule (years : List Nat) (pending : Option String) (d : RecordDuty) :
    Outcome RecordSchedule :=
  if years.isEmpty then (pending.map Outcome.needs).getD .outside else
    let endDate := (period (lastYear years)).fifthAnniversary
    .ordinary ⟨years.map period, {d with retainUntilAnniversary := endDate},
      (pending.map Outcome.needs).getD (.ordinary endDate)⟩

theorem confirmed_periods (years : List Nat) (pending : Option String) (d : RecordDuty)
    (s : RecordSchedule) (h : schedule years pending d = .ordinary s) :
    (∀ y ∈ years, period y ∈ s.confirmed) ∧
    (∀ n, s.dutyForConfirmedPeriods.retainUntilAnniversary.year ≤ n + 5 ↔
      ∀ y ∈ years, y ≤ n) ∧
    s.dutyForConfirmedPeriods.mustProduceCopy = d.mustProduceCopy ∧
    s.dutyForConfirmedPeriods.compliedWithRequest = d.compliedWithRequest := by
  unfold schedule at h
  split at h
  · cases pending <;> contradiction
  · cases h
    simp only [period, Nat.add_le_add_iff_right, covers_each_year]
    exact ⟨fun y hy => List.mem_map_of_mem hy, fun _ => trivial, trivial, trivial⟩

-- Prior levies preserve both duties even if 2025 domicile is unresolved.
def combine (earlier : List Nat) (complete : Bool) (copy : RecordDuty)
    (current : Outcome RecordDuty) : Outcome RecordSchedule :=
  let pending := if complete then none else some pastQuestion
  match current with
  | .ordinary d | .special d => schedule (2025 :: earlier) pending d
  | .needs q => schedule earlier (some (if complete then q else q ++ " " ++ pastQuestion)) copy
  | .outside => schedule earlier pending copy

def recordsRunAcrossYears (x : RecordPeriods) : Outcome RecordSchedule :=
  let q := x.files2025
  if q.capacity == .owner || q.capacity == .ownersAgent then
    let past := x.earlierOrdinaryLevyYears.getD []
    let supported := fun y : Nat => 1973 ≤ y && y < 2025
    match recordsRun q.records with
    | .ordinary d => combine (past.filter supported)
        (x.earlierOrdinaryLevyYears.isSome && past.all supported) d (ownersRecords q)
    | _ => .needs WholeRacing.recordsQuestion
  else .outside

def recordsLaw (x : RecordPeriods) (z : Outcome RecordSchedule) : Prop :=
  let q := x.files2025
  let prior := x.earlierOrdinaryLevyYears.getD []
  let outside := fun y : Nat => y < 1973 || 2024 < y
  if q.capacity = .owner ∨ q.capacity = .ownersAgent then
    ∃ current, filesLaw q current ∧ z = combine (prior.filter fun y => !outside y)
      (x.earlierOrdinaryLevyYears.isSome && !prior.any outside) (predictRecords q.records) current
  else z = .outside

theorem records_agree (x : RecordPeriods) (z : Outcome RecordSchedule) :
    recordsRunAcrossYears x = z ↔ recordsLaw x z := by
  have rangeEq (ys : List Nat) : (ys.all fun y => 1973 ≤ y && y < 2025) =
      !(ys.any fun y => y < 1973 || 2024 < y) := by
    induction ys with
    | nil => rfl
    | cons y ys ih => simp only [List.all_cons, List.any_cons, ih]; grind
  have filterEq : (fun y : Nat => 1973 ≤ y && y < 2025) =
      (fun y => !(y < 1973 || 2024 < y)) := by funext; grind
  simp only [recordsRunAcrossYears, recordsLaw, Bool.or_eq_true, beq_iff_eq,
    records_answer, rangeEq, ← filterEq, ← owners_records_agree]
  split <;> simp [eq_comm]

def priorAndCurrent : RecordPeriods :=
  ⟨⟨.owner,some [owned],⟨false,.elsewhere,false,false,false⟩⟩,some [2023,2024]⟩

def multiYearRecords := rule recordsLaw recordsRunAcrossYears records_agree priorAndCurrent

theorem several_ordinary_levies :
    recordsRunAcrossYears priorAndCurrent = .ordinary
      ⟨[period 2025,period 2023,period 2024],⟨⟨2030,1,1⟩,false,none⟩,.ordinary ⟨2030,1,1⟩⟩ ∧
    recordsRunAcrossYears {priorAndCurrent with earlierOrdinaryLevyYears := none} = .ordinary
      ⟨[period 2025],⟨⟨2030,1,1⟩,false,none⟩,.needs pastQuestion⟩ ∧
    recordsRunAcrossYears ⟨⟨.owner,some [],⟨false,.elsewhere,false,false,false⟩⟩,some [2024,2026]⟩ =
      .ordinary ⟨[period 2024],⟨⟨2029,1,1⟩,false,none⟩,.needs pastQuestion⟩ ∧
    recordsRunAcrossYears ⟨⟨.ownersAgent,some [],⟨true,.elsewhere,true,true,true⟩⟩,some [2024,2022]⟩ =
      .ordinary ⟨[period 2024,period 2022],⟨⟨2029,1,1⟩,true,some true⟩,.ordinary ⟨2029,1,1⟩⟩ := by
  decide +kernel

theorem out_of_state_does_not_erase_prior_duties :
    let abroad := {owned with place := ⟨some .outOfState,.here "Fresno"⟩}
    let files : OwnerFiles := ⟨.owner,some [abroad],⟨true,.elsewhere,false,true,true⟩⟩
    recordsRunAcrossYears ⟨files,some []⟩ = .needs WholeRacing.typeQuestion ∧
    recordsRunAcrossYears ⟨files,some [2024]⟩ = .ordinary
      ⟨[⟨⟨⟨2024,1,1⟩,1⟩,⟨2029,1,1⟩⟩],⟨⟨2029,1,1⟩,true,some false⟩,
        .needs WholeRacing.typeQuestion⟩ := by
  decide +kernel

end TaxLaw.CaliforniaRecordPeriods
