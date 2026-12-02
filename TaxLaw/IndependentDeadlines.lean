import TaxLaw.CheckConstruction
import TaxLaw.CheckLastDay

namespace TaxLaw.IndependentDeadlines
open StatutoryCheck CheckLastDay

/-- §7806 governs the cross-reference or descriptive feature. It gives
    no instruction to disregard the law to which a reference points. -/
def predictWeight (m : ConstructionLaw.Material) : Outcome CheckConstruction.Weight :=
  if m ∈ [.lawBeingReferenced, .otherReference] then .outside
  else if m ∈ [.grouping, .location] then .ordinary .prohibitInference
  else if m ∈ [.seeWithinTitle, .seeOtherLaw] then .ordinary .referenceOnly
  else .ordinary .noLegalEffect

theorem construction_agrees (m : ConstructionLaw.Material) :
    CheckConstruction.construction.run m = predictWeight m := by
  change CheckConstruction.weight m = _
  cases m <;> decide +kernel

/-- §7503 and 26 CFR §301.7503-1(b). The local list includes only holidays
    recognized throughout a state or jurisdiction applicable to this act. -/
def available (c : Calendar) (d : California.Date) : Bool :=
  d.valid && civilDay d % 7 ≤ 4 && !c.dcHolidays.contains d &&
    (c.requiredPlace != .federalOfficeOutsideDCWithinDistrict || !c.statewideOfficeHolidays.contains d)

def next (c : Calendar) : List California.Date → Option California.Date
  | [] => none
  | d :: rest => if available c d then some d else next c rest

theorem calendar_days (c : Calendar) (ds : List California.Date) :
    ds.find? (Secured.openDay (closures c)) = next c ds := by
  have day (d : California.Date) : available c d = Secured.openDay (closures c) d := by
    by_cases place : c.requiredPlace = .federalOfficeOutsideDCWithinDistrict <;>
      simp [available, Secured.openDay, Home.ordinal, closures, place] <;> grind
  induction ds with
  | nil => rfl
  | cons d ds ih =>
    cases h : Secured.openDay (closures c) d <;> simp [next, List.find?, day, h, ih]

def predictDeadline (x : Act) : Outcome CheckLastDay.Effect :=
  let endDate := x.authorizedExtensionTo.getD x.lastDay
  let sequence := (List.range 32).map fun k => California.Statute.plusDays k endDate
  if x.internalRevenueDeadline then
    if datesOK x then
      match next x.calendar sequence with
      | none => .needs "Supply a longer working-day calendar."
      | some date =>
        let result := CheckLastDay.Effect.mk date (date.stamp ≥ x.performedOn.stamp)
        if endDate = date then .ordinary result else .special result
    else .needs "Check the date, extension and holiday dates."
  else .outside

theorem deadline_agrees (x : Act) : deadline.run x = predictDeadline x := by
  change run x = _
  unfold run predictDeadline
  by_cases h : x.internalRevenueDeadline = true
  · by_cases valid : datesOK x = true
    · have start : (authorized x).valid = true := by unfold datesOK at valid; grind
      simp only [h, valid, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      simp only [Returns.following, start, Bool.not_true, Bool.false_eq_true, ↓reduceIte, calendar_days]
      unfold authorized
      cases next x.calendar ((List.range 32).map
        fun k => California.Statute.plusDays k (x.authorizedExtensionTo.getD x.lastDay)) <;> simp [eq_comm] <;> rfl
    · simp [h, valid]; rfl
  · simp [h]

/-- Dividing the two local holiday cases avoids treating a taxpayer's own
    state as a valid place for every payment, claim or federal tax deposit. -/
def officeCalendar (dc localDates : List California.Date) (office : Location)
    (federalOfficeInPossession : Bool) : Calendar :=
  if federalOfficeInPossession then ⟨.federalOfficeOutsideDCWithinDistrict, dc, localDates⟩
  else ⟨office, dc, localDates⟩

def federalElection : Act :=
  ⟨true, ⟨2026,7,4⟩, none, ⟨.other, [⟨2026,7,3⟩], []⟩, ⟨2026,7,6⟩⟩

theorem july_elections :
    run federalElection = .special ⟨⟨2026,7,6⟩,true⟩ ∧
    run {federalElection with lastDay := ⟨2026,7,3⟩} = .special ⟨⟨2026,7,6⟩,true⟩ ∧
    run {federalElection with performedOn := ⟨2026,7,7⟩} = .special ⟨⟨2026,7,6⟩,false⟩ ∧
    run {federalElection with authorizedExtensionTo := some ⟨2026,7,10⟩} =
      .ordinary ⟨⟨2026,7,10⟩,true⟩ := by decide +kernel

theorem return_and_estimate :
    let dc : List California.Date := [⟨2016,4,15⟩]
    let ma : List California.Date := [⟨2016,4,18⟩]
    let x : Act := ⟨true, ⟨2016,4,15⟩, none,
      officeCalendar dc ma .federalOfficeOutsideDCWithinDistrict false, ⟨2016,4,19⟩⟩
    run x = .special ⟨⟨2016,4,19⟩,true⟩ ∧
    run {x with calendar := officeCalendar dc [] .federalOfficeOutsideDCWithinDistrict false} =
      .special ⟨⟨2016,4,18⟩,false⟩ := by decide +kernel

theorem possession_office (dc holidays : List California.Date) (office : Location) :
    closures (officeCalendar dc holidays office true) = dc ++ holidays := by
  simp [officeCalendar, closures]

end TaxLaw.IndependentDeadlines
