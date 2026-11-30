import TaxLaw.InterestAdjustments
namespace TaxLaw.Disputes
open SourceReading Procedure Merchants Lean
structure Suspension where
  unextendedDue : Date
  filed : Date
  lastAdmission : Option Date
  filedTimelyIncludingExtensions : Bool
  allocableTimeChargeNotStatutoryExclusion : Bool
  taxableIncome : Nat
  contactedByFTBOnSpecifiedShelter : Bool
  confirmed18622aDeterminationAndReport : Option (Date × Date)
  specificLiabilityNotice : Date
  /-- Extra days by which the calendar extends the applicable notice period. -/
  verifiedNotificationEndCalendarCorrectionDays : Nat
  factsPeriodAndGoverningVersionChecked : Bool
  deriving Repr,ToJson,FromJson
def qualifies (us : Bool) (q : Suspension) :=
  q.filedTimelyIncludingExtensions && q.allocableTimeChargeNotStatutoryExclusion &&
    (us || q.taxableIncome≤200000 || !q.contactedByFTBOnSpecifiedShelter)
def startAfterPeriod (us : Bool) (q : Suspension) :=
  let ordinary := months (Remedy.laterDate q.unextendedDue (q.lastAdmission.getD q.filed)) 36
  let first := if us then ordinary else
    match q.confirmed18622aDeterminationAndReport with
    -- FTB Manual of Audit Procedures 12.9, p. 9. The anniversary
    -- is the final California notification day for an ordinary NPA.
    | none => days 1 ordinary
    | some (final,report) =>
      days 1 (months report (if report.stamp≤(months final 6).stamp then 12 else 24))
  days q.verifiedNotificationEndCalendarCorrectionDays first
structure Freeze where
  firstPossible : Date
  suspended : Bool
  through : Option Date
  deriving Repr,DecidableEq,ToJson
def freezeItem (us : Bool) (q : Suspension) : Freeze :=
  let d := startAfterPeriod us q
  let applicable := qualifies us q && d.stamp≤q.specificLiabilityNotice.stamp
  ⟨d,applicable,if applicable then some (days (if us then 21 else 15) q.specificLiabilityNotice) else none⟩
def lateNotice : Article "CA:19116" := ⟨onFacts (freezeItem false)⟩
theorem contact_exception (q : Suspension) (hi : q.taxableIncome>200000)
    (contact : q.contactedByFTBOnSpecifiedShelter) : (freezeItem false q).through = none := by
  simp [freezeItem,qualifies,Nat.not_le.mpr hi,contact]
def inOrder (q : Suspension) :=
  q.factsPeriodAndGoverningVersionChecked && q.unextendedDue.valid && q.unextendedDue.year==2026 &&
   q.filed.valid && q.filed.year≥2026 && q.specificLiabilityNotice.valid &&
    q.specificLiabilityNotice.stamp≥q.filed.stamp &&
    q.lastAdmission.all (fun d => d.valid && d.stamp≥q.filed.stamp && d.stamp≤q.specificLiabilityNotice.stamp) &&
    q.confirmed18622aDeterminationAndReport.all (fun (f,r) =>
      f.valid && r.valid && f.stamp≥q.filed.stamp && f.stamp≤r.stamp && r.stamp≤q.specificLiabilityNotice.stamp)
structure DelayFacts where
  us : Suspension
  ca : Suspension
  deriving Repr,ToJson,FromJson
structure Across where
  us : Freeze
  ca : Freeze
  deriving Repr,DecidableEq,ToJson
def delays (q : DelayFacts) : Except String Across := do
  if !inOrder q.us || !inOrder q.ca || q.us.confirmed18622aDeterminationAndReport.isSome then
    throw "Check single-item exceptions, notice, filing, applicable calendar correction and all relevant admissions."
  return ⟨freezeItem true q.us,freezeItem false q.ca⟩
def slow (day : Nat) (admit : Bool) : DelayFacts :=
  let x : Suspension := ⟨⟨2026,4,15⟩,⟨2026,8,17⟩,if admit then some ⟨2027,2,15⟩ else none,
      true,true,100000,false,none,⟨2029,8,day⟩,0,true⟩
  ⟨x,x⟩
theorem ca_notice_anniversary_and_calendar :
    let atEnd := (slow 17 false).ca
    let afterEnd := (slow 18 false).ca
    (freezeItem true atEnd).suspended ∧
    (freezeItem false atEnd).through = none ∧
    (freezeItem false afterEnd).through = some ⟨2029,9,2⟩ ∧
    startAfterPeriod false {afterEnd with verifiedNotificationEndCalendarCorrectionDays := 2} =
      ⟨2029,8,20⟩ := by decide +kernel
end TaxLaw.Disputes
