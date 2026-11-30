import TaxLaw.PandemicLeave

namespace TaxLaw.BusinessCreditsLaw
open Lean CodeConstructionLaw

structure LeaveFocus where
  quarter : ReliefReturn
  leave : EmployerLeave
  dayIndexOfRequestedType : Nat := 0
  deriving Repr, ToJson, FromJson

def missingLeave : DailyCredit :=
  ⟨{serviceDay := ⟨0,0,0⟩,family := false,reason := .unrelated,expansionOrSickActSatisfied := false,
     qualifiedPay := 0},0,0,false,0,0,0,0,0⟩

def dailyLeaveRows (x : LeaveFocus) (family : Bool) : TradeRows :=
  let a := x.quarter
  let days := x.leave.days a
  let d := ((daysFor (days.getD []) family)[x.dayIndexOfRequestedType]?).getD missingLeave
  let q := d.claim
  let split := leaveSettlement a x.leave (days.getD []) family
  let ok := days.isSome
  let used := d.base>0
  let health := valueIf used q.healthExpenseAllocatedToAllowedOnly
  let db := valueIf used d.pension
  let apprentice := valueIf used d.apprentice
  let hrs := countIf used q.hoursAllowed
  let pensionRate := valueIf (used && q.bargainedPensionRate>0) q.bargainedPensionRate
  let appRate := valueIf (used && q.registeredApprenticeshipRate>0) q.registeredApprenticeshipRate
  let wage := valueIf used d.wage
  let breach := traceIf (q.serviceDay.valid && !q.expansionOrSickActSatisfied) "Statutory leave requirements breached"
  let cap := valueIf used d.base
  let money := fun v : Nat => ratioIf ok v 100
  let advance := if family then x.leave.advanceFamilyCents else x.leave.advanceSickCents
  let credit := money split.allowed
  let available := [[money split.againstHITax],[money split.excessRefundable],[money advance]]
  let opening := if family then
    [[credit],[cap],[valueIf used 200],[valueIf used (12000-d.familyDollarsBefore : Nat)]] ++ available ++
    [[wage],[wage],[traceIf used "Expanded sick-leave reasons"],[wage],[wage],[wage],[valueIf used 12000],[breach]]
  else
    [[credit],[valueIf used (if d.higher then 511 else 200),cap],
     [countIf q.serviceDay.valid (10-d.sickDaysBefore)],[countIf used 10],[countIf q.serviceDay.valid d.sickDaysBefore]] ++
    available ++ [[wage],[wage],[wage],[wage],
    [traceIf (used && (q.reason==.exposedTest || q.reason==.vaccination)) "Test or immunization included"],
    [countIf used d.sickDaysBefore],[breach]]
  let benefits := [[health],[health],[health],[valueIf used (d.pension+d.apprentice)],[db],[apprentice]]
  let bargained := if family then
    [[db],[db],[db],[pensionRate],[hrs],[apprentice],[apprentice],[apprentice],[appRate],[hrs]]
  else
    [[db],[db],[db],[pensionRate],[db],[pensionRate],[db],[pensionRate],[hrs],
     [apprentice],[apprentice],[apprentice],[appRate],[apprentice],
     [traceIf (used && q.registeredApprenticeshipRate>0) "Registered program"],[appRate],[apprentice],[appRate],[hrs]]
  let barred := x.leave.discriminates family
  let tax := [[money a.employmentTax],[money a.employerHICents],[money a.employerRailHICents],[wage],
    [credit,ratioIf used q.researchOrCaresOverlapCents 100,traceIf used "Bar reuse under 45A, 45P, 45S, 51, 3134 or the other leave credit"],
    [valueIf (q.used.electedOut>0) q.used.electedOut],[traceIf (a.kind==.federal) "Federal employer excluded"],
    [dateIf ok (a.assessmentFloor false)],[dateIf ok a.originalFiled],[dateIf ok a.deemedFiled6501]]
  let waiver := traceIf a.secretaryAcceptsAnticipatoryDepositFailure "Waive section 6656 deposit penalty"
  opening ++ benefits ++ bargained ++ tax ++ grantRows q.used ++
    [[checkIf (!ok) "Review group, day and payroll evidence"],
     [checkIf used "Apply anti-abuse rules"],[traceIf used "Simplified recordkeeping"],[waiver],
     [money split.recapture],[wage],[money advance],[health],
     [dateIf used q.serviceDay],[waiver],[traceIf barred "Discrimination denies quarter's credit"]]

def sickRows (x : LeaveFocus) := dailyLeaveRows x false
def familyLeaveRows (x : LeaveFocus) := dailyLeaveRows x true

def increasedTaxRows (x : LeaveFocus) : TradeRows :=
  let days := x.leave.days x.quarter
  let increased := fun family =>
    ratioIf days.isSome (((daysFor (days.getD []) family).map (·.employerTaxCents)).sum) 100
  [[increased false,increased true],
   [ratioIf days.isSome (leaveDue (days.getD []) false + leaveDue (days.getD []) true) 100]]

end TaxLaw.BusinessCreditsLaw
