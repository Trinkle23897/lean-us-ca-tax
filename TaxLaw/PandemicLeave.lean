import TaxLaw.MarketEntries
import TaxLaw.LeaveCredits

namespace TaxLaw.BusinessCreditsLaw
open Lean CodeConstructionLaw
open California (Date)

/-- Costs already used on another claim; each dollar appears at most once. -/
structure WageUse where
  pppClaimed : Nat := 0
  pppDenied : Nat := 0
  venueGrant : Nat := 0
  restaurantGrant : Nat := 0
  electedOut : Nat := 0
  otherIncompatibleCredits : Nat := 0
  deriving Repr, ToJson, FromJson

def WageUse.excluded (a : WageUse) :=
  a.pppClaimed - a.pppDenied + a.venueGrant + a.restaurantGrant +
    a.electedOut + a.otherIncompatibleCredits

def grantRows (u : WageUse) : TradeRows :=
  let p := u.pppClaimed-u.pppDenied
  let paid := fun n : Nat => valueIf (n>0) n
  let restored := paid u.pppDenied
  [[paid (p+u.venueGrant+u.restaurantGrant)],[paid p],[paid u.venueGrant],[paid u.restaurantGrant],
   [restored],[restored],[restored],[checkIf (u.pppClaimed>0) "Determine nonforgiveness under the governing PPP program"]]

inductive PandemicEmployer where
  | privateTrade | federal | federalCharterExempt | stateLocal | otherExempt
  | publicUniversity | publicHospital
  deriving DecidableEq, Repr, ToJson, FromJson

structure ReliefReturn where
  kind : PandemicEmployer
  groupPayrollAndHistoryVerified : Bool
  year : Nat
  quarter : Nat
  employerHICents : Nat
  employerRailHICents : Nat := 0
  originalFiled : Date
  deemedFiled6501 : Date
  claimFiled : Date
  seekingRefund : Date
  assessmentDay : Date
  secretaryAcceptsAnticipatoryDepositFailure : Bool := false
  thirdPartyPayor : Bool := false
  deriving Repr, ToJson, FromJson

def ReliefReturn.valid (a : ReliefReturn) :=
  a.groupPayrollAndHistoryVerified && 0<a.quarter && a.quarter≤4 &&
    a.originalFiled.valid && a.deemedFiled6501.valid && a.claimFiled.valid &&
    (a.originalFiled.year*12+a.originalFiled.month>a.year*12+3*a.quarter) &&
    a.claimFiled.stamp≥a.originalFiled.stamp && a.seekingRefund.valid &&
    a.seekingRefund.stamp≥a.claimFiled.stamp && a.assessmentDay.valid

def ReliefReturn.assessmentFloor (a : ReliefReturn) (employeeRetention : Bool) :=
  let old := if a.originalFiled.stamp<a.deemedFiled6501.stamp then a.deemedFiled6501 else a.originalFiled
  if employeeRetention && a.assessmentDay.stamp>20250704 then
    ISO.afterMonths (if old.stamp<a.claimFiled.stamp then a.claimFiled else old) 72
  else ISO.afterMonths old 60

def ReliefReturn.employmentTax (a : ReliefReturn) :=
  a.employerHICents+a.employerRailHICents

inductive LeaveReason where
  | personalIsolation | diagnosis | exposedTest | vaccination | care | otherPermitted | unrelated
  deriving DecidableEq, Repr, ToJson, FromJson

structure LeavePayment where
  serviceDay : Date
  family : Bool
  reason : LeaveReason
  expansionOrSickActSatisfied : Bool
  qualifiedPay : Nat
  used : WageUse := {}
  hoursAllowed : Nat := 0
  bargainedPensionRate : Nat := 0
  registeredApprenticeshipRate : Nat := 0
  healthExpenseAllocatedToAllowedOnly : Nat := 0
  remainingEmployerSocialBaseForThisPay : Nat := 0
  exemptFromHI : Bool := false
  researchOrCaresOverlapCents : Nat := 0
  deriving Repr, ToJson, FromJson

structure LeaveClaim where
  daysPreviouslyUsedAfterMarch : Nat := 0
  familyDollarsPreviouslyUsed : Nat := 0
  /-- Paid in the return quarter. Combine each type once per service day. -/
  payments : List LeavePayment
  deriving Repr, ToJson, FromJson

structure EmployerLeave where
  employeesUnderFFCRA : Nat
  discriminatorySickAvailability : Bool := false
  discriminatoryFamilyAvailability : Bool := false
  workers : List LeaveClaim
  advanceSickCents : Nat := 0
  advanceFamilyCents : Nat := 0
  deriving Repr, ToJson, FromJson

def EmployerLeave.discriminates (x : EmployerLeave) (family : Bool) :=
  if family then x.discriminatoryFamilyAvailability else x.discriminatorySickAvailability

def EmployerLeave.allowed (x : EmployerLeave) (a : ReliefReturn) (family : Bool) :=
  let state := [PandemicEmployer.stateLocal,.publicUniversity,.publicHospital].contains a.kind
  a.kind != .federal && (state || x.employeesUnderFFCRA < 500) && !x.discriminates family

structure DailyCredit where
  claim : LeavePayment
  sickDaysBefore : Nat
  familyDollarsBefore : Nat
  higher : Bool
  wage : Nat
  pension : Nat
  apprentice : Nat
  employerTaxCents : Nat
  creditBeforeOverlap : Nat
  deriving Repr, ToJson

def DailyCredit.base (d : DailyCredit) := d.wage+d.pension+d.apprentice

def LeavePayment.price (p : LeavePayment) (a : ReliefReturn) (x : EmployerLeave)
    (sickDays familyDollars : Nat) : Option DailyCredit := do
  guard (p.serviceDay.valid && p.serviceDay.year*12+p.serviceDay.month≤a.year*12+3*a.quarter &&
    p.used.pppDenied≤p.used.pppClaimed && p.used.excluded≤p.qualifiedPay)
  let qualified := p.qualifiedPay-p.used.excluded
  let db := p.bargainedPensionRate*p.hoursAllowed
  let apprentice := p.registeredApprenticeshipRate*p.hoursAllowed
  let high := [LeaveReason.personalIsolation,.diagnosis,.exposedTest,.vaccination].contains p.reason
  let eligible := x.allowed a p.family && p.reason != .unrelated && p.expansionOrSickActSatisfied && qualified>0
  let day : Payroll.LeaveDay :=
    ⟨p.serviceDay,high,qualified+db+apprentice,p.healthExpenseAllocatedToAllowedOnly,0,sickDays,familyDollars,eligible⟩
  let cap := if Payroll.period day then Payroll.leaveBase p.family day else 0
  let wage := min cap qualified
  let pension := min (cap-wage) db
  let tax := Payroll.tax (min wage p.remainingEmployerSocialBaseForThisPay) 620 +
    (if p.exemptFromHI then 0 else Payroll.tax wage 145)
  let total := Payroll.leaveCredit p.family {day with eligibleActualEmployerTaxOnAllowedOnlyCents := tax}
  return ⟨p,sickDays,familyDollars,high,wage,pension,cap-wage-pension,tax,total⟩

def LeaveClaim.daily (c : LeaveClaim) (a : ReliefReturn) (x : EmployerLeave) :
    Option (List DailyCredit) := do
  let mut days := c.daysPreviouslyUsedAfterMarch
  let mut dollars := c.familyDollarsPreviouslyUsed
  let mut results := []
  let mut seen := []
  guard (days≤10 && dollars≤12000)
  for p in c.payments do
    let key := (p.family,p.serviceDay.stamp)
    guard (!seen.contains key)
    seen := key::seen
    let d ← p.price a x days dollars
    if p.family then dollars := dollars + d.base
    else if d.base>0 then days := days+1
    results := d::results
  return results.reverse

def EmployerLeave.days (x : EmployerLeave) (a : ReliefReturn) : Option (List DailyCredit) := do
  guard a.valid
  return (← x.workers.mapM (fun worker => worker.daily a x)).flatten

structure ReliefSplit where
  allowed : Nat
  againstHITax : Nat
  excessRefundable : Nat
  stillPayableAfterAdvance : Nat
  recapture : Nat
  deriving DecidableEq, Repr, ToJson

def settleAdvance (credit capacity advance : Nat) : ReliefSplit :=
  ⟨credit,min capacity credit,credit-capacity,credit-advance,advance-credit⟩

theorem advances_reconcile (credit capacity paid : Nat) :
    let r := settleAdvance credit capacity paid
    r.againstHITax+r.excessRefundable = credit ∧
    paid+r.stillPayableAfterAdvance = credit+r.recapture := by
  simp only [settleAdvance]
  omega

def daysFor (days : List DailyCredit) (family : Bool) :=
  days.filter (fun d => d.claim.family==family)

def leaveDue (days : List DailyCredit) (family : Bool) :=
  let claims := (daysFor days family).filter (fun d => d.base>0)
  (claims.map (·.creditBeforeOverlap)).sum - (claims.map (·.claim.researchOrCaresOverlapCents)).sum

def leaveSettlement (a : ReliefReturn) (x : EmployerLeave) (days : List DailyCredit) (family : Bool) :=
  let capacity := a.employmentTax - (if family then leaveDue days false else 0)
  settleAdvance (leaveDue days family) capacity (if family then x.advanceFamilyCents else x.advanceSickCents)

end TaxLaw.BusinessCreditsLaw
