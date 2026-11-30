import TaxLaw.RetentionQuarter

namespace TaxLaw.BusinessCreditsLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (Resolution resolve permits prescribed_effect)

def retentionRows (x : QuarterRelief) : TradeRows :=
  let a := x.facts.quarter
  let r := pandemicQuarter x
  let q := x.retention.getD exampleSuspension
  let t := r.bind (·.retention)
  let ok := t.isSome
  let yes := ok && q.active a
  let allowed := (t.map (·.quarterEligible)).getD false
  let startup := (t.map (·.startupLimit)).getD false
  let c := ((r.map (·.erc)).getD (settleAdvance 0 0 0))
  let money := fun n : Nat => ratioIf ok n 100
  let award := money c.allowed
  let accepted := traceIf allowed "Eligible quarter"
  let active := traceIf yes "Carried on trade or equivalent"
  let ceiling := (r.map (·.retentionAdvanceCeilingCents)).getD 0
  let wage : Option Nat := ((r.map (·.cappedByRetentionWorker)).getD [])[x.employeeIndex]?
  let pay := valueIf wage.isSome (wage.getD 0 : Nat)
  let w := if ok then q.employees[x.employeeIndex]? else none
  let used := (w.map (·.excludedFromSelectedPeriod)).getD {}
  let c19 := q.measured.sameQuarter2019.isSome
  let prior := ok && q.electPrior.isSome
  let start := traceIf startup "Recovery startup"
  let govt := [PandemicEmployer.stateLocal,.federal,.publicUniversity,.publicHospital].contains a.kind
  let exempt := a.kind==.otherExempt || a.kind==.federalCharterExempt
  let publicEntity := traceIf (yes && govt) "Public college or medical provider"
  let taxable := money a.employmentTax
  let amended := a.assessmentDay.stamp>20250704
  let floor := a.assessmentFloor true
  let refund := (r.bind (·.protectedDeductionRefundThrough)).isSome
  [[award,traceIf ((t.map (·.cutoffApplies)).getD false) "Claim barred by P.L. 119-21 section 70605(d)"],
   [pay],[valueIf startup 50000],[money c.againstHITax],[money c.excessRefundable],
   [accepted],[taxable],[money a.employerHICents],[money a.employerRailHICents],
   [accepted],[active],[accepted],[traceIf (allowed && q.governmentSuspension) "Suspension by order"],
   [valueIf (allowed && q.decline) q.measured.revenue],[start],
   [valueIf (ok && !c19) q.measured.reference],[traceIf prior "Prior quarter elected"],
   [valueIf prior q.measured.revenue],[countIf prior (a.quarter-1)],
   [valueIf (prior && c19) q.measured.reference],[valueIf (prior && !c19) q.measured.reference],
   [checkIf prior "Timely election"],[traceIf (yes && exempt) "501(c) employer"],
   [traceIf (yes && exempt) "All operations"],[valueIf (yes && exempt) q.measured.revenue],
   [pay],[countIf (allowed && !q.small && !q.distress) q.averageFullTimeInBaseYear],
   [countIf (allowed && q.small) q.averageFullTimeInBaseYear],
   [valueIf (allowed && q.small && q.governmentSuspension) (w.map (·.shutdownPeriod) |>.getD 0)],
   [valueIf (allowed && q.small && q.decline) (w.map (·.wholeQuarter) |>.getD 0)],
   [countIf (ok && q.businessBegan.year>2019) 2020],
   [valueIf (allowed && q.distress) (w.map (·.wholeQuarter) |>.getD 0)],
   [ratioIf (allowed && q.distress) q.measured.revenue q.measured.reference],
   [valueIf ok used.otherIncompatibleCredits],[pay],[traceIf w.isSome "Include excludable health plan expense"],
   [checkIf w.isSome "Allocate health cost pro rata"],[start],[dateIf startup q.businessBegan],
   [valueIf startup q.averageAnnualReceipts],[pay],[checkIf (!ok) "Verify single-employer group and payroll"],
   [award,traceIf ((w.map (·.relatedPerson)).getD false) "Related employee excluded"],
   [traceIf (ok && govt && !q.active a) "Government excluded"],[publicEntity],
   [traceIf (yes && a.kind==.federalCharterExempt) "501(c)(1)"],[publicEntity],
   [traceIf (yes && a.kind==.publicUniversity) "College or university"],
   [traceIf (yes && a.kind==.publicHospital) "Medical or hospital care"],[publicEntity],
   [valueIf ok used.electedOut]] ++ grantRows used ++
  [[traceIf a.thirdPartyPayor "3511(d)(2) credit to customer"],
   [traceIf (ok && ceiling==0) "No advance"],[money ceiling],
   [valueIf (ok && q.electedSeasonalQuarterPay.isSome) (q.electedSeasonalQuarterPay.getD 0)],
   [countIf (ok && q.businessBegan.year>2019) 2020],[money c.stillPayableAfterAdvance,
    traceIf (ok && q.failedToReconcile && q.advanceCents>0) "Math error under 6213(b)"],[money c.recapture],
   [traceIf a.secretaryAcceptsAnticipatoryDepositFailure "Waive 6656 deposit penalty"],
   [dateIf ok floor],[dateIf ok a.originalFiled],[dateIf ok a.deemedFiled6501],[dateIf (ok && amended) a.claimFiled],
   [dateIf refund floor],[checkIf refund "Deduction denied if the credit were proper"],
   [checkIf ok "Apply Treasury reporting guidance"],[money ceiling],
   [traceIf a.thirdPartyPayor "Third-party reporting"],[checkIf ok "Related employers and anti-abuse"],
   [traceIf a.thirdPartyPayor "Customer liable for credit and payroll provider reports"],
   [accepted,countIf allowed a.quarter]]

def pandemicReturnRule (k : String) (x : QuarterRelief) : Option (Resolution PeriodRelief) := do
  guard (["US:3131","US:3132","US:3133","US:3134"].contains k)
  let r ← pandemicQuarter x
  return .onlyWhen true r r

theorem pandemicReturn_exact (k : String) (x : QuarterRelief) (r : PeriodRelief) :
    resolve (pandemicReturnRule k) x = some r ↔ permits (pandemicReturnRule k) x r :=
  prescribed_effect _ _ _

inductive ReliefQuestions where
  | sick (facts : LeaveFocus)
  | family (facts : LeaveFocus)
  | increase (facts : LeaveFocus)
  | retention (facts : QuarterRelief)
  deriving Repr, ToJson, FromJson

def paidReliefPlan : ReliefQuestions → Plan TradeEffect
  | .sick x => ⟨"US:3131",sickRows x⟩
  | .family x => ⟨"US:3132",familyLeaveRows x⟩
  | .increase x => ⟨"US:3133",increasedTaxRows x⟩
  | .retention x => ⟨"US:3134",retentionRows x⟩

abbrev paidReliefRule := readPlan paidReliefPlan
theorem paidRelief_cases (k : String) (x : ReliefQuestions) (v : Judgments TradeEffect) :
    resolve (paidReliefRule k) x = some v ↔ permits (paidReliefRule k) x v :=
  prescribed_effect _ _ _

end TaxLaw.BusinessCreditsLaw
