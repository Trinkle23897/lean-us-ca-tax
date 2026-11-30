import TaxLaw.WorkCertificates

namespace TaxLaw.BusinessCreditsLaw
open Lean CodeConstructionLaw
open California (Date)

structure MixedEarnings where
  days : Nat
  wageServiceUnits : Nat
  totalServiceUnits : Nat
  otherServicePayCents : Nat
  deriving Repr, ToJson, FromJson

/-- Measure services by time, including fractions of a day. The
    period length test uses consecutive calendar days. -/
def wagesForMixedPeriod (otherwise : Nat) (m : MixedEarnings) : Option Nat := do
  guard (m.days > 0 && m.totalServiceUnits > 0 && m.wageServiceUnits ≤ m.totalServiceUnits)
  if m.days > 31 then return otherwise
  if 2*m.wageServiceUnits ≥ m.totalServiceUnits then return otherwise+m.otherServicePayCents
  return 0

structure OccasionalWages where
  paymentCents : Nat := 0
  daysIncludingHolidays : Nat := 0
  daysElapsedSinceLatestPaymentStartOrJan1 : Bool := false
  weeklyPerjuryStatement : Bool := false
  nearestDollar : Bool := false
  bracketMethod : Bool := false
  deriving Repr, ToJson, FromJson

def weeklyMethod (r : OccasionalWages) := r.weeklyPerjuryStatement && r.daysIncludingHolidays < 7
def irregularTax (w : WageW4) (r : OccasionalWages) : Option Nat := do
  guard (r.daysIncludingHolidays > 0 && coherentW4 w)
  if w.noTaxLastAndThisYear then return 0
  let week := weeklyMethod r
  let count := if week then 1 else r.daysIncludingHolidays
  let period := if week then PayPeriod.weekly else .daily
  let cert := {w with extraCents := 0}
  if r.bracketMethod then
    if let some tax := manualWageTax period cert (r.paymentCents/count) then
      return tax*count+w.extraCents
  let pay := if r.nearestDollar then 100*Payroll.dollars r.paymentCents else r.paymentCents
  return federalPayTotal period cert count pay+w.extraCents

theorem only_short_mixed_periods :
    wagesForMixedPeriod 30000 ⟨31,10,20,9000⟩ = some 39000 ∧
    wagesForMixedPeriod 30000 ⟨31,9,20,9000⟩ = some 0 ∧
    wagesForMixedPeriod 30000 ⟨32,9,20,9000⟩ = some 30000 ∧
    irregularTax {} ⟨120000,5,true,false,false,true⟩ = some 10650 :=
  by decide +kernel

structure WageEstimate where
  estimatedGrossCents : Nat := 0
  periodsInQuarter : Nat := 0
  actualQuarterTaxCents : Nat := 0
  withheldSoFarCents : Nat := 0
  methodsAndReconciliationWindowVerified : Bool := false
  deriving Repr, ToJson, FromJson

structure ReportedTipTax where
  reportedCents : Nat := 0
  totalEmployerMonthCents : Nat := 0
  earlySmallStatementElection : Bool := false
  calculatedTaxOnTips : Nat := 0
  controlledPayAndExtraFundsExcludingTips : Nat := 0
  requiredEmployeeFicaOrRail : Nat := 0
  statementAndCollectionYearVerified : Bool := false
  deriving Repr, ToJson, FromJson

def collectibleTipIncome (q : ReportedTipTax) : Option Nat := do
  guard (q.statementAndCollectionYearVerified && q.reportedCents ≤ q.totalEmployerMonthCents)
  if q.reportedCents == 0 || (q.totalEmployerMonthCents < 2000 && !q.earlySmallStatementElection) then return 0
  return min q.calculatedTaxOnTips (q.controlledPayAndExtraFundsExcludingTips-q.requiredEmployeeFicaOrRail)

structure EmployerPayInquiry where
  prior : EarlierPay := {}
  payment : WagePayment
  replacement : Option NewW4 := none
  mixed : Option MixedEarnings := none
  otherPeriod : Option OccasionalWages := none
  issuer : Option Withheld.Agent := none
  crossYear : Bool := false
  sharedPayAgent : Bool := false
  unperiodizedAdvance : Bool := false
  quarterEstimate : Option WageEstimate := none
  /-- Reported separately on the W-2. The first amount requires an
      ordinary cash-commission retail salesperson and filed information.
      The second requires timely employer notice of the election. -/
  commissionFringeCents : Nat := 0
  highwayVehicleReportOnlyCents : Nat := 0
  tipTax : Option ReportedTipTax := none
  deriving Repr, ToJson, FromJson

def reviewedWagePayment (x : EmployerPayInquiry) : Option WagePayment := do
  let p := x.payment
  guard (x.commissionFringeCents+x.highwayVehicleReportOnlyCents ≤ p.usReportOnly)
  let w ← if let some c := x.replacement then (effectiveClaim p.paidOn c).map Prod.snd else some p.w4
  let ordinary := p.wages.federalIncome
  let gross ← if let some m := x.mixed then wagesForMixedPeriod ordinary m else some ordinary
  return {p with w4 := w,wages := {p.wages with federalIncome := gross}}

def wageMethodRows (x : EmployerPayInquiry) (p : WagePayment) (a : Option PaycheckResult) : CreditRows :=
  let w := p.w4
  let n := annualPeriods p.period
  let s := p.supplemental
  let full := s.us
  let low := supplementalBelowMillion x.prior.combinedSupplementalUS s
  let aRegular := p.relatedRegularPay.map (·.federalBase)
  let ordinary := payUnderCertificate p low
  let e := x.quarterEstimate.getD {}
  let k := e.periodsInQuarter
  let regular := a.isSome
  let special := regular && (full > 0 || x.crossYear || x.sharedPayAgent || x.unperiodizedAdvance)
  let quarterly := regular && e.methodsAndReconciliationWindowVerified && k > 0
  let annual := regular && p.method == .ordinary && ordinary > 0
  let cumulative := regular && (match p.method with | .cumulative _ => true | _ => false)
  let partialYear := match p.method with | .partYear .. => true | _ => false
  let (old,skipped) := (payrollAveraging p.method).getD (januaryStart,0)
  let periods := old.earlierPeriods+1
  let total := old.earlierWageCents+ordinary
  let allTax := federalPayTotal p.period w periods total+periods*w.extraCents
  let withheld := (a.map (·.required.federalIncome)).getD 0
  let topUp := (a.map (·.usVoluntary)).getD 0
  let tips := x.tipTax.bind collectibleTipIncome
  [[note special "Apply supplemental or overlapping payment regulations"],
   [payInCents (regular && aRegular.isSome) (aRegular.getD 0)],
   [note x.unperiodizedAdvance "Payment without wage period made before regular period expires"],
   [note x.crossYear "Period overlaps two calendar years"],
   [note x.sharedPayAgent "Agent pays same employee for multiple employers"],
   [payInCents special withheld,rateWhen (special && low > 0 && s.flatUS && !w.noTaxLastAndThisYear) 2200,
    rateWhen (special && full > low) 3700,note special "Limit multiple use of withholding allowance"],
   [note regular "Authorized alternative payroll methods"],
   [requireReview (x.quarterEstimate.isSome && !quarterly) "Check estimated quarter and adjustment period"],
   [payInCents quarterly e.estimatedGrossCents],
   [fractional quarterly e.estimatedGrossCents (100*k),
    payInCents quarterly (nearestPay (federalPayTotal p.period w k e.estimatedGrossCents) k)],
   [payInCents quarterly (e.actualQuarterTaxCents-e.withheldSoFarCents),
    payInCents quarterly (e.withheldSoFarCents-e.actualQuarterTaxCents),
    note quarterly "Reconcile to ordinary quarter liability, including 30-day tip adjustment period"],
   [note annual "Annual percentage method"],
   [payInCents annual (ordinary*n)],
   [payInCents annual (federalPayTotal .annual w 1 (ordinary*n))],
   [payInCents annual (federalPayTotal p.period w 1 ordinary)],
   [note cumulative "Employee requests cumulative method"],
   [payInCents cumulative total],[fractional cumulative total (100*periods)],
   [payInCents cumulative allTax],[payInCents cumulative (allTax-old.earlierWithheldCents)],
   [payInCents cumulative withheld],
   [countWhen (regular && partialYear) skipped,payInCents (regular && partialYear) withheld,
    requireReview (partialYear && !regular) "Check term, 245-day ceiling and signed request"],
   [payInCents (w.extraCents > 0) w.extraCents],
   [payInCents (regular && w.extraCents > 0) topUp,note (topUp > 0) "Increase is required withholding"],
   [payInCents (regular && x.commissionFringeCents > 0) x.commissionFringeCents,
    note (x.commissionFringeCents > 0) "Retail commission exception requires filing prescribed information"],
   [payInCents tips.isSome (tips.getD 0),
    requireReview (x.tipTax.isSome && tips.isNone) "Verify §6053 statement, controlled funds and prior FICA or rail collection"]]

/-- IRS Publication 15 (2025) §7, examples 2–4. The second bonus
    includes the first one in the federal aggregate. -/
def mayBonus (second flat : Bool) : WagePayment :=
  let amount := if second then 2000 else 1000
  let gross := {checkWages amount with federalIncome := 0,stateIncome := 0}
  {paidOn := ⟨2025,5,if second then 29 else 15⟩,period := .monthly,method := .manualBracket,
   wages := gross,supplemental :=
     {us := 100*amount,ca := 100*amount,separatelyStated := true,flatUS := flat,stockOptionOrBonus := true},
   cashAfterOtherRequiredCharges := 100*amount,
   relatedRegularPay := some ⟨if second then 300000 else 200000,if second then 19000 else 7700,
     200000,periodCA .monthly {} 200000⟩}

def twiceInMay : WageJob :=
  ⟨7,.privateFirm,.paydays false 0
    [{wageStub 5 2000 with method := .manualBracket},mayBonus false false,mayBonus true false],true⟩

theorem bonuses_reconcile_with_prior_supplements :
    manualWageTax .monthly {} 200000 = some 7700 ∧
    (paycheck {} (mayBonus false false)).map (·.required.federalIncome) = some 11300 ∧
    (paycheck {} (mayBonus true false)).map (·.required.federalIncome) = some 23700 ∧
    (paycheck {regularWithheldThisOrLastYear := true} (mayBonus false true)).map
      (·.required.federalIncome) = some 22000 ∧
    (reportedOrComputed twiceInMay).map (·.withheld.federalIncome) = some 42700 ∧
    (paycheck {} {wageStub 5 2000 with supplemental := crossingBonus false}).isNone = true :=
  by decide +kernel

end TaxLaw.BusinessCreditsLaw
