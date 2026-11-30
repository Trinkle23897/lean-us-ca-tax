import TaxLaw.EarningsPeriods

namespace TaxLaw.BusinessCreditsLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)

/-- Payors and benefit requests may be independent. A wage event
    computes one required amount and an actual amount. Special
    categories have their own collection and reporting procedures. -/
structure PayorsWithholding where
  employer : EmployerPayInquiry
  benefit : Option OtherWageBenefit := none
  voluntary : Option VoluntaryIncome := none
  wager : Option WagerProceeds := none
  tribal : Option TribalPayment := none
  deriving Repr, ToJson, FromJson

def regularWithholdingRows (x : EmployerPayInquiry) (p : WagePayment) (a : Option PaycheckResult) : CreditRows :=
  let w := p.w4
  let ok := a.isSome
  let payroll := (a.map (·.required.federalIncome)).getD 0
  let t := x.otherPeriod.getD {}
  let separate := x.otherPeriod.bind (irregularTax w)
  let subject := payUnderCertificate p (supplementalBelowMillion x.prior.combinedSupplementalUS p.supplemental)
  let manual := p.method == .manualBracket && subject > 0
  let computed := manualWageTax p.period w subject
  let occasional := separate.isSome
  let daily := occasional && !t.bracketMethod
  let bracket := occasional && t.bracketMethod
  let elapsed := t.daysElapsedSinceLatestPaymentStartOrJan1
  let fullWeek := weeklyMethod t
  let issuer := x.issuer.getD (shortPayroll false)
  let relief := x.issuer.isSome && issuer.taxSubsequentlyPaid && issuer.actuallyHeld < issuer.required
  [[payInCents ok payroll,payInCents ok ((a.map (·.employeeWithheld.federalIncome)).getD 0),
    requireReview (!ok) "Verify wage classification, withholding history, form validity, methods and funds"],
   [countWhen ok (annualPeriods p.period),payInCents ok p.wages.federalIncome],
   [note ok "Use 2025 IRS Publication 15-T withholding tables"],
   [fractional ok (federalPayAdjust w) (annualPeriods p.period)],
   [countWhen (daily && !elapsed) t.daysIncludingHolidays, payInCents daily (separate.getD 0),
    requireReview (x.otherPeriod.isSome && !occasional) "Count days inclusively for a period or elapsed days since the latest statutory event"],
   [countWhen (daily && elapsed) t.daysIncludingHolidays],
   [note (daily && fullWeek) "Use weekly payroll on aggregate week under signed statement"],
   [money (daily && t.nearestDollar) (Payroll.dollars t.paymentCents)],
   [payInCents (ok && manual) payroll,payInCents bracket (separate.getD 0)],
   [countWhen (bracket && !elapsed) t.daysIncludingHolidays],
   [countWhen (bracket && elapsed) t.daysIncludingHolidays],
   [note (bracket && fullWeek) "Use aggregate week's bracket under signed statement"],
   [note (manual && computed.isNone) "Use percentage computation outside table range. Nearest dollar permitted"],
   [payInCents (ok && manual && computed.isSome) (computed.getD 0)],
   [money relief (Withheld.outstanding issuer),money relief issuer.otherwiseImposedPenaltyAndInterest,
    note relief "Employee payment relieves unwithheld principal. Preserve penalties and interest"],
   [payInCents (ok && x.mixed.isSome) p.wages.federalIncome]]

def vehicleAndStockRows (x : EmployerPayInquiry) (p : WagePayment) (ready : Bool) : CreditRows :=
  let noncash := ready && x.highwayVehicleReportOnlyCents > 0
  let stock := ready && p.supplemental.section83i
  [[note noncash "Exclude highway vehicle benefit from withholding on timely employee notice"],
   [payInCents noncash x.highwayVehicleReportOnlyCents,note noncash "Include benefit on §6051 statement"],
   [note noncash "Employer vehicle benefit"],
   [note noncash "Otherwise constitutes §3401 wages"],
   [note noncash "Highway motor vehicle provided for employee use"],
   [payInCents stock p.supplemental.us],
   [rateWhen stock 3700,payInCents stock (payrollPercent p.supplemental.us 3700)],
   [note stock "Apply noncash fringe collection rules under §3501(b)"]]

def wageDeductionRows (q : PayorsWithholding) : CreditRows :=
  let x := q.employer
  let evaluated := reviewedWagePayment x
  let p := evaluated.getD x.payment
  let a := evaluated.bind (paycheck x.prior)
  regularWithholdingRows x p a ++ wageCertificateRows x.replacement p.paidOn p.w4 ++
  wageMethodRows x p a ++ familyAllowanceRows x.replacement p.w4 ++
  benefitWageRows q.benefit ++ voluntaryRows q.voluntary ++ wageringRows q.wager ++
  tribalDistributionRows q.tribal ++ vehicleAndStockRows x p a.isSome

def wageAndRequests : PayorsWithholding :=
  {employer := {payment := firstTermPayday 5000},benefit := some (weeklySick 9 8000),
   voluntary := some ⟨.socialSecurityOrTierOne,180000,true,22,0⟩}
def otherIncomeTax : PayorsWithholding :=
  {employer := {payment := mayBonus true false},
   wager := some (racetrackPayout 602000), tribal := some (perCapitaTribal true)}

def stockPayroll (x : WithholdingWages) (p : WagePayment) : Option WagePayment := do
  let (cents,date) ← equityWageCents x
  guard (x.independentExclusionsStatusAndPeriodsVerified && p.supplemental.us == 0)
  if cents == 0 then return p
  guard (date == some p.paidOn.stamp)
  let s := {p.supplemental with us := cents,section83i := true}
  return {p with supplemental := s}

theorem section83i_even_when_exempt :
    let pay := {wageStub 7 5500 with
      paidOn := ⟨2025,7,16⟩,cashAfterOtherRequiredCharges := 1600000,w4 := {noTaxLastAndThisYear := true}}
    ((stockPayroll (vestedIncome true) pay).bind (paycheck {})).map (·.required.federalIncome) = some 1369000 ∧
    collectibleTipIncome ⟨2000,2000,false,480,400,153,true⟩ = some 247 ∧
    collectibleTipIncome ⟨1000,1000,false,240,400,77,true⟩ = some 0 :=
  by decide +kernel

inductive WithholdingAtSource where
  | deductFromWages (payors : PayorsWithholding)
  deriving Repr, ToJson, FromJson

def wageDeductionPlan : WithholdingAtSource → Plan CreditEffect
  | .deductFromWages x => ⟨"US:3402",wageDeductionRows x⟩

abbrev withholdOnPaymentsRule := readPlan wageDeductionPlan
theorem withholdOnPayments_cases (k : String) (x : WithholdingAtSource) (v : Judgments CreditEffect) :
    resolve (withholdOnPaymentsRule k) x = some v ↔ permits (withholdOnPaymentsRule k) x v :=
  prescribed_effect _ _ _

end TaxLaw.BusinessCreditsLaw
