import TaxLaw.PensionWithholding
import TaxLaw.PeriodicWageWithholding
import TaxLaw.MarketEntries

namespace TaxLaw.BusinessCreditsLaw
open Lean CodeConstructionLaw
open California (Date)

structure PayerW4P where
  terms : WageW4 := {}
  step2OtherPensionsJobs : Int := 0
  deriving Repr, ToJson, FromJson

/-- Publication 15-T, Worksheet 1B. Keep a negative adjusted payment
    through the addition of other wages/pensions in step 2m. -/
def pensionPercentage (frequency : PayPeriod) (p : PayerW4P) (designated : Nat) : Option Nat := do
  let w := p.terms
  let second := p.step2OtherPensionsJobs
  guard (coherentW4 w && !w.checkedStep2 && !w.nraAmountRequired && !w.noTaxLastAndThisYear &&
    (w.earlierAllowances.isNone || second==0))
  let rate := fun (n : Int) => wageRateAmount true (100*n.toNat) 1 (annualPaySchedule w.status false)
  let periods := annualPeriods frequency
  let adjusted := (designated:Int)*periods+w.otherIncome-federalPayAdjust w
  let base := if w.status == .married then 12900 else 8600
  let gross := if second==0 then rate adjusted else rate (second+adjusted) - rate (second-base)
  return nearestPay (gross-1000000*w.credits) (periods*10000)+w.extraCents

inductive PensionSource where
  | pension401 | annuity403a | plan301d | government457 | otherEmployer | ira | rothIra | licensedInsurance | other
  deriving Repr, DecidableEq, ToJson, FromJson

inductive DistributionMode where
  | installment | irregular | eligibleRollover | directToPlan
  deriving Repr, DecidableEq, ToJson, FromJson

inductive StatePensionElection where
  | noTax | wages (allowance : WageDE4) | specified (cents : Nat) | federalFraction | marriedThree
  deriving Repr, ToJson, FromJson

structure PensionCheck where
  day : Date
  plan : PensionSource
  distribution : DistributionMode
  frequency : PayPeriod := .annual
  pre2022DefaultContinues : Bool := false
  effectiveW4P : Option PayerW4P := none
  effectiveFederalElectionPercent : Option Nat := none
  nonperiodicElectionContinues : Bool := false
  correctNumber : Bool := true
  irsIncorrectNotice : Bool := false
  foreignDelivery : Bool := false
  certifiedForeignNonresidentAndOutside877 : Bool := false
  taxableWageWithout3405 : Bool := false
  subjectToChapter3EvenIfTreaty : Bool := false
  dividend404k : Bool := false
  receivedExceptEmployerStock : Nat
  employerStock : Nat := 0
  fractionalCashOnly : Bool := false
  amountExcludable : Nat := 0
  eligibleRolloverTotalForYear : Option Nat := none
  payorDirected : Bool := false
  informationProvided : Bool := false
  residentCA : Bool
  state : StatePensionElection := .federalFraction
  skipUnderTenCalifornia : Bool := false
  actualUSCents : Option Nat := none
  actualCACents : Option Nat := none
  deriving Repr, ToJson, FromJson

def administratorWithholds (s : PensionSource) :=
  [PensionSource.pension401,.annuity403a,.plan301d,.government457].contains s

def arrangementEmployer (s : PensionSource) := administratorWithholds s || s==.otherEmployer

def pensionInput (x : PensionCheck) : Option Payroll.Payment := do
  guard (x.day.valid2025 && x.amountExcludable≤x.receivedExceptEmployerStock+x.employerStock)
  let tin := x.correctNumber && !x.irsIncorrectNotice
  let certificate := if tin then x.effectiveW4P else none
  let defaultForm : WageW4 := if x.pre2022DefaultContinues then
      if tin then {status := .married,earlierAllowances := some 3} else {earlierAllowances := some 0}
    else {}
  let inUS := !x.foreignDelivery || x.certifiedForeignNonresidentAndOutside877
  let usePercent := x.effectiveFederalElectionPercent.filter (fun n => tin && (inUS || n≥10))
  let p := Payroll.Payment.mk .nonperiodic x.receivedExceptEmployerStock x.employerStock
    x.fractionalCashOnly x.amountExcludable (x.plan==.ira)
    (x.plan != .other && !x.taxableWageWithout3405 && !x.subjectToChapter3EvenIfTreaty && !x.dividend404k)
    inUS tin usePercent
    (administratorWithholds x.plan) x.payorDirected x.informationProvided
  let gross := Payroll.designated p
  let kind ← match x.distribution with
    | .installment => do
      let amount ← pensionPercentage x.frequency (certificate.getD ⟨defaultForm,0⟩) gross
      pure (Payroll.PensionKind.periodic amount)
    | .irregular => pure .nonperiodic
    | .directToPlan => pure .directRollover
    | .eligibleRollover => do
      guard ((x.eligibleRolloverTotalForYear.getD gross) ≥ gross &&
        (gross≥200 || x.eligibleRolloverTotalForYear.isSome))
      pure .rolloverToParticipant
  let chosen := {p with kind}
  guard (usePercent.all (Payroll.validPercent chosen) &&
    (x.distribution==.installment || certificate.isNone) &&
    ((x.distribution != .directToPlan && x.distribution != .eligibleRollover) || arrangementEmployer x.plan))
  return chosen

structure PensionPosting where
  designated : Nat
  hasTIN : Bool
  administratorLiable : Bool
  statutoryMaximumCents : Nat
  usCents : Nat
  caCents : Nat
  federalReceiptCents : Nat
  stateReceiptCents : Nat
  deriving Repr, DecidableEq, ToJson

def pensionCheckPosting (x : PensionCheck) : Option PensionPosting := do
  let input ← pensionInput x
  let h := Payroll.withholding input
  let small := x.distribution==.eligibleRollover && x.eligibleRolloverTotalForYear.any (· < 200)
  let us := if small && input.electionPercent.isNone then 0 else h.withheldCents
  let ca := if !x.residentCA || h.subjectTo3405==0 || x.distribution==.directToPlan then 0
    else match x.state with
    | .noTax => 0
    | .wages w => periodCA x.frequency w (100*h.subjectTo3405)
    | .specified n => n
    | .federalFraction => nearestPay us 10
    | .marriedThree => periodCA x.frequency {status := .married,regular := 3} (100*h.subjectTo3405)
  let held := if x.skipUnderTenCalifornia && ca<1000 then 0 else ca
  let a := x.actualUSCents.getD us
  let b := x.actualCACents.getD held
  guard (a+b≤100*(x.receivedExceptEmployerStock+x.employerStock))
  return ⟨h.subjectTo3405,input.rightTIN,us>0 && h.administratorLiable,h.legallyAvailableCents,us,held,a,b⟩

def pensionCheckRows (x : PensionCheck) : TradeRows :=
  let p := pensionInput x
  let posted := pensionCheckPosting x
  let value := (posted.map (·.designated)).getD 0
  let active := value>0
  let admin := posted.any (·.administratorLiable)
  let held := (posted.map (·.usCents)).getD 0
  let periodic := active && x.distribution==.installment
  let irregular := active && x.distribution==.irregular
  let direct := x.distribution==.directToPlan
  let transfer := direct || x.distribution==.eligibleRollover
  let plan := x.plan
  let foreign := x.foreignDelivery && (periodic || irregular)
  let waived := (p.bind (·.electionPercent))==some 0
  let certified := foreign && x.certifiedForeignNonresidentAndOutside877
  let invalidTIN := !x.correctNumber || x.irsIncorrectNotice
  [[ratioIf periodic held 100,checkIf posted.isNone "Verify certificate, IRA kind, annual rollover total and delivery"],
   [traceIf (periodic && waived) "Waiver until revoked"],[traceIf periodic "Effective under §3402(f)(3)"],
   [ratioIf (periodic && x.effectiveW4P.isNone && !invalidTIN) held 100],
   [ratioIf irregular held 100],[traceIf (irregular && waived) "Nonperiodic waiver"],
   [traceIf irregular "Apply W-4R election"],[traceIf (irregular && !x.nonperiodicElectionContinues) "Single payment"],
   [traceIf (irregular && x.nonperiodicElectionContinues) "Same arrangement"],
   [traceIf transfer "Eligible rollover"],[traceIf transfer "Supersedes (a) and (b)"],
   [ratioIf (transfer && !direct) held 100],[valueIf direct 0],[traceIf transfer "§402(f)(2)(A)"],
   [ratioIf (held>0 && !admin) held 100],[ratioIf admin held 100],
   [traceIf x.payorDirected "Directed payor"],[traceIf x.informationProvided "Information supplied"],
   [traceIf (administratorWithholds plan) "Potential administrator liability"],
   [traceIf (plan==.pension401) "§401(a)"],[traceIf (plan==.annuity403a) "§403(a)"],
   [traceIf (plan==.plan301d) "1975 Act"],[traceIf (plan==.government457) "Eligible state or local plan"],
   [traceIf active "Definitions"],[valueIf active value],[traceIf (arrangementEmployer plan) "Employer plan"],
   [traceIf (plan==.ira || plan==.rothIra) "Individual plan"],[traceIf (plan==.licensedInsurance) "Commercial annuity"],
   [traceIf (!active) "Check exclusions"],[traceIf x.taxableWageWithout3405 "Independent wages"],
   [valueIf (plan != .ira) x.amountExcludable],[traceIf x.subjectToChapter3EvenIfTreaty "Chapter 3"],
   [traceIf x.dividend404k "§404(k)"],[valueIf (plan==.ira) value],
   [valueIf periodic value],[valueIf (active && !periodic) value],[traceIf false "Reserved"],
   [traceIf (arrangementEmployer plan) "Deferred compensation"],[traceIf (plan==.licensedInsurance) "State-licensed issuer"],
   [traceIf admin "§414(g)"],[ratioIf active ((posted.map (·.statutoryMaximumCents)).getD 0) 100],
   [traceIf active "Separate arrangements"],[traceIf active "Prescribed election and revocation"],
   [traceIf periodic "Payor notices"],[traceIf periodic "Notice within six months through first payment"],
   [traceIf periodic "Repeat at first payment if previously given"],
   [traceIf periodic "Annual election and revocation reminder"],[traceIf irregular "Notify at distribution or authorized earlier date"],
   [traceIf (periodic || irregular) "Prescribed notice"],[ratioIf active held 100],
   [traceIf invalidTIN "TIN failure"],[traceIf (!x.correctNumber) "Missing number"],
   [traceIf x.irsIncorrectNotice "Incorrect notice"],[ratioIf invalidTIN held 100],
   [traceIf (foreign && !certified) "Waiver unavailable"],[traceIf certified "Exception certified"],
   [traceIf certified "Nonresident noncitizen"],[traceIf certified "Outside §877"],
   [traceIf active "Chapter 24 and related procedures"],[valueIf active value],[valueIf (active && waived) 0]]

def participantCheck (total : Nat) : PensionCheck := {
  day := ⟨2025,6,30⟩,plan := .pension401,distribution := .eligibleRollover,
  receivedExceptEmployerStock := 199,eligibleRolloverTotalForYear := some total,residentCA := true}

def pensionIncomeCheck : PensionCheck := {
  day := ⟨2025,4,7⟩,plan := .pension401,distribution := .installment,frequency := .monthly,
  effectiveW4P := some ⟨{extraCents := 5000},70000⟩,receivedExceptEmployerStock := 1000,residentCA := true}

theorem pension_income_stacked_once :
    (pensionCheckPosting pensionIncomeCheck).map (fun r => (r.usCents,r.caCents)) = some (27000,2700) ∧
    pensionPercentage .monthly ⟨{},70000⟩ 100 = some 2200 := by decide +kernel

theorem aggregate_small_rollover_threshold :
    (pensionCheckPosting (participantCheck 199)).map (·.usCents) = some 0 ∧
    (pensionCheckPosting (participantCheck 200)).map (·.usCents) = some 3980 := by decide +kernel

end TaxLaw.BusinessCreditsLaw
