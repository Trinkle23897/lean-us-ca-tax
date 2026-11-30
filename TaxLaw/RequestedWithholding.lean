import TaxLaw.GamingPayments
import TaxLaw.DeathReporting

namespace TaxLaw.BusinessCreditsLaw
open Lean
open California (Date)

inductive BenefitType where
  | involuntarySeparationCompensation | annuity | thirdPartySickPay
  deriving Repr, DecidableEq, ToJson, FromJson

inductive BenefitRate where
  | fullDollars (n : Nat)
  | acceptedSickPercent (basisPoints : Nat)
  | terminate
  deriving Repr, DecidableEq, ToJson, FromJson

/-- For an annuity change, independently determine the status date
    under Reg. 31.3402(o)-2(c),(d) or enter the earlier payor election. -/
structure WrittenBenefitRequest where
  prior : BenefitRate := .terminate
  requested : BenefitRate := .terminate
  signedWithSSN : Bool := false
  furnished : Date := ⟨2025,1,1⟩
  payorEarlyDate : Option Date := none
  annuityStatusDate : Option Date := none
  deriving Repr, ToJson, FromJson

structure OtherWageBenefit where
  kind : BenefitType := .thirdPartySickPay
  coveredAmountAndPlanVerified : Bool := false
  designated3405 : Bool := false
  paid : Date := ⟨2025,1,1⟩
  paymentCents : Nat := 0
  fullCents : Nat := 0
  period : PayPeriod := .weekly
  workdaysForLongPeriod : Nat := 0
  request : Option WrittenBenefitRequest := none
  agreementTaxWithSSNAndInformation : Option Nat := none
  w4 : WageW4 := {}
  deriving Repr, ToJson, FromJson

def benefitEffective (sick : Bool) (r : WrittenBenefitRequest) : Option Date := do
  guard (r.signedWithSSN && r.furnished.valid)
  let ordinary := if sick then some (California.Statute.plusDays 8 r.furnished)
    else if r.prior == .terminate then some (Succession.later r.furnished 3)
    else r.annuityStatusDate
  if !sick && r.prior != .terminate then
    guard (ordinary.all (fun d => d.valid && d.stamp ≥ (California.Statute.plusDays 30 r.furnished).stamp))
  let day ← r.payorEarlyDate <|> ordinary
  guard (day.valid && day.stamp ≥ r.furnished.stamp && ordinary.all (fun d => day.stamp ≤ d.stamp))
  return day

def sickFloor (p : PayPeriod) (otherWorkdays : Nat) : Option Nat :=
  match p with
  | .daily => some 4
  | .weekly => some 20
  | .biweekly => some 40
  | .semiMonthly => some 44
  | .monthly => some 88
  | _ => if otherWorkdays == 0 then none else some (4*otherWorkdays)

def appliedBenefitRate (q : OtherWageBenefit) : Option BenefitRate := do
  let some r := q.request | return .terminate
  let d ← benefitEffective (q.kind == .thirdPartySickPay) r
  return if q.paid.stamp ≥ d.stamp then r.requested else r.prior

def requestedTax (q : OtherWageBenefit) : Option Nat := do
  guard (q.coveredAmountAndPlanVerified && !q.designated3405 && q.paid.valid && q.paid.year == 2025)
  if q.kind == .involuntarySeparationCompensation then
    periodUS q.period q.w4 .ordinary q.paymentCents
  else
    let sick := q.kind == .thirdPartySickPay
    if sick then
      if let some due := q.agreementTaxWithSSNAndInformation then
        guard (due ≤ q.paymentCents)
        return if q.w4.noTaxLastAndThisYear then 0 else due
    let rate ← appliedBenefitRate q
    let n ← match rate with
      | .terminate => pure 0
      | .fullDollars full => do
        guard (q.fullCents > 0)
        if sick then
          let floor ← sickFloor q.period q.workdaysForLongPeriod
          guard (full ≥ floor)
        else guard (full*annualPeriods q.period ≥ 60)
        pure (nearestPay (q.paymentCents*100*full) q.fullCents)
      | .acceptedSickPercent p => do
        guard (sick && p ≥ 1000 && p ≤ 10000)
        pure (payrollPercent q.paymentCents p)
    if n == 0 || n+1000 ≤ q.paymentCents then return n
    -- Reg. 31.3402(o)-3(c) bars all withholding below the net floor.
    if sick then return 0 else none

def benefitWageRows (input : Option OtherWageBenefit) : CreditRows :=
  let q := input.getD {}
  let included := input.isSome && !q.designated3405
  let pay := requestedTax q
  let ready := included && pay.isSome
  let annuity := included && q.kind == .annuity
  let sick := included && q.kind == .thirdPartySickPay
  let sub := included && q.kind == .involuntarySeparationCompensation
  let cba := sick && q.agreementTaxWithSSNAndInformation.isSome
  let amount := pay.getD 0
  let r := q.request.getD {}
  let day := benefitEffective sick r
  let effective := day.isSome
  let elect := (sick || annuity) && !cba && (appliedBenefitRate q).any (· != .terminate)
  [[requireReview (included && !ready) "Verify covered amount, plan, payment dates and request or agreement"],
   [payInCents (sub && ready) amount],
   [payInCents (annuity && elect && ready) amount],
   [payInCents (sick && (elect || cba) && ready) amount],
   [note (ready && (elect || cba || sub)) "Treat payment as wages for a payroll period"],
   [payInCents (sub && ready) q.paymentCents,note sub "Includible employer-plan payment due to involuntary separation after reduction, discontinuance or similar conditions"],
   [note annuity "Pension or annuity amount"],
   [note sick "Sick pay otherwise outside wages"],
   [note (sick && q.coveredAmountAndPlanVerified) "Employer participates in plan"],
   [note (sick && q.coveredAmountAndPlanVerified) "Temporary absence for sickness or personal injury"],
   [payInCents (elect && ready) amount, note elect "Prorate a full payment and enforce the applicable minimum"],
   [note (q.request.isSome && included) "Change or continue requested withholding"],
   [note r.signedWithSSN "Signed writing with payee SSN"],
   [payInCents elect q.fullCents],
   [CodeConstructionLaw.clause effective False (.date (day.getD r.furnished))],
   [countWhen (effective && sick) 8],
   [note (effective && annuity) "Apply annuity effective-date rule"],
   [note (effective && r.payorEarlyDate.isSome) "Payor elects earlier effect",
    note (effective && r.requested == .terminate) "Written revocation effective on computed date"],
   [note cba "Collective bargaining agreement elects paragraph (5)"],
   [note cba "No payee request necessary"],
   [payInCents (cba && ready) amount,note (cba && q.w4.noTaxLastAndThisYear) "Exemption controls agreement"],
   [note cba "SSN, coverage and withholding data furnished"],
   [note q.designated3405 "Determine designated distribution under §3405"]]

def weeklySick (day cents : Nat) : OtherWageBenefit :=
  {paid := ⟨2025,3,day⟩,paymentCents := cents,fullCents := 10000,coveredAmountAndPlanVerified := true,
   request := some {requested := .fullDollars 25,signedWithSSN := true,furnished := ⟨2025,3,1⟩}}

theorem sick_partial_and_net_floor :
    requestedTax (weeklySick 8 8000) = some 0 ∧ requestedTax (weeklySick 9 8000) = some 2000 ∧
    requestedTax (weeklySick 9 4000) = some 1000 ∧ requestedTax (weeklySick 9 1332) = some 0 ∧
    requestedTax {weeklySick 8 4000 with agreementTaxWithSSNAndInformation := some 880} = some 880 :=
  by decide +kernel

inductive VoluntarySource where
  | socialSecurityOrTierOne | cropInsurance | commodityLoan | designatedFederal
  | unemployment | agreedEmployeeServices | otherApprovedAgreement
  deriving Repr, DecidableEq, ToJson, FromJson

structure VoluntaryIncome where
  source : VoluntarySource := .unemployment
  paymentCents : Nat := 0
  signedRequestOrAgreementInEffect : Bool := false
  percent : Nat := 10
  agreementCents : Nat := 0
  deriving Repr, ToJson, FromJson

def voluntaryTax (v : VoluntaryIncome) : Option Nat := do
  if !v.signedRequestOrAgreementInEffect then return 0
  match v.source with
  | .agreedEmployeeServices | .otherApprovedAgreement =>
      guard (v.agreementCents ≤ v.paymentCents)
      return v.agreementCents
  | .unemployment =>
      guard (v.percent == 10)
      return payrollPercent v.paymentCents 1000
  | _ =>
      guard ([7,10,12,22].contains v.percent)
      return payrollPercent v.paymentCents (100*v.percent)

def voluntaryRows (input : Option VoluntaryIncome) : CreditRows :=
  let v := input.getD {}
  let tax := voluntaryTax v
  let ok := v.signedRequestOrAgreementInEffect && tax.isSome
  let test := fun t => ok && v.source == t
  let agree := test .otherApprovedAgreement || test .agreedEmployeeServices
  let fed := ok && !agree && !test .unemployment
  let amount := tax.getD 0
  [[payInCents fed amount,requireReview tax.isNone "Verify election percentage or agreement terms"],
   [rateWhen fed (100*v.percent)],
   [note fed "Treat designated federal payment as wages"],
   [payInCents (test .socialSecurityOrTierOne) v.paymentCents],
   [payInCents (test .cropInsurance) v.paymentCents],
   [payInCents (test .commodityLoan) v.paymentCents],
   [note (test .designatedFederal) "Designated payment includes eligible Alaska Native distributions"],
   [note (ok && !agree) "Apply request timing, change and termination rules"],
   [rateWhen (test .unemployment) 1000,payInCents (test .unemployment) amount],
   [note agree "Withhold by authorized agreement"],
   [note (test .agreedEmployeeServices) "Services otherwise outside wages"],
   [note (test .otherApprovedAgreement) "Other permitted payment"],
   [payInCents agree amount,note agree "Agreement treats remuneration as wages for chapter 24"]]

theorem permitted_voluntary_benefit_rates :
    voluntaryTax ⟨.socialSecurityOrTierOne,180000,true,22,0⟩ = some 39600 ∧
    voluntaryTax ⟨.unemployment,180000,true,22,0⟩ = none ∧
    voluntaryTax ⟨.unemployment,180000,true,10,0⟩ = some 18000 :=
  by decide +kernel

end TaxLaw.BusinessCreditsLaw
