import TaxLaw.TopHeavyMinimumBenefits
import TaxLaw.SpousalAnnuityChoice

namespace TaxLaw.CorporateEarningsLaw
open Lean (FromJson ToJson)
open EmployeePlan RetirementLaw California

structure SurvivorNotices where
  writtenExplanation : Date
  electionRightsAndTermsExplained : Bool
  retroactiveStartPermitted : Bool
  electShortNoticeWithConsent : Bool
  actualPaymentStart : Date
  offersWaiverOptionalFormAndRevocation : Bool
  fullySubsidizedAndIrrevocable : Bool
  planYearBeginsAt35 : Date
  latestPreretirementNoticePeriodVerified : Bool
  separation : Option Date
  priorAccrualsOnly : Bool
  deriving Repr, ToJson, FromJson

structure BeneficiaryOfWorker where
  form : Survivor
  notices : SurvivorNotices
  preretirement : Bool
  durationRequired : Bool
  marriage : Date
  marriedContinuouslyForTest : Bool
  death : Option Date
  firstRetirementOpportunity : Date
  benefitNonforfeitable : Bool
  definedContribution : Bool
  vestedAssetsAfterLoan : Nat
  actuarialSpouseValueOrAnnuity : Nat
  hypotheticalDBAnnuity : Nat
  costAndValueBasisIncludingLiensEstablished : Bool
  payableByEarliestRetirementMonth : Bool
  loanSecured : Option Date
  loanConsentDate : Option Date
  loanConsentTermsMet : Bool
  loanDefaultRequiresDistribution : Bool
  statutoryPresentValue : Nat
  proposedImmediatePayment : Nat
  cashDate : Date
  bothOrSurvivorSignedAndConsentsEffective : Bool
  deriving Repr, ToJson, FromJson

def survivorDatesVerified (q : BeneficiaryOfWorker) :=
  [q.form.electedDate,q.form.annuityStarts,q.notices.writtenExplanation,q.notices.actualPaymentStart,
    q.notices.planYearBeginsAt35,q.firstRetirementOpportunity,q.marriage,q.cashDate].all Date.valid &&
    q.death.all Date.valid && q.notices.separation.all Date.valid

def spousalYearTest (q : BeneficiaryOfWorker) :=
  let ann := q.form.annuityStarts.stamp
  let d := q.death.map (·.stamp)
  let event := min ann (d.getD ann)
  let first := (ISO.afterMonths q.marriage 12).stamp
  q.marriedContinuouslyForTest && q.marriage.stamp ≤ event &&
    (!q.durationRequired || first ≤ event || (q.marriage.stamp ≤ ann && d.any (first ≤ ·)))

def startForQPSA (q : SurvivorNotices) :=
  let y := q.planYearBeginsAt35
  if q.priorAccrualsOnly then (q.separation.filter (fun d => d.stamp < y.stamp)).getD y else y

def survivorFormAdequate (q : BeneficiaryOfWorker) :=
  q.costAndValueBasisIncludingLiensEstablished && q.benefitNonforfeitable &&
    if !q.preretirement then EmployeePlan.survivorForm q.form
    else if q.definedContribution then 2*q.actuarialSpouseValueOrAnnuity ≥ q.vestedAssetsAfterLoan
    else q.payableByEarliestRetirementMonth && q.actuarialSpouseValueOrAnnuity ≥ q.hypotheticalDBAnnuity

def adjustedElectionEnd (q : BeneficiaryOfWorker) :=
  let a := q.notices
  let timing := delayedTerms ⟨Home.ordinal q.form.annuityStarts,Home.ordinal a.writtenExplanation,
    Home.ordinal a.actualPaymentStart,a.retroactiveStartPermitted,a.electShortNoticeWithConsent,EmployeePlan.consent q.form⟩
  timing

def waiverOfSurvivor (q : BeneficiaryOfWorker) : Bool :=
  let a := q.notices
  let f := q.form
  let day := Home.ordinal f.electedDate
  let starts := Home.ordinal f.annuityStarts
  let written := Home.ordinal a.writtenExplanation
  let distribution := Home.ordinal a.actualPaymentStart
  let correctPeriod :=
    if q.preretirement then a.latestPreretirementNoticePeriodVerified &&
      (startForQPSA a).stamp ≤ f.electedDate.stamp && q.death.all (fun d => f.electedDate.stamp ≤ d.stamp)
    else (adjustedElectionEnd q).any (fun (endDay,shorter) =>
      starts ≤ day+179 && day ≤ endDay && day ≤ distribution && starts ≤ distribution &&
      (shorter || (if starts < written then written+30 ≤ distribution else written+30 ≤ starts)))
  survivorDatesVerified q && survivorFormAdequate q && !a.fullySubsidizedAndIrrevocable &&
    a.offersWaiverOptionalFormAndRevocation && a.electionRightsAndTermsExplained &&
    f.requiredExplanationAndElectionUnrevoked && EmployeePlan.consent f && written ≤ day && correctPeriod

def validLoanConsent (q : BeneficiaryOfWorker) :=
  q.loanSecured.any (fun d => d.valid && q.loanConsentTermsMet &&
    q.loanConsentDate.any (fun a => a.valid && a.stamp ≤ d.stamp && Home.ordinal d ≤ Home.ordinal a+89))

def immediateSurvivorPayment (q : BeneficiaryOfWorker) : Option Nat := do
  guard (survivorDatesVerified q && spousalYearTest q && survivorFormAdequate q)
  let n := q.proposedImmediatePayment
  guard (n ≥ q.statutoryPresentValue)
  guard ((n ≤ 7000 && q.cashDate.stamp ≤ q.form.annuityStarts.stamp) ||
    q.bothOrSurvivorSignedAndConsentsEffective)
  return n
end TaxLaw.CorporateEarningsLaw
