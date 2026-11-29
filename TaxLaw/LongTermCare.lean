import TaxLaw.InsuranceTests

namespace TaxLaw.Conform
open Lean SourceReading

inductive Daily where
  | eating | toileting | transferring | bathing | dressing | continence
  deriving DecidableEq, Repr, ToJson, FromJson

structure Chronic where
  licensedCertificationLast12Months : Bool
  substantialAssistanceNeeded : List Daily
  inabilityFromFunctionalLossDays : Nat
  equivalentDisability : Bool
  severeCognitionSubstantialSupervision : Bool

def ill (p : Chronic) :=
  p.licensedCertificationLast12Months &&
    ((p.substantialAssistanceNeeded.eraseDups.length ≥ 2 && p.inabilityFromFunctionalLossDays ≥ 90) ||
      p.equivalentDisability || p.severeCognitionSubstantialSupervision)

def service (p : Chronic) (coveredCareNecessary prescribedByLicensedProvider : Bool) :=
  ill p && coveredCareNecessary && prescribedByLicensedProvider

structure CareCoverage where
  onlyQualified : Bool
  paysPrimaryMedicareExpenseOtherThanPeriodicBenefit : Bool
  guaranteedRenewable : Bool
  prohibitedCashOrBorrowing : Bool
  dividendsAndRefundsRestrictedExceptPermittedCappedRefunds : Bool
  consumerStandardsDisclosureAndNonforfeiture : Bool
  evaluated : List Daily

def approved (c : CareCoverage) :=
  c.onlyQualified && !c.paysPrimaryMedicareExpenseOtherThanPeriodicBenefit && c.guaranteedRenewable &&
    !c.prohibitedCashOrBorrowing && c.dividendsAndRefundsRestrictedExceptPermittedCappedRefunds &&
    c.consumerStandardsDisclosureAndNonforfeiture && c.evaluated.eraseDups.length ≥ 5

def onSurrenderOrCancellation (refund excludedOrDeductible : Nat) := min refund excludedOrDeductible

inductive Rider where | life | eligibleAnnuity | excludedAnnuity | none
  deriving DecidableEq
def separateRider (PPA844Effective : Bool) (k : Rider) :=
  k == .life || (PPA844Effective && k == .eligibleAnnuity)

/-- All payees for one insured, for one correctly partitioned
    LTC period. Terminal §101(g) payments are recorded separately. -/
structure CarePeriod where
  days : Nat
  incurredCosts : Nat
  reimbursed : Nat
  periodicIncludingChronic101gToInsured : Nat
  periodicIncludingChronic101gToOthers : Nat
  terminal101g : Nat
  eligibilityAndAggregationVerified : Bool
  deriving Repr, ToJson, FromJson

structure LimitedCare where
  perDiem : Nat
  limitAfterReimbursement : Nat
  exemptInsured : Nat
  exemptOthers : Nat
  outsideLimit : Nat
  taxableInsured : Nat
  taxableOthers : Nat
  deriving DecidableEq, Repr, ToJson

def validCare (p : CarePeriod) := p.eligibilityAndAggregationVerified && p.days > 0 && p.days ≤ 365

def limitCare (dailyLimit : Nat) (p : CarePeriod) : LimitedCare :=
  let flat := dailyLimit*p.days
  let limit := max flat p.incurredCosts - p.reimbursed
  let own := p.periodicIncludingChronic101gToInsured
  let other := p.periodicIncludingChronic101gToOthers
  let first := min own limit
  let second := min other (limit-first)
  ⟨flat,limit,first,second,p.terminal101g,own-first,other-second⟩

def longTerm : Article "US:7702B" := ⟨direct validCare (limitCare 420)⟩

inductive Insurance where
  | ordinaryOrEndowment (p : Policy)
  | longTerm (q : CareCoverage) (r : Rider)

def stateCoverage : Insurance → Option (Bool × Bool)
  | .ordinaryOrEndowment p => if viable p then some (life p,mec p) else none
  | .longTerm q r => some (approved q,separateRider false r)

def personalCoverage : Article "CA:17020.6" :=
  ⟨direct (fun i => (stateCoverage i).isSome) stateCoverage⟩
def companyCoverage : Article "CA:23045" := ⟨personalCoverage.rule⟩

theorem priority_insured (k : Nat) (p : CarePeriod) :
    let r := limitCare k p
    r.exemptInsured+r.exemptOthers ≤ r.limitAfterReimbursement ∧
    r.taxableInsured+r.taxableOthers = p.periodicIncludingChronic101gToInsured+
      p.periodicIncludingChronic101gToOthers-r.limitAfterReimbursement ∧
    (r.taxableInsured > 0 → r.exemptOthers = 0) := by simp only [limitCare]; omega

theorem annuity_differs :
    separateRider true .eligibleAnnuity = true ∧ separateRider false .eligibleAnnuity = false ∧
    (∀ applies, separateRider applies .life = true) := by simp [separateRider]

def careResult (p : CarePeriod) : Except String LimitedCare :=
  if validCare p then .ok (limitCare 420 p)
  else .error "Determine policy status, illness, qualifying costs, benefit period and all payees"

def careYear (other : Nat) : CarePeriod :=
  ⟨365,54750,27375,24000,other,0,true⟩

theorem form8853_first :
    limitCare 420 (careYear 0) = ⟨153300,125925,24000,0,0,0,0⟩ := by decide +kernel

end TaxLaw.Conform
