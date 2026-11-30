import TaxLaw.CompanyBusinessTests
import TaxLaw.AccountingForForeignPlans

namespace TaxLaw.CorporateEarningsLaw
open Lean (FromJson ToJson)
open RetirementLaw

structure OverseasPensionLedger where
  current : QualifiedOverseas
  priorUnitedStatesBeforeForeignLimit : Nat
  reserveElection : Bool
  previouslyReserve : Bool
  timelyTrustPaymentsAfterServiceReview : Nat
  retirementAnnuities : Nat
  participantsOrBeneficiaries : Nat
  otherwiseAllowedSupplement : Nat
  onAccountOfClosedYear : Bool
  paidByExtendedDueDate : Bool
  benefitsFixedOrDeterminable : Bool
  section404SinglePlanLimit : Nat
  afterMultiplePlanLimit : Nat
  certifiedUnitCreditAdditionAfterAmortizationAndServiceReview : Nat
  vestedAndOtherRegulatoryReserveRequirements : Bool
  decreaseOtherThanBenefits : Nat
  longBondAverageAndInterestChoices : Nat × Option Nat × Nat
  restrictedHighPayOrTaxableUSWork : Nat
  eligible404a5WithinRestricted : Nat
  foreignDeductionRevised : Bool
  deriving Repr, FromJson, ToJson

def currentQualifiedContributions (x : OverseasPensionLedger) :=
  x.timelyTrustPaymentsAfterServiceReview+x.retirementAnnuities+x.participantsOrBeneficiaries+
    if x.onAccountOfClosedYear && x.paidByExtendedDueDate then x.otherwiseAllowedSupplement else 0

def domesticForeignPlanLimit (x : OverseasPensionLedger) :=
  if x.reserveElection then x.certifiedUnitCreditAdditionAfterAmortizationAndServiceReview
  else min (currentQualifiedContributions x) (min x.section404SinglePlanLimit x.afterMultiplePlanLimit)

def crossYearPlanClaim (x : OverseasPensionLedger) : Option (Nat × Nat × Nat) := do
  let allowed := domesticForeignPlanLimit x
  guard (!x.reserveElection || (x.vestedAndOtherRegulatoryReserveRequirements &&
    (reserveRate x.longBondAverageAndInterestChoices).isSome))
  guard (x.eligible404a5WithinRestricted ≤ x.restrictedHighPayOrTaxableUSWork &&
    x.current.account.usCumulative == x.priorUnitedStatesBeforeForeignLimit+allowed)
  let (n,ep) ← overseasDeduction x.current
  return (n,ep,if x.reserveElection then 0 else currentQualifiedContributions x-allowed)

def deferredForeignExpenseRows (x : OverseasPensionLedger) : List Finding :=
  let z := x.current
  let c := z.account
  let ok := z.writtenPlanDeferringEmployeeCompensation && EmployeePlan.eligibleForeignPlan c
  let r := crossYearPlanClaim x
  let funded := ok && !x.reserveElection
  let paid := currentQualifiedContributions x
  let reserve := ok && x.reserveElection
  let details := instructionIf reserve
  let mode := z.furnishedOnTime
  let rate := reserveRate x.longBondAverageAndInterestChoices
  let later := funded && x.otherwiseAllowedSupplement > 0
  let excess := funded && r.isSome && paid > domesticForeignPlanLimit x
  let claim := optionalAmount (r.map Prod.fst)
  [instructionIf ok "Exclusive foreign plan deduction regime.",
   instructionIf ok "Bar independent chapter deduction.",
   claim ++ reviewIf r.isNone "Verify §404 limits, contributions, disallowed services, unit-credit reserve, prior cumulative balances and statements.",
   instructionIf funded "Paid contributions govern.",
   amountIf funded paid,
   amountIf (later && x.onAccountOfClosedYear && x.paidByExtendedDueDate) x.otherwiseAllowedSupplement,
   instructionIf (later && x.onAccountOfClosedYear) "On account of closed year.",
   instructionIf (later && x.paidByExtendedDueDate) "Paid by extended filing deadline.",
   amountIf funded (domesticForeignPlanLimit x),
   instructionIf funded "Select benefit-specific §404 analog.",
   amountIf (funded && x.benefitsFixedOrDeterminable) x.section404SinglePlanLimit ++ instructionIf (funded && x.benefitsFixedOrDeterminable) "§404(a)(1)(A)(ii),(iii) without final sentence.",
   amountIf (funded && !x.benefitsFixedOrDeterminable) x.section404SinglePlanLimit ++ instructionIf (funded && !x.benefitsFixedOrDeterminable) "§404(a)(3) analog.",
   amountIf funded x.afterMultiplePlanLimit,
   instructionIf excess "Carry contributions over.",
   amountIf excess paid,
   amountIf excess (domesticForeignPlanLimit x),
   optionalAmount (r.map (·.2.2)),
   instructionIf funded "Contributions only through authorized payees.",
   amountIf funded x.timelyTrustPaymentsAfterServiceReview,
   amountIf funded x.retirementAnnuities,
   amountIf funded x.participantsOrBeneficiaries,
   details "Apply reserve method.",
   amountIf reserve (domesticForeignPlanLimit x) ++ details "Modified unit credit unless regulations provide otherwise. Charge all benefits to reserve.",
   amountIf (reserve || x.previouslyReserve) x.decreaseOtherThanBenefits ++ instructionIf (reserve || x.previouslyReserve) "Include nonpayment reserve decreases in gross income.",
   details "Verify each reserve item.",
   instructionIf (reserve && x.vestedAndOtherRegulatoryReserveRequirements) "No substantial forfeiture risk.",
   instructionIf (reserve && x.vestedAndOtherRegulatoryReserveRequirements) "Additional regulatory conditions met.",
   countIf reserve 10,
   details "Amortize adoption and amendment changes.",
   details "Amortize experience gains and losses.",
   details "Amortize altered actuarial assumptions.",
   details "Amortize interest changes.",
   details "Include regulatory factors in amortization.",
   claim,
   amountIf ok (min c.usCumulative c.foreignCumulative),
   amountIf ok c.usCumulative,
   amountIf ok c.foreignCumulative,
   amountIf ok c.deductedPrior,
   instructionIf ok "Aggregate covered years only.",
   amountIf ok (x.priorUnitedStatesBeforeForeignLimit+domesticForeignPlanLimit x),
   amountIf ok c.foreignCumulative,
   optionalAmount (r.map (·.2.1)) ++ instructionIf z.applyForeignCorporateEarningsCap "Apply current foreign deduction limit to foreign E&P and accumulated profits.",
   instructionIf ok "Qualified written compensation deferral.",
   instructionIf c.exclusive "Only employer's employees or beneficiaries.",
   ratioIf (c.totalThisYear > 0) c.servicesNRAExempt c.totalThisYear,
   instructionIf ok "Test nonresident-alien service.",
   amountIf ok c.servicesNRAExempt,
   instructionIf c.elected "Timely prescribed employer election.",
   instructionIf ok "Funding categories are exclusive.",
   instructionIf funded "Funded plan.",
   details "Reserve election requires consent to revoke.",
   amountIf ok (x.restrictedHighPayOrTaxableUSWork-x.eligible404a5WithinRestricted),
   instructionIf ok "Exclude highly compensated citizen or resident services subject to §404(a)(5).",
   instructionIf ok "Exclude taxable United States services subject to same exception.",
   instructionIf (mode == .none) "Disallow deduction without timely substantiation.",
   instructionIf (mode == .foreignAuthority) "Foreign authority statement.",
   instructionIf (mode == .separatelyIdentifiableForeignReturn) "Return identifies deduction separately.",
   instructionIf (mode == .prescribedEquivalent) "Regulatory evidence.",
   instructionIf x.foreignDeductionRevised "Notify Secretary timely. Redetermine affected years under §905(c) analog.",
   instructionIf ok "Use §431(c)(3),(6) except reserve interest rule.",
   ratioIf (reserve && rate.isSome) (rate.getD 0) 10000,
   details "Keep previous rate until outside range. Reselect then.",
   details "Permitted band within 20% of preceding 15-year local long corporate bond mean.",
   instructionIf ok "A method change beyond actuarial assumptions invokes §446(e).",
   countIf ok 15 ++ instructionIf ok "Election year and next fourteen years for §481(a)(2) adjustments to income and profits.",
   instructionIf ok "Regulations coordinate plans also under §404."]

def expatriatePension : OverseasPensionLedger :=
  ⟨earnedAbroad,68000,false,false,12000,0,0,500,true,true,true,11000,10000,
    0,true,0,(500,none,510),0,0,false⟩

theorem foreign_limit_preserves_distinct_carry :
    crossYearPlanClaim expatriatePension = some (14000,10000,2500) ∧
    crossYearPlanClaim {expatriatePension with paidByExtendedDueDate := false} = some (14000,10000,2000) := by decide +kernel
end TaxLaw.CorporateEarningsLaw
