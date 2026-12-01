import TaxLaw.ReviewProcedureCommon
import TaxLaw.PensionFundingCharges
import TaxLaw.BusinessPlanExcises
import TaxLaw.StockDividendsAndPlanDeduction

namespace TaxLaw.ReviewProcedure
open Lean BusinessCreditsLaw CorporateEarningsLaw
open California (Date)
open California.Statute (plusDays)

structure FundingRecord where
  shortage : PensionShortage
  -- The plan year in which adoption of the rehabilitation plan was required.
  startOfCertificationYear : Date
  adoption : Option Date
  planYearIndex : Nat
  improvementOrRehabilitationEndsInYear : Nat
  unmetAtEndOfPeriod : Bool
  certifiedNoProgressYears : List Nat
  prior4971g3FailureStillUnremedied : Bool
  benchmarkContributionStillNeeded : Nat
  -- One entry per contribution required during 2025, net of timely payment.
  requiredAndPaidTimely : List (Nat × Nat)
  deriving Repr, ToJson, FromJson

def rehabilitationDeadline (first : Date) :=
  plusDays 240 (plusDays 89 first)

def fundingFacts (x : FundingRecord) : Option PensionShortage := do
  let f := x.shortage.financials
  let p ← f.beginningYearOutlook
  let year := x.planYearIndex
  let c := EmployeePlan.evaluate p
  let critical := EmployeePlan.rehab c
  let missed := year == x.improvementOrRehabilitationEndsInYear && x.unmetAtEndOfPeriod
  let three := year ≥ 2 && [year,year-1,year-2].all (x.certifiedNoProgressYears.contains ·)
  let required := x.prior4971g3FailureStillUnremedied || (critical && (missed || three)) ||
    (c == .serious && missed)
  let first := x.startOfCertificationYear
  guard (first.valid && first.year ≤ 2025 && x.adoption.all Date.valid &&
    !(f.initialCritical && critical && three))
  let deadline := rehabilitationDeadline first
  let last := Date.mk 2025 12 31
  let through := min (Home.ordinal last) (Home.ordinal (x.adoption.getD last))
  let start := max (Home.ordinal deadline) (Home.ordinal ⟨2024,12,31⟩)
  let unpaid := (x.requiredAndPaidTimely.map fun p => p.1-p.2).sum
  return {x.shortage with certifiedThreeYearFailure := critical && three, financials := {f with
      sponsorDaysLate := if critical then through-start else 0
      requiredBenchmarkIfFailed := if required then some x.benchmarkContributionStillNeeded else none
      unpaidImprovementOrRehabContributions := unpaid}}

def fundingTerms (x : FundingRecord) : Findings :=
  match fundingFacts x with
  | none => [showIf true (.missing "Multiemployer status, valid dates and consistent progress certifications")]
  | some t =>
    let a := EmployeePlan.taxes t.financials
    let critical := a.multiStatus.any EmployeePlan.rehab
    [showIf true (.finding "Critical status under §432" critical),
     showIf critical (.date (rehabilitationDeadline x.startOfCertificationYear)),
     showIf true (.finding "Benchmark deficiency applies under §4971(g)(3)" t.financials.requiredBenchmarkIfFailed.isSome),
     showIf true (.units "employer tax for untimely required contributions in cents" a.lateContributionTaxCents),
     showIf critical (.units "late adoption tax for each plan sponsor in cents" a.sponsorLateTaxCents),
     showIf true (match chargeFunding t with
       | none => .missing "Reconcile plan status, deficiency, waivers and closing correction balance"
       | some v => .units "combined 2025 charges for one employer and one sponsor in cents" v)]

def initialShortage : FundingRecord :=
  ⟨criticalShortage,⟨2025,1,1⟩,some ⟨2025,11,26⟩,2025,2036,false,[],false,4000,[(30000,28000)]⟩
def fundingRule : ReviewEvidence.Rule := ReviewEvidence.rule fundingTerms initialShortage

theorem deadline_and_prior_progress_failures :
    let later := {initialShortage with
      shortage := {criticalShortage with financials := {criticalShortage.financials with initialCritical := false}}
      startOfCertificationYear := ⟨2021,1,1⟩
      adoption := some ⟨2021,4,1⟩
      certifiedNoProgressYears := [2023,2024,2025]}
    (fundingFacts initialShortage).bind chargeFunding = some 200000 ∧
    (fundingFacts {initialShortage with adoption := some ⟨2025,11,27⟩}).bind chargeFunding = some 310000 ∧
    (fundingFacts later).bind chargeFunding = some 220000 ∧
    (fundingFacts {later with certifiedNoProgressYears := [2022,2024,2025]}).bind chargeFunding = some 200000 :=
  by decide +kernel

inductive Family447 where
  | employer
  | siblingOfEmployerParentOrGrandparent
  | ancestorOrDescendantOfAny
  | spouseOfAny
  | estateOfAny
  | unrelated
  deriving Repr, DecidableEq, ToJson, FromJson

structure MixedContributions where
  form : RetirementForm
  exemptEmployerOrGovernmentPlan : Bool
  definedBenefitElection : Bool
  plans : DeductionYear
  matchingOfEmployeeContributions : Nat
  matchingOfElectiveDeferrals : Nat
  studentLoanMatchMeeting401m14 : Nat
  -- Nonbusiness SIMPLE/SEP paid amounts are outside the §404 calculation.
  nonbusinessPayments : List (Family447 × Nat)
  deriving Repr, ToJson, FromJson

/-- Amounts in the ordinary DB/DC pool. The §404 computation uses DC
    carryovers net of returns and excludes elective deferrals. -/
def exciseAfterMixed (x : MixedContributions) : Option (Nat × Nat × Nat) := do
  let y := x.plans
  let limits ← deductionsOnPlans y
  let db := min y.previouslyUndeductedAndCurrentPension (pensionPlanRoom y)
  let dc := limits.allowedBeforeMixed - db
  let matchPay := x.matchingOfEmployeeContributions + x.matchingOfElectiveDeferrals +
    x.studentLoanMatchMeeting401m14
  guard (matchPay ≤ y.dc.currentEmployerContributions+y.sep.currentEmployerContributions)
  let dcBlockedFirstDB := min (dc - sixPercentShelter y) limits.blockedByMixed
  let useElection := x.definedBenefitElection
  let matching := if useElection then 0 else min matchPay dcBlockedFirstDB
  let dbAllowedFirstDC := db - limits.blockedByMixed
  let full := (y.multi.map (·.fullFundingLimit)).getD y.previouslyUndeductedAndCurrentPension
  let dbExempt := if useElection then min full y.previouslyUndeductedAndCurrentPension - dbAllowedFirstDC else 0
  let nonbusinessTaxable := ((x.nonbusinessPayments.filter fun (k,_) => useElection || k != .unrelated).map Prod.snd).sum
  let balance := limits.carry + y.excess415InDC - matching - dbExempt + nonbusinessTaxable
  let applies := qualifiedSponsor {kind := x.form, payments := y.dc,
                                   exemptEmployerOrGovernmentPlan := x.exemptEmployerOrGovernmentPlan}
  let liable := if applies then balance else 0
  return (matching,dbExempt,10 * liable)

def mixedExciseTerms (x : MixedContributions) : Findings :=
  match exciseAfterMixed x with
  | none => [showIf true (.missing "Eligible matches no greater than current DC contributions and valid §404 deduction inputs")]
  | some (matching,db,tax) =>
    [showIf true (.units "matching exception for amounts blocked solely by §404(a)(7), dollars" matching),
     showIf true (.units "nondeductible DB dollars excluded under the alternative election" db),
     showIf (!x.definedBenefitElection && !x.nonbusinessPayments.isEmpty)
       (.reference "§4972(c)(6) refers to former §447(e)(1). Its family categories are used here."),
     showIf true (.cents tax)]

def singleContribution : MixedContributions :=
  let orig := priorFirst
  let dc := {orig.payments with priorEmployerOverage := orig.payments.priorEmployerOverage-orig.priorReturned}
  let plans := {mixedPension 5000 with
    pension := [],previouslyUndeductedAndCurrentPension := 0,
    dc := dc,commonDBAndDC := false,combinedMinimum := 0,deferrals := 0}
  ⟨orig.kind,orig.exemptEmployerOrGovernmentPlan,orig.definedBenefitElection,plans,0,0,0,[]⟩
def mixedExciseRule : ReviewEvidence.Rule := ReviewEvidence.rule mixedExciseTerms singleContribution

theorem exclusive_contribution_order :
    let x := {singleContribution with plans := mixedPension 7000, matchingOfElectiveDeferrals := 3000}
    exciseAfterMixed singleContribution = some (0,0,40000) ∧
    exciseAfterMixed x = some (1000,0,150000) ∧
    exciseAfterMixed {x with definedBenefitElection := true} =
      some (0,16000,0) := by decide +kernel

end TaxLaw.ReviewProcedure
