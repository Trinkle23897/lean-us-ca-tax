import TaxLaw.EmployeeElectionsAndAppreciation
import TaxLaw.ProfitSharing

namespace TaxLaw.CorporateEarningsLaw
open Lean (FromJson ToJson)
inductive ShelteredSponsor
  | charity | school | minister | other
  deriving Repr, ToJson, FromJson, BEq

structure AnnuityEmployer where
  qualifies404a2 : Bool := false
  sponsor : ShelteredSponsor
  age : Nat
  serviceMonths : Nat
  vestedAndCompliant : Bool
  church : Bool := false
  universalDeferrals : Bool := false
  ordinaryContributionTests : Bool := false
  stateLocalWithinPayLimit : Bool := false
  eligibleSafeHarborAndNotice : Bool := false
  electiveOnly : Bool := false
  uniformDefaultBP : Nat := 0
  electedPayments : Nat := 0
  ordinaryPay : Nat
  payElective : Nat := 0
  pay125Transit457 : Nat := 0
  premiumsAndAdditions : Nat
  other415cAdditions : Nat := 0
  special415Limit : Option Nat := none
  taxablePayment72 : Nat := 0
  transfer : EmployeeRollover
  safetyCoverage : PremiumsAfterSafetyService := {}
  qualifiedCustodial : Bool := false
  ageSeveranceDeathOrDisability : Bool := false
  qualifiedReservist : Bool := false
  certifiedHardship : Option Nat := none
  salaryPrincipal : Nat := 0
  qualifiedNonelective : Nat := 0
  qualifiedMatching : Nat := 0
  relatedEarnings : Nat := 0
  daysToRemoveLifetime : Option Nat := none
  properLifetimeForm : Bool := false
  eligibleCare401 : Bool := false
  directGovernmentServicePurchaseOrRepayment : Nat := 0
  deriving Repr, ToJson, FromJson

def starterPlanLimit (age : Nat) := if age ≥ 50 then 7000 else 6000

def automatic403 (p : AnnuityEmployer) :=
  p.electiveOnly && p.eligibleSafeHarborAndNotice && 300 ≤ p.uniformDefaultBP &&
    p.uniformDefaultBP ≤ 1500 && p.electedPayments ≤ starterPlanLimit p.age
def passesDiscrimination403 (p : AnnuityEmployer) :=
  p.church || automatic403 p ||
    (p.universalDeferrals && (p.ordinaryContributionTests || p.stateLocalWithinPayLimit))
def qualifiesSheltered (p : AnnuityEmployer) :=
  !p.qualifies404a2 && p.sponsor != .other && p.vestedAndCompliant && passesDiscrimination403 p
def recentYearPay403 (p : AnnuityEmployer) := p.ordinaryPay+p.payElective+p.pay125Transit457

def shelteredContribution (p : AnnuityEmployer) :=
  let ceiling := p.special415Limit.getD (EmployeePlan.annualCeiling (recentYearPay403 p))
  if qualifiesSheltered p then min p.premiumsAndAdditions (ceiling-p.other415cAdditions) else 0

def hardshipMaximum403 (p : AnnuityEmployer) :=
  min (p.certifiedHardship.getD 0) (p.salaryPrincipal+p.qualifiedNonelective+p.qualifiedMatching+p.relatedEarnings)

def employerAnnuityRows (p : AnnuityEmployer) : List Finding :=
  let rule := instructionIf true
  let ordinary := p.qualifies404a2
  let sheltered := qualifiesSheltered p
  let automatic := automatic403 p
  let r := p.transfer
  let transferred := (transferFromEmployer r).getD 0
  let rolls := transferred > 0
  let deferredTaxable := taxDeferredOnTransfer r
  let gross := p.taxablePayment72-deferredTaxable
  let relief := min gross (officerHealthExclusion p.safetyCoverage)
  let included := gross-relief
  let hardship := hardshipMaximum403 p > 0
  let lifetime := p.properLifetimeForm && p.daysToRemoveLifetime.any (· ≤ 90)
  let ltc := p.eligibleCare401 && r.move.received.stamp > 20251229
  let payout := p.ageSeveranceDeathOrDisability || p.qualifiedReservist || hardship || lifetime || ltc
  [amountIf ordinary included ++ instructionIf ordinary "Apply section 72 on actual distribution whether or not the employer deducted contributions.",
   amountIf ordinary relief,
   instructionIf ordinary "Include self-employed workers and their employers under 401(c).",
   instructionIf (ordinary && rolls) "Apply qualified annuity rollover treatment.",
   amountIf ordinary (candidateForTransfer r),
   amountIf ordinary transferred,
   instructionIf (ordinary && r.samePropertyOrQualifyingProceeds) "Retain distributed property or transfer qualifying sale proceeds.",
   amountIf ordinary deferredTaxable,
   instructionIf ordinary "Apply 402(c) timing, valuation, eligible distribution and beneficiary rules and 402(f) notices.",
   amountIf (ordinary && r.move.direct) deferredTaxable,
   instructionIf ordinary "Preserve status despite qualified long-term care distributions.",
   instructionIf sheltered "Exclude eligible tax-sheltered annuity contributions.",
   instructionIf sheltered "Check the purchaser and worker class.",
   instructionIf (p.sponsor == .charity) "Use an exempt section 501(c)(3) employer.",
   instructionIf (p.sponsor == .school) "Use a governmental employer for workers at section 170(b)(1)(A)(ii) schools.",
   instructionIf (p.sponsor == .minister) "Include designated ministers buying personally or through an employer.",
   instructionIf (!ordinary) "Exclude contracts already under 403(a).",
   instructionIf p.vestedAndCompliant "Vest except for nonpayment of future premiums.",
   instructionIf (passesDiscrimination403 p) "Check nondiscrimination unless purchased by a church.",
   instructionIf p.vestedAndCompliant "Satisfy 401(a)(30) for salary reductions.",
   amountIf sheltered (shelteredContribution p) ++ amountIf sheltered included ++ instructionIf sheltered "Apply annual addition limits excluding incoming rollovers. Tax actual distributions under 72.",
   amountIf sheltered relief,
   amountIf true (recentYearPay403 p) ++ instructionIf true "Use most recent full service-equivalent year ending by year end within five years. Ignore section 911 and employer annuity payments.",
   amountIf true p.payElective,
   amountIf true p.pay125Transit457,
   ratioIf true (max 12 p.serviceMonths) 12,
   rule "Count full-time full years.",
   rule "Prorate fractional and part-time periods under regulations.",
   rule "Count at least one year.",
   rule "Aggregate employer annuity contracts.",
   instructionIf false "Repealed.",
   instructionIf p.qualifiedCustodial "Treat section 401(f)(2) custody of domestic RIC shares or qualifying group trust as an annuity.",
   instructionIf (p.qualifiedCustodial && !payout) "Restrict distributions except qualified reservist and authorized events.",
   rule "Allow death payments.",
   rule "Allow payments after reaching 59½.",
   rule "Allow severance payments.",
   rule "Allow proved disability.",
   amountIf hardship (hardshipMaximum403 p),
   instructionIf lifetime "Permit distribution starting ninety days before removal of a lifetime-income investment.",
   instructionIf ltc "Permit section 401(a)(39) long-term care payments.",
   rule "Require specified distribution or plan distribution annuity contract form for lifetime assets.",
   rule "Treat custodial accounts as section 401(a) organizations for subchapter F and subtitle F receipts and investment income.",
   rule "Use domestic section 851 RICs.",
   rule "Permit written hardship certification.",
   rule "Require deemed immediate and heavy financial need.",
   rule "Limit to the amount necessary.",
   rule "Require absence of reasonable alternatives subject to contrary-knowledge and misrepresentation rules.",
   instructionIf (sheltered && rolls) "Apply section 403(b) rollover relief.",
   amountIf sheltered (candidateForTransfer r),
   amountIf sheltered transferred,
   instructionIf (sheltered && r.samePropertyOrQualifyingProceeds) "Transfer qualifying property or proceeds.",
   amountIf sheltered deferredTaxable,
   rule "Apply 402(c) transfer and beneficiary rules and 402(f) notices.",
   rule "Recognize qualifying church retirement income accounts.",
   rule "Treat the account as an annuity.",
   rule "Treat employer payments as annuity contributions.",
   rule "Include church and affiliate defined contribution programs for qualifying workers and beneficiaries.",
   rule "Require minimum distribution, incidental benefit and direct rollover rules. Exclude direct trustee transfers.",
   instructionIf (!payout) "Restrict salary-reduction withdrawals.",
   instructionIf p.ageSeveranceDeathOrDisability "Permit age 59½, severance, death or disability.",
   instructionIf hardship "Permit qualifying financial hardship.",
   instructionIf p.qualifiedReservist "Include section 72(t)(2)(G).",
   instructionIf lifetime "Permit authorized lifetime-income payments.",
   countIf lifetime (p.daysToRemoveLifetime.getD 0),
   instructionIf lifetime "Require qualified distribution or plan annuity contract.",
   instructionIf ltc "Permit qualified long-term care payments.",
   rule "Permit hardship certification under the custodial rules.",
   instructionIf (passesDiscrimination403 p) "Treat plan as meeting nondiscrimination.",
   rule "Apply 401(a)(4), (5), (17), (26), 401(m) and 410(b) to nonelective terms.",
   rule "Offer deferrals over $200 to all required employees if offered to any.",
   rule "Treat irrevocable initial elections as nonelective. Permit exclusions for alternative plan workers, nonresident aliens, students and workers normally below twenty hours subject to service rules.",
   rule "Include qualified church-controlled organizations under section 3121(w).",
   rule "Retain compensation cap for state and local government despite other relief.",
   rule "Apply special rules for ERISA long-term part-time eligibility alone.",
   rule "Dispense with nonelective and matching requirements for those workers.",
   rule "Allow applicable testing exclusions.",
   amountIf sheltered p.directGovernmentServicePurchaseOrRepayment,
   rule "Include permissive service credits under 415(n)(3)(A).",
   rule "Include repayments under section 415(k)(3).",
   rule "Require section 401(a)(37) military death protections.",
   rule "Except for church plans permit multiple employers.",
   rule "Protect against individual failures under section 413(e)(2) equivalents.",
   rule "Require common interest or provider rules except solely state and local government plans.",
   instructionIf automatic "Deem paragraph (12) met by the deferral-only safe harbor.",
   rule "Specify eligible deferral-only arrangements.",
   rule "Require automatic deferrals.",
   rule "Apply contribution limits.",
   rule "Require notice as under section 401(k)(13)(E).",
   ratioIf automatic p.uniformDefaultBP 10000,
   rule "Displace the default by affirmative election.",
   rule "Allow opting out.",
   rule "Allow an alternate contribution rate.",
   rule "Require uniform three to fifteen percent.",
   rule "Apply safe harbor contribution tests.",
   rule "Accept employee elective contributions only.",
   amountIf true (starterPlanLimit p.age),
   rule "Index the $6,000 maximum after 2024 as under 402(g)(4) with 2023 base.",
   amountIf (p.age ≥ 50) 1000,
   rule "Use employer and employee eligibility definitions.",
   rule "Exclude employers with other contributions or benefit accruals except the separate union arrangement.",
   rule "Allow transition relief as under 408(p)(10).",
   rule "Refer to section 219(g)(5)(A) and (B) for a qualified plan.",
   rule "Omit employees permitted to be excluded under paragraph (12)(A).",
   rule "Apply hardship provisions to custodial and salary-reduction accounts.",
   amountIf hardship (hardshipMaximum403 p),
   amountIf hardship p.salaryPrincipal,
   amountIf hardship p.qualifiedNonelective,
   amountIf hardship p.qualifiedMatching,
   amountIf hardship p.relatedEarnings,
   rule "Do not require borrowing as a hardship condition.",
   amountIf (!ordinary) (p.premiumsAndAdditions-shelteredContribution p) ++ instructionIf (!ordinary) "Apply section 83 using contract value for unexcluded premiums. Apply 72 to amounts paid or made available."]

def citySchoolDeferrals (age : Nat) : AnnuityEmployer :=
  let before := employerSplitBasis false
  {sponsor := .school, age := age, serviceMonths := 168, vestedAndCompliant := true,
   eligibleSafeHarborAndNotice := true, electiveOnly := true, uniformDefaultBP := 300,
   electedPayments := 6500, ordinaryPay := 92000, payElective := 6500, premiumsAndAdditions := 6500,
   transfer := {before with move := {before.move with origin := .annuity403b, hardship := true}},
   certifiedHardship := some 10000, salaryPrincipal := 9100, relatedEarnings := 3300,
   taxablePayment72 := 10000}

theorem fiftieth_birthday_enlarges_starter_plan :
    shelteredContribution (citySchoolDeferrals 49) = 0 ∧
    shelteredContribution (citySchoolDeferrals 50) = 6500 ∧
    hardshipMaximum403 (citySchoolDeferrals 50) = 10000 ∧
    transferFromEmployer (citySchoolDeferrals 50).transfer = some 0 := by decide +kernel
end TaxLaw.CorporateEarningsLaw
