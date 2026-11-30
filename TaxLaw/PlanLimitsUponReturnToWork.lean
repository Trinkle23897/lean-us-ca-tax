import TaxLaw.BenefitsUnderOrdersAndHCE
import TaxLaw.DifferentCatchUpLimits

namespace TaxLaw.CorporateEarningsLaw
open Lean (FromJson ToJson)
open California RetirementLaw

structure ReturningServiceMember where
  chapter43Rights : Bool := false
  reemployed : Date := ⟨2025,1,1⟩
  proposedExtra : Nat := 0
  contributionOn : Date := ⟨2025,1,1⟩
  monthsOfService : Nat := 0
  hypotheticalLimitForService : Nat := 0
  actuallyDeferredForService : Nat := 0
  matchBP : Nat := 0
  planSuspendsUniformedLoan : Bool := false
  suspensionMonths : Nat := 0
  certainPay : Option Nat := none
  priorAverageMonthlyPay : Nat := 0
  electedUniformDeathOrDisabilityAccrual : Bool := false
  monthsBefore : Nat := 0
  priorContributions : Nat := 0
  service3401h : Bool := false
  differential : Nat := 0
  equivalentDifferentialTerms : Bool := false
  electsSeveranceDistribution : Option Date := none
  deriving Repr, ToJson, FromJson

def serviceReplenishmentEnds (m : ReturningServiceMember) :=
  ISO.afterMonths m.reemployed (min 60 (3*m.monthsOfService))

def militaryMakeupContribution (m : ReturningServiceMember) :=
  if m.chapter43Rights && m.reemployed.valid && m.contributionOn.valid &&
    m.reemployed.stamp ≤ m.contributionOn.stamp && m.contributionOn.stamp < (serviceReplenishmentEnds m).stamp
  then min m.proposedExtra (m.hypotheticalLimitForService-m.actuallyDeferredForService) else 0

def militaryAccrualRows (m : ReturningServiceMember) : List Finding :=
  let rule := instructionIf m.chapter43Rights
  let qualified := m.chapter43Rights
  let special := qualified && m.electedUniformDeathOrDisabilityAccrual
  let endDay := serviceReplenishmentEnds m
  let remaining := m.hypotheticalLimitForService-m.actuallyDeferredForService
  let allowed := militaryMakeupContribution m
  let months := min 12 m.monthsBefore
  [instructionIf qualified "Assign required individual-account contributions to qualified service.",
   instructionIf qualified "Do not charge the payment year under 402(g), 402(h), 403(b), 404, 408, 415 or 457.",
   amountIf qualified remaining,
   instructionIf qualified "Preserve coverage, discrimination and top-heavy compliance on making or permitting required deposits.",
   instructionIf qualified "Treat make-up contributions as required by reemployment law.",
   instructionIf qualified "Require renewed contribution opportunities and matching.",
   dateIf qualified endDay,
   countIf qualified (3*m.monthsOfService),
   countIf qualified 60,
   shareIf qualified (allowed*m.matchBP) 10000,
   amountIf qualified allowed,
   rule "Count section 402(g)(3) and eligible 457 deferrals.",
   rule "Count employee contributions as well.",
   rule "Limit mandatory accruals under uniformed service protections.",
   rule "Do not require earnings credit before payment.",
   rule "Do not require forfeiture allocations during qualified military service.",
   countIf m.planSuspendsUniformedLoan m.suspensionMonths ++ instructionIf m.planSuspendsUniformedLoan "Omit authorized suspension for plan-loan, qualification and prohibited-transaction tests even without qualified service.",
   rule "Require chapter 43 reemployment rights for qualified uniformed service.",
   rule "Include defined contribution, 403(b), SEP, SIMPLE and 457(b) plans as individual accounts.",
   amountIf qualified (m.certainPay.getD (m.priorAverageMonthlyPay*m.monthsOfService)),
   optionalAmount (if qualified then m.certainPay else none),
   amountIf (qualified && m.certainPay.isNone) m.priorAverageMonthlyPay ++ instructionIf qualified "Use preceding twelve months or shorter service for average pay.",
   rule "Apply accrual and vesting on reemployment.",
   rule "Disregard a break in service.",
   rule "Credit the service for accrual and nonforfeitability.",
   rule "Condition contingent benefits on actual make-up deposits.",
   instructionIf special "May deem reemployment on the day before death or disability and termination on the event.",
   instructionIf special "Apply equivalent terms to all covered workers.",
   shareIf (special && months > 0) (m.priorContributions*m.monthsOfService) months,
   rule "Use actual average contributions over the preceding twelve months.",
   rule "Use shorter actual continuous service when applicable.",
   rule "Exclude plans outside chapter 43 coverage.",
   rule "Apply chapter 43 as of December 12, 1994.",
   rule "Apply differential wage treatment.",
   instructionIf (m.differential > 0) "Maintain employee status at the paying employer.",
   amountIf true m.differential,
   instructionIf m.equivalentDifferentialTerms "Preserve listed plan tests for contributions on differential wages.",
   instructionIf m.service3401h "Deem severance during specified uniformed service for listed distribution rules.",
   optionalDate (m.electsSeveranceDistribution.map (fun d => ISO.afterMonths d 6)) ++ instructionIf m.electsSeveranceDistribution.isSome "Suspend employee contributions through the day before this date.",
   rule "Require equivalent terms for all covered employees with employer aggregation and section 410(b) counting.",
   rule "Apply the section 3401(h) differential payment definition."]

def catchupEntitlementRows (q : AtLimit) (wages : Nat) : List Finding :=
  let rule := instructionIf true
  let permitted := applicableAge q
  let small := usesSimple q.plan
  let senior := permitted && enhanced q
  let roth := permitted && wages > 145000 && q.plan != .simpleIRA && q.plan != .sep
  [instructionIf permitted "Permit age-based catch-up.",
   amountIf true (extra25 q),
   amountIf permitted (ceiling25 q),
   amountIf permitted (q.compensation415c3-q.otherElectiveDeferrals),
   amountIf permitted q.compensation415c3,
   amountIf permitted q.otherElectiveDeferrals,
   rule "Identify the published dollar ceiling.",
   amountIf (!small) 7500,
   amountIf small 3500,
   rule "Apply the enhanced small employer provision.",
   instructionIf (small && q.simple == .automatic) "Use the qualifying small firm amount.",
   instructionIf (small && q.simple == .electedWithHigherEmployerContribution) "Include eligible elected SIMPLE 401(k) and IRA arrangements.",
   amountIf (small && q.simple != .standard) 3850,
   rule "Index ordinary limits from July 2005 in lower $500 steps. Index age-enhanced limits after 2025 from July 2024.",
   rule "Index enhanced employer ceilings after 2024 from July 2023.",
   rule "Combine each employer's plans, keeping governmental 457 plans in a separate pool.",
   instructionIf senior "Apply the higher amount for ages sixty through sixty-three.",
   amountIf (senior && !small) 11250,
   amountIf (senior && !small) 10000,
   shareIf (senior && !small) (3*7500) 2,
   amountIf (senior && small) 5250,
   amountIf (senior && small) 5000,
   shareIf (senior && small) (3*3500) 2,
   rule "Apply special catch-up treatment.",
   rule "Disregard ordinary year limitations.",
   rule "Exclude under specified sections 401(a)(30), 402(h), 403(b), 408, 415(c) and 457.",
   rule "Do not consume ordinary room in this or another covered plan.",
   rule "Preserve qualification subject to equal access.",
   rule "Offer the same catch-up election to all eligible employees or fail the benefits, rights and features test.",
   rule "Test all plans of aggregated employers together.",
   instructionIf permitted "Eligible participant.",
   countIf (q.ageByEnd ≥ 50) q.ageByEnd,
   instructionIf q.noOtherDeferralPossibleUnderLimit "Exhaust statutory or comparable plan deferral restrictions first.",
   rule "Use the prescribed definitions.",
   rule "Cover these arrangements.",
   rule "Exempt section 401(a) employee trust.",
   rule "Employer 403(b) plan.",
   rule "Governmental eligible section 457 plan.",
   rule "SEP or SIMPLE.",
   rule "Include governmental section 457 deferrals as under paragraph (u)(2)(C).",
   instructionIf q.higher457b3AppliesThisYear "Use the higher special 457(b)(3) limit instead of age-based catch-up.",
   instructionIf roth "Prior employer wages above $145,000 ordinarily require Roth catch-up. Notice 2023-62 transition relief applies throughout 2025.",
   rule "Offer Roth catch-up to all if mandatory for one, subject to the 2025 transition.",
   rule "Exclude SEP and SIMPLE IRA plans from the mandatory Roth rule.",
   rule "Allow regulated re-election to Roth.",
   rule "Index prior-wage threshold after 2024 from July 2023, rounding increases down to $5,000."]

structure AutomaticWithdrawal where
  eligibleAutomaticAndNotice : Bool
  permitsElection : Bool
  first : Date
  elected : Date
  automaticContributionsAndNetEarnings : Nat
  ordinaryTaxable : Nat
  paid : Nat
  attributableMatch : Nat
  deriving Repr, ToJson, FromJson

def permissibleWithdrawal (w : AutomaticWithdrawal) :=
  w.eligibleAutomaticAndNotice && w.permitsElection && w.first.valid && w.elected.valid &&
    w.first.stamp ≤ w.elected.stamp && w.elected.stamp ≤ (Statute.plusDays 90 w.first).stamp &&
    w.paid == w.automaticContributionsAndNetEarnings && w.ordinaryTaxable ≤ w.paid

def automaticPaymentRows (w : AutomaticWithdrawal) : List Finding :=
  let rule := instructionIf true
  let allowed := permissibleWithdrawal w
  [instructionIf allowed "Permit timely withdrawal of automatic contributions.",
   amountIf allowed w.ordinaryTaxable ++ instructionIf allowed "Include in the withdrawal year.",
   amountIf allowed 0 ++ instructionIf allowed "Waive 72(t).",
   instructionIf allowed "Preserve distribution restrictions.",
   amountIf allowed w.attributableMatch ++ instructionIf allowed "Forfeit associated matching or apply Treasury alternative.",
   rule "Determine permissible withdrawals.",
   rule "Require election and amount tests.",
   rule "Require worker election.",
   rule "Include automatic elective amounts and earnings.",
   dateIf true (Statute.plusDays 90 w.first),
   amountIf true w.automaticContributionsAndNetEarnings ++ instructionIf true "Withdraw the full accrual from first payroll through periods begun before the election takes effect.",
   rule "Apply eligible automatic arrangement conditions.",
   rule "Permit election of contribution or cash.",
   rule "Use a uniform default until opting out or choosing another rate.",
   rule "Require proper notice.",
   rule "Give notice reasonably before each plan year.",
   rule "Provide accurate and comprehensive rights and duties.",
   rule "Use understandable language.",
   rule "Require election and investment explanations.",
   rule "Explain opting out and changing the rate.",
   rule "Allow adequate time to elect before the first deposit.",
   rule "Disclose default investments.",
   rule "Apply to listed employer arrangements.",
   rule "Include exempt 401(a) trusts.",
   rule "Include employer 403(b) plans.",
   rule "Include governmental 457(b) plans.",
   rule "Include salary reduction SEP.",
   rule "Include SIMPLE IRA."]

def annualWithdrawal (day : Nat) : AutomaticWithdrawal :=
  ⟨true,true,⟨2025,1,1⟩,⟨2025,4,day⟩,3022,3022,3022,1500⟩

def reenrollmentAfterService (month : Nat) : ReturningServiceMember :=
  {chapter43Rights := true, reemployed := ⟨2023,4,1⟩, proposedExtra := 16000,
   contributionOn := ⟨2025,month,1⟩, monthsOfService := 8, hypotheticalLimitForService := 15000,
   actuallyDeferredForService := 3200, matchBP := 3000}

set_option maxRecDepth 100000 in
theorem election_and_service_makeup_use_distinct_last_days :
    permissibleWithdrawal (annualWithdrawal 1) = true ∧
    permissibleWithdrawal (annualWithdrawal 2) = false ∧
    militaryMakeupContribution (reenrollmentAfterService 3) = 11800 ∧
    militaryMakeupContribution (reenrollmentAfterService 4) = 0 := by decide +kernel
end TaxLaw.CorporateEarningsLaw
